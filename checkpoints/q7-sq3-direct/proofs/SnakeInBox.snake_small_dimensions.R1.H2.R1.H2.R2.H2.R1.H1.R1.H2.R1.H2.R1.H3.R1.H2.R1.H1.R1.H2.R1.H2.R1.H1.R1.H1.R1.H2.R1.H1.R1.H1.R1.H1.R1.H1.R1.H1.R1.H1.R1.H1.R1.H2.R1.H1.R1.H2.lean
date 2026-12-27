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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 25840603750407) (leaf 43432789794823))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 13745439023113) (leaf 31337759285257)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))))) (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910161))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 24741763391493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128104447402121)) (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 128104984289417)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 103915996995749)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701)))))) (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 44535120437257)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 128106595147913) (leaf 128107668906121))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 129206509478091) (leaf 1679437))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 130305886871749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 130305886871693) (.fork (leaf 130306155323589) (leaf 130305886822541)))) (.fork (.fork (leaf 130306960629901) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 131406606491847))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 53331750412361) (leaf 53331750395977)))) (.fork (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))) (.fork (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487)))) (.fork (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 65427317907479))) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804250415255)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397308512430458568856)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 142662397308512430324252824) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693))) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 132507192107241) (leaf 141303419363565))) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 66528306045013) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4342037)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4276519)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4358517) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4473225)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4555183))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))) (.fork (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274772520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 116559775957036) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 14698332214)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x16d21167405c247ff96d21bb468499024d024d81d360e9e076b83b681e2e078c03c903c981e560f2f43cc81e6813f45d65078737698138c5ba2aa470a47084ea4a1425e417091ffe5ba22ebc214c00a620759075b01dd81dde0f1e07c701f200fb207da03ee03ee81f7c87e003f0976349c4e1e86b6908649067f013f0bb0c85720497577cada4233f80aa486b946bb235dd0d080d0f0344834b81b7406cc06db842768e6c3ffcbac6850203ab03abc1dce0eea078d01f300f9c07d043e903e98153c5d6644bb0fe20125d34f21e7e84e22dd13ffd87ff975780ff807f207f7dd0482e136d21b7445b5e2ea3217280c040762076383bec1dfc079607cf01fe4a3685ce42dd1024b8a39885720573129e4138c51e30f4d05c2432836d2119fc5d224313019601d9c07820653032ac125c09fa055d857e50db286da46db21b710d0806860687834581a0e0d2e0364036380d980696205796d856a0a3a6d057302dfd2e562dbe11bc86506e82216900b4a0ebe03b003bd80ef80f2707cd03f7c0fe85ce42da4233f8b744092e055d82dfd1b2c8684068392691815e057205730c74c138c51e30f495b484497027e81ffe5a722da4233f8b7445b8f2e71a21f80e98074e075703afc1d8c0765476781008b9c80abb04e31478cab66857903a82219cab320752460f0225cb744bd62b7452446b83e5c342e6d03ffc153c0abb2e6d970907a7c25dae44c1945b6bc5cd4466381d90138d710ab9a48976b8870a9e055d973380f41709611bedb484324833f809c45cc7423f590dae212237d0ca2dba2028281418141e0eeb2bd0a15c815ce5c94193b1729cb95a9331437221b990dca0dce038403868a436172007ad3711c7b7569c8b74409ff0b5b03d69b88f725eb4e45ba204ff972752d6c133147ad21b9913740dce8cbd5a722dd1027fc2d6c0f5a44dd03db9aef0852e8fbb07304398a1b941b9c0708070d1486c2e400f5a47b7226eae23c3ffcb4e45b48467f16e880ecc078103e883f980ff00fcf6890948490ae4496a2ad9a4cc569f631dd037221b991b9e86e506e701ba00de00708039a038680df00e0e0aad1718d6fbe5c5e422821304112e48f21ffe0f7742651713d1375712e0ca2dba21bef81141112e04c9026c226d912fe04b4030e017690cca8a7e0637496187ff8269c09945c4707b3a1290112e050c133f5a722da42192419fd51a6153d70ca0ca28a9e2e1922aecb8708606060703bfc19760cbeb7595b484324833f8ab115cba1ffe0e9fb85b0abb2e17b70903a8c3ffcb8548f1b03ca16ff83cc43ffcb8480f4f43d003d38138d6e9eb6908cfe2ac2210e00ae519720ca28fff2d3916d2119fc05d80314831580cc00661033101da40f080ffa43f4a2718ab6688672e0101ea5a9be07ee6e0302aec15dd5612b6908cfe2dd1015eabb656d210c920cfe2dd1576e8200369c8b690849c049d024ec1db60f2e079b81e41167409fa04e31434512ec0abb0328b69c8b6908cfe2ad9b59ac0af208672dd9b6f451374078a430d0f9ac2e62870c470d2386d0dca0dce06eb8e5c00de007390747037bc1d0e07262ddf07918328b6ebc0f22dbb8430d0f9ac2e62870c470d2386d0dca0dce06eb81bc00e720e8e06f783a1c0e4c0c465aa3055680cca845042dc2c07ad3916d210c920cfe2a34878a83c4a30780a183e7e2b095b48467f149f6947c2ba8b6908649067f16e8a9e556d210c920cfe059b82baac84c3ffc14be05d903ad03bb80f1c0f8f07db03eec0fbc0fbf43f103f18125c09c62da42192419fc0b37af5b08de47ff82298114e0454074d01db00ee80eee077b81df80f008f06271381db9138c5b48467f16d7cb6de0abb2625823691a4e8d2a434b21a101a1e0d1606dd01b300db94736b6908cfe046d2349d1a54869643420343c1a2c0dba036601b70a39a8572a36d5b48467f1566859d5b488328a2d1c0cc80ebf077b83c980f2807cc03ed01fc00fe20fea07f5824b8b6908649067f02ce8138c52126890815cab9743ffc125c517328b2945c4affa515607ff969c8b60e897604fb96c700ff80ffa03c001e040f3007d107df03efc0fe40fef03fc03f3d1ff6db1d2d8fa2cfca2a2b098474321d110dca06e8071d0373c0e6448fc08d1815e0dc0416707ef7554e09b962a2aa905b1543b603c781e4e0796079b50d0acfb945d0a2be55b428af145d8a2e4515d27dc81f90138c515b28a201672be0c3ffcb6065aee6ada0781820023ffc0938093a078d83cb80f308f37079d3241c1e1e85fe027101404098a8701470321b940dd00e86073b524287ff969c8b3ee5a7703fe03fe80f0007d107df03efc0fe40fef07e7a3fed1e9e850124b5169e40b385a7b28a8a16781fb4dab76ab0a2bac087213315a6c8c77469f606e443732373d0dd2cfbd0372837380dd006ea037801c040e2c0e1a038e01c900df00e0e070f8556818d446f52d4301390b07859cab564851e029002918aaad01861ffe556145758219c08721331455d8d36463ba34fb037221b991b9ecfbd0372837380dd006f0038081c580e380724037c05568b53084fab4f90fff2d4a2343c1a5569f61ffe06b406c781b30b51c16bc1ecf5a722d3f2349d0d0836de02932144014bc865146350286c19368665467793ef80cf015c61ffe4046237a8f87984c22bada7dc21ec0b3955869f72554828bb1454c0fc9026e15f60b36020023ffcb3d68cfa067d819f819fc051e0290029180a48052528b2945c4affa51732d1ca12701274076c076d83c6c1e3c0f2703ca01e581e5c0798479b03cdc1e74920b08afa36e91b76868403430349c1b0c0d96034e02718a1a2da3b4280817f8098a8701470321b940dd00e86073b507ba87a1683e8a0c3ffcb3ee5a3568ae8fefad05168a5aa90517427dc9457cab68515e28b901f90affec03425650fff03fe03fe80f00078103e883ef81f7e07f207f303fed92da115f6125945451b748dbb434201a181b0c0d96034e126911ffe0b3e07ed301859e328b7b278f13c7d7e0c3ffcb40007fc07fd01e000f0207d107df03efc1fcd67d6aa90517427dc94550ab68515e28b9145d80fc967c21ffe50f80ff10fff2cf801fc8241640af25654fb928af943c8a2a651450f5508de432823ffcb33885020503014100eac0eaf077383ba81e2e0f1a07c703e3c0f980f9b03e701f410fa40fa60473032a8b33a89c62cd00fff41e7e84fc055d9672d148f45b6b38a8d074342034681a9e06d2b36b3e9a2cdba1a101b36450146bba1af10d120d1606db81a940c9884be43172212835101ae6c82417091ffe0d07434527d310d080d160437834ec0d4406d906cf8223c0c988c974317017390c140bda02670669c25e415c87ffa57b01e7f092ea2e708de432823ffcb2e28b4702d2016941d7c0760077b01df00f240f2707cd01f641f6c0fde07ef81fc91fce07f404971457d16fe8d9646cba1b310d08068606878341c0d3c0d2a06a3827e8a2c085c248f3943a5a1d0846e45ed05f909aa43ffcb20a84f80291164b80ff80ffa03b281d980f000781079781e600fa20fbe07df83f981fde07f828ba83fedb2b409f71e9f0fff04bb013e81f0ed94f2c57165459f7ac96a63bb496a1975511c8433964bcb2968572a44b501e0328a2a7869f631dd0998ad364613006e443732373d0dca0dce037401c580e580e96037c10fbc2ab40c9b4633018d00cca85da428c030d84e52297a130f3f5eb25685d804fd50f58328b645d0cc80ebf03b083bdc1df4079407db81fc00fe20fea28aa347940c9204fc03d2a1388a4488572aebd59072c84027e8a2ca0ff707d581f900f0c09c628f1972d874f03ad80ed00579af330abbaebd09fa1e75064904fbd529849759038e8604be87ff963ad114c0e9a03b601dd01ddc0ef7077d81df80f008f0628ba363b512ec057904e3146d808704888426f0bfdc76fc1db909c5492e0b84865047ff95ddcb19285cc05cd032bc1d9c0768078383cd81f4e07e207f501fe80b880b8f03fe345792bf286d943420341cb19c179544e3148687d341ea20ae458ca03d42479cbcac1389a7fc3ffcb17a8499074d81e301e540f2b0797b45c50c920abb02bcd77b87ff95f4ca2ca57fd2c0281e040f3007d107df03efc1fcc0fef03fc03fedb154857224b6902bc0ae925ae15764ffab14f043892110a9e0328a3ffc0b7855592aa903d3d0a0231dd1a6c8d3ec9f7a30982aac33ff910ce133164b5a4a9c2f1806e443732373d0dd286e506e701ba00dd406f006fb01c040e20072c070d01cd80df00e0e070f816812ab4058a2c25961309064587244bf847b10a980642082d2326d186c0c660ccb04c56c3101769b0ce86840693811b908b00634064db22f04ebc237911be8d2e023c2245d61dc3ffc0968096b07bba3e1d09c805112c2921a101a5c06c106cd84a81231006944849581986938359808dc8526422c01420274d60f2c1a4237911be8d07468721a101a1e0d27034c011b97d840458022d02dfd08f085a94901097f025203ffc1ece84c904dd03ddd6fbe13621ffe04c56c13234b90d080d2702372236d116c040c446383e1d12d643ef804d08de446fa3ffc25408694434301a682d780f67422821114112c47fd258105c247ff817a40be804b404b58173919368f7747c3a14e00c5847f702c0a7fb084808b7a0206211881134befeb0048f1b03ca5800a8bb1455015d55ff2a2a652240f55074ea1db57e32bf7943e0a1da4fb92ada01f909c4e07aa455d95fc1138d46da138d55020800849c049d01d381e3c0796079703ce9a1a284e202ff14910262c295cafb8874e078f01e581e748501a1a350f8287693ee4a2e455b403f202aecaf8251e30f550fff032495ef90c040762076383bf80f2c0f9e07dd81fc01fded1b4291301e99138c51b72625d1cc854f145b5087123b61ffe57a742b915eb910fc074c03a703ab80eb40ebf076301d959c4e075044e3145ae6bad5eb2b8fd4572bbd43ffc1e3c07c807dd15df07df41709af448530029881d66b98d5e36bd043ffebcfd5e5a90941d601dd60f1b03e483e7ca49c1f460800841503b2572287ff821f80e98074e075701d681d7e0ec628b4876587ff825d8ae2e887e03a601d381d5c075a075f83b180eca89c602bc946d808701af2426f315e85738271abaf41f2415d55d7aa3d359d21ffe05d8031283b3c0f3407e103fc83fe9ae3f43d612ec087ba7a90a77059d93f14234686e4437281bc00e520588422c011b9919084de0b5e0f6a82e135cf9102e049a049b03a781db4078e0793027e8a36c574344339478c1e1c897b43512351d0d488684068781a241b7406cc06db9213c94214736aa50d1e3057d90fe508703c3a0b84d72e452f814c00a620eb6077781f68a36c573028f181e8594f345b6215a154a15cc486f0aa55722475b83edc153c572703d1213f2ac2425d8ae488867ae4109fa2b8fd62284fd15c7eb875375290952034815e17be0be00325d0c9897a2462db6b0a406944a823ce17be09502349d0d080dba28983545846fa1945ace485a605a702d3c0b500761077d011f00fccd6b2453b95bad17fc087b2b7e227fe90455be90dcb5bde0e020e3a2897855a872381cc0add805da4306015950e42d21046e7029680e752bda0a9147aa0f4ad6cb2b6ca468d224e06e446eb21b941bae54df071d01c800e520e6707eb215610acabf85231904006b64a409d0e608e6743728375c1c74072006eb015659bf00418454b56ca859d9537c7eb41001a9be0fd648b422cec1c748e3b4df08fab00dca0dce0372039580e6007210395137e00b0c8418454b04725377c852e08a356b02ac207a584bb15a69266286e443732373d1bac86e506e701ba01bae0720039c838681c1c0e6724380132464ec4af643d8a14a6b4555a2564ec87304398a1cc9269486e506e701ba00a500720070d0383890e004c903d8a5c82b3dd59e80f62d67b430d015c11c8e87244372837380de007390398811450a5d2bdaa8f41ee6112e48704fad21c850a5c0dce2da7401449a486e4ab29959a8acda56134433cd52ab3583b7a8db421eeb09c100111be8886022201d451d74d2126b3014c1110cf375214ee0bfe2b2a21830183652550b80817690a900adf4723b3c4c3924c9f0567425d8ac58d64d6a8d14964a4e9495eab088400446fa1945204ec8cd039821cc50e6498c20372837380dd006f003948395c0e8848f0445581158115e0779453b9584d155e0aae05873537c16bc077a4332a16590cf02cae24a255846a6f95890ac4c0779909b504603bd484d875d31f8c3af43ffcac268756077503c681f1e07ce03e823e980af20abb28f1946d81e7ecc4aa2db065147ff957f1175605d605d701818181c0ec6077f83cac0ff08cbb065f143e10c920579290927024188c852e1ed322b9a9e44100111be8fff2ad9a1058105c08ab022b022b80e980eda03c0a1e100af255b4455d94849ab9889fa2ae4a25d817fc3276439821cc50dca0dce03880389ca5568d07468721a290d080d0f068b01b640dbc0d9f064ba19310c70062c287783b9909fc04f6452709d684fd1572513ff571a1dbc8ae6054f4a7984bb02a78a5568d07468721a29a488525503420343c1a2c06d9036f0367c192e864c68779255477353ee43c343ffcab24840803a701d680eca8ecf0201143b50c920579055d9478ca36c0750427e010e0ab320752444b83078ab34852e029512258aad4c131833c137892043fdf1f0f08484428a9096a39b0fff2aa683fe81e5e079807df83f3daac28a9e2ac3a15ca9095560909f80abb29e4929e6908c3ffc1e9e89fa19750c774677209ff07ff95561aad48d07468721a29a91406840687834581fb486d9036f0367c192e864c6877d56587ff902bc72e0535c07ed23e1da7c605da42f153e487ff83fedaaaa0f4f428082bac63ba4fbdaab10ae6a3c932ea19dc9b798905c0afaaa782aec15d6043826338c74e3de42cfca2994112aa5051712aa41551d0bb345860bb143d6aa7e4fb91ffe81ea9153c0abb02bc9331a8b6c10010938093a079d21e41a1a2c9070280817f8a18e84c46871a1c051c0c8b3f037281ba01d0c0e76283d926912e7316aa09f546420c92551b424c81e380f3405690577145ac69fe0f0e421c1493515cf28420ad3546215cc51d4a19154d62a741434415dc54ea055d944ac0f520f4669092efb913f440af4683a34390d14d48a03420343c1a2c0f47436c81b781b3e0c974326218e0a1de0f3e44fd953cd0a5c05280295055696e308c1b5a9904515d1181bc10de2901403728373826e88e8f6a8d512b03d4d1b682002299c0a6805d907e301e8909f80aee28ae54ddaa450479e470551c80f70d46e04dd81eb9a4e811e77cd10976020022aec0af254cf424e024eaa1f41001a9948a67029a03f1aa3cc1945a3c68629062b832e80cbc07e967a68cee4153c54a00228b52040de086f14372837381bdc07050386037680e1254b2460f547e82002237d1ed484c904fd151ed0c3417205f4b2d238188e8519020c2130011fe8a7f0224822ec213410010a54052c0aad237b91bde86f944fd01b941b9c06ea0388038681c1e17194275222f80948041847b521324691d51ee1a0e8d0e434521a101a1e0d16036c81b781b3f445a0a520a56052d3d578623218680995076e1ef489baa8d3547203dc351b80f5c89ba054f027eaa35418689e96958e292b2cb7860f0225c63ec3a752db507ae4200223790ca08fff2997a16a4a704543c424e024e81d3e0edb03ca01e61a1a285792a1f2219ca4248ae6299e14a3ca6b85440428e014240a143b1142d721b191b1c86840343034fc0d540dba034a01b68196e88db696f8c9782e1350283284cba813fe13121ffe543447db81f781f7ed21266ea34cf2057c237d1ffe5429447f01d900ecc875142bc94c1110ce4dd4a4990fff2a1203d380f4a53be1e9f05c2432823ffca7b00ffa03c083f980ff00fcf44ff94fc910ce524c4998a2b980dc88dcf647001b940dd0533c29ae037d80df0155a2a018e7e0192e864c46678dac02ba485dea7f908df4284014700a12050a1d88a245e1ffc170973f00c9743262da15176e1b63434301aa01b1c7d9215d631dd19dc8cba81ffe533c2947902bc1fb4d35c07c3b4f8c0bb48a7e04a7d2a18200225ac0a980c8e0262225380830846804332fac02692376e11bed3d2447d83bfe9df4219c80f549320ca2d3c3430303038198c0cbb065f015e4a7908ae6a42531e80623214a414ac0a5aa51d539d02bc81945a77a8661299e52ab846fa19457ffa8b4e02d401f990800d33c2947902bc13fe0fd669ae01f05a67e852e29a12c9d90e6087314733a1b941b9c0dd7039001bb81bac4df827010106108d00a9a10cd08df4328a219ca4988572203d216a01fd607e64998a1b910dcc8dd6647001b941b9c0dd707eb34cf00e400736073394d7064ec07c169af947b42ed4237d0ca28fff028281418141c0758077583c6c0f920f9f03e8a1f500f408f9642bc827fca678528f205783e5da6b80f7e69aca4cc50dcc8dd646e70375c0e6c0e67193b14d7c0bb48c6ea6830c2e04b58153193ec2379a2263017910d0400699fa14b8a684b276439821cc51cce86e506e70375c0e020710071383758a68e04e9689884c482002253809800418423409eaa617511c84a782fdcb39547a426943276a23906504683a34390d080d0f06b301b181b5406d9036f0fa3c0c988ccf80870650697c236e91b7686de434201a181a1e0d66035c836581b5406d906af01ae00d9206d80687035680b828b7f45730325d0c988ce62947823790b848b6f45138246c0a4c850a03182271c170c0bbb063f2277d09600a8e0206221b82aa4100111be8fff020a01054110c047e047f01d900ecc8769292d0751a9491484915cc52db446f219410a38050a065ba6a5916dc0b7f46cb21b310d080d0f0683834fc0d540d2a06db102bc192e88db463b019c80c7204610246407f9cfc14b5d24168514a55305c24328302bc192e864c6958032dd18b415d242f602f680bd452b905bfb4b0416deba311d268289c11b689af4dcc0d27836421b250d08068606b581ae41a5e25d929dd0d97436621a181a1e06b60695035d808dca4d629dd0650428a033980a4c926416ff52126057c07a8683a1a152416868403430289c1b2c06c98ff1040059dc8cba80988896a020c21124117c04264376237690dca0dce06f701bc4b90d49f4a5188514a51b40af91c1052e7aaf40af734d06506941214240a140cb757e0818e816fe86cc49340c9782932cd841acc868406cdd11682e12341d0d148684068b01b641b3e3e8f0d908c97846f217090ca08d074342a34390d14c80d034201a181a1e0d1606b3036581b5406d9036481b781b3e3e8f03262325d0b9cc8e6031c887e83184bd5e598c13781376c5d27d3543da744640520e608732437281ba00e720744080a1be3a91207a0821c46d98433d24187ff822980ee80ef703bf01e011e0d478e0e0292328fcb0aea7167065047ff948d50c4a0658032c83b380ed00f0703fd01ff109c54892a45c8502075701e300f900f9a07cf521c87ff9489510fc074c075f83b180eca8ecf027151e3843dc96ba90d21e300f900f9e07d3945d90c920cfe23f8d212860f16b79ffea3c980fb407f007f51455119fc51e604fd02a7a8eac1c810e4286e506e70391c0e600702071d917182de01b910dcc8dd64372837381bae0701071d01c800e5806f6072b8399c131c84c668f60176990b2096b02fa02fa808d2055a455b22cb814ee16860c1858ca0c180bcf0acb0c2e0add0e06437401bc8228c19263f8413e28d753d824d250fd87ff88529052b029680a5c10144aa481d110e8c86e806eb8373c0df5129a93488d07468721a101a1e0d96036c81b78a1c819320b8485ca28aea2cdca37007a6427110fd87ff88529052b029680a5c10144aa481d198db28dd7043381bea355c271a8b6c2bbc909cc8cda1fd092e059d146bd138c0ae7a2db4e270f4d0fff04fd013e813ee517128b9946951e4e515f0fe50fff28cb03fed1f560f3a03c281ff80ed40fc707fb81e181fdc0ffe28a982a7a8a243ffca32007fc03b281e001f7d45420800865167dca12701274049e078d81e501e5c0f37078b23c3d09c405fe0262a1c050e0486e506e7038981d0c071128bb819950a31008a1436bf5a9f723eae0c93235a9f721e161fff45a29f723f1e1ffe04990797b3ee43ce42a78087119e2a25c9127909b4e270ea10f1a03e833ee47d5410011ffe0414287b8766a7dc87e4a71387a4a7dc87f6a7dc87fea7dc8ff6867f513282bd1456110cf44ba9ec2512d1ed7079407f333ee47f753ee409c41eaaa09d3ffa0b380ae7054f1447e4b5cc2611d0c874643728375c0de006fa9f77057269ff059c05739447e2aac10011ffe049c049d024ec1d3e0f1b079701e611e6e0791479d3241c1e1e8501a1970b3aa243096a2e05134e0ca109ff3777511d901d502a0813c84d849750d0832821a610d328d0f068b143a52decd0e846df934c857394451125c408e815f4f0d204f040042632263992aa896a04a7100c864bb239832642b9e884434b90d30869943420343c1a2c06d906cf036fc0c98d0ef192f5106084ec86582e1234b90d308684068781ae41a1c0d9e3b59480f4c610409d0e6086e5037848f0a7dc8ff7a7dc8ed6a633a254a7dc8ffe8523014900a3c0520283348b382e1343ac32843ffca1ca1d960c780c7691c50db6192f05c246cf11ff8b7b53ee43b55235064bc192415dc50cf286f21d3a83c541e108008499024e024e80ed80f1a078f03c9c0f2c0f360262824b81e1e8a9ea0cb06514380a38199298381e0b14507a286307909f4d1d77a83d0791849702cd8a10c8bfb059f14230098a0f0f44fb815e8a120886708f3a341d0d0a8d0e4344325b50d080686068781a241b0c0d96034e035780d3006de06ad81b0822be11882851a39fd36e7426611bc8c9f464f218b00c7011ef4fd0811e1518004623a85074143a121ba00dd406f2073b038f808a4c8fd0c494f6103c4a1430183d23be0e028e07437281ba81d0c0742248550650787a17f8098a8701470321b940dd00e86073b126950ae4e2ce0b3c507704974fb98200212640938093a024f01d380ed80f1a078f03c9c0f2c0f3604971419117f605fe28328f0f8905be9a84fbd051a82d82718098a0f0f682e231a891d0850c7d8d50590f13070167cf8e07a7b0a219c13ee505142bd123a10e84903122d1059c021c131324b5c3ffc9f72076503c003cbc1f7c0fbf02ce5044853b815d241d54074a0428572281eb25a912ec09bfa0410fff0280140cda00e0f4f6810340a891f810da08d1d00587ff82b9c15cc4a7907a7ac7749f7a4fdf486d1331839821cc91cce86e503740375c0de006f806eb48f4854f496b87ff93c807b3c13727dd4219c9ff0500d07ff810e0815e8f4f4687214041a1e4e5707ed22bac63ba34d927de908d87ff815c808700f4f428093f3e7efc2ffc229e6e767d585002429648d1886d11fac806a98b037010fff07e7a2cd89fee84dc27dd210e24b5414001ffe4fd927ed83d3d9fd485f905fd13f5d0bb4c0af64b6a15c98eed3f810aec496058ee81b941bdc1721597501bc940693c92934a857218ee8d36465d53c9213ee04389f85086727e723ffc153c45b942b902b9815ce4a7907a7ac7767dec3ffc9f8c0f4f454f125ad0ae4133158eec96784fbcfc2821e01260125f206a153c4c9e2633923ba1f442f9c2a7417e417f4176a0aec5c86922525aa08008d0627a4a297c14cc0a67029a01d681d6e0eee03bc01e381f1e07c907db03edc1f7607de03f103f18103e082602ea13d78138c0aee9f3706e5037503a180e85183a9ede07a242ff014049efe495124b5a167010ce40af4683a343992da0684068783eb91b2c0698036f0457c3edc05c15f67216a40c3041905d6b224bdd11c2cbc9ef649522057c5918683a343992da0684068783eb91b2c0698036f0167822be1f6e0fb14f63028012b1992a28b3f27b202cbc1f5c87d864b69092e79142cfa4a8c2fec087123aa09bd244a1a0ec86a1a1d0572054f02b9815ce09c602ce129e477dc87a24433817f89e9a38b343a32e88d1bae06fa2ab53e634497baa69cd1214a1dd6419459e4a8606060703318198e0ec603b201df81dfe07fa279aa2fec0bfc0f4e6563215c815cc0ae702ce4a79a480818850e72873c43728375c0dc80dee06f391ab110ce133108d183d3992d6859c9a4f0a9e9e1f098e600784c684fb8479cdfe4137a4844116846d410a011ac0b170206220d82c142df9232688c6024822369109f014e0dca0dce039c83a1c9a3d35d00b393c1e0e608732437281ba00de006f88d594dd127202219c138c0651677b218a40c540661033101da40f0807a942808d36d1cfecd590e834ef1445303a680ee80ef7813108df4328b3b549d008b4702d302d380b500ebf03b083be81e4c07cc03ed01fc01fd407e643d2a17f80a024e082057a343915dc0d0f22e301b7895583f5a11be86514281014140a0c0a0e050783ab80eb00eeb03c601f201f340f9e07d383e590f4085fe028093a250ae40ae705730154037203f8642cf0fde4979640af4437021a8985c47dd07cba3d691a0e8685468721a21216c898e47b732be90d080686068781a2412ae093e04dd01cc11a340d4f06b301b181b2c0d1e06ab01b140dbc06c203728457c15ec07390623a30989d180b1e45bfb20f43ea0898e3e4209af4288ca20a057a343915dc0d0f1fc321b780b3c115f22d50f97a73aa17f821bc91f303a881cc10e6486e5037401bc00df11aae080088df6731139990a024e63445581158115c08af03a603bbc0ef84e5642b9363183d2139810ae52cfa9c86fff60ed00f0781614e42272e221f80e9902669cac0751076f02bb8917735e60dbd2ab29ca68eaf07753ffda7218fff51db40efe03bcb02bd1a0e8d0e457701a101a1e47ef06cb01a600dbc40380ef50aee96630eb60777c097a71aa1d641d6c077603e401f680fc007e103d0a138880f519e29c5c88a6074d01dd01dee0f062713876ea713218940ed00f0707d383fa80f5084e27ffb4e20270ba14081d5e07cc26a98f3f843f01d301d5c0ebf076781d410a0204e2203d49a0846fa1945138c4df642d302d380b500761077d03fac0fcc87a542ff0140492d6857223f1130b8266210b64dbca10010e6087314372837380e40072426fc0106108642b7a14fe04490acd08df4328b37550a0a0506050781d601dd6078c07cd03e780fa80f9643d0325ad0bfc050102b902b9c7f0c859e1fbc91f88985c47dd07cba3d6926624b5d07b730184137440529441496b42b902b9c15ccefba0b84865044bb137050b940b96032d01d881df60efe07cf01fc00ff209c624e4a10e26cdc23799b6688ef028101d581dce0eea07c701f300fa40fa61fc4027189b37169a9b528ebf077b83c980fb40fea021c1319c15dc4c8892d74d98440b83a6c1d3c0ed7076d01e300f24079903cd03c7d087009c620ecb23ac0ae40ae7917d4c8a26c9a3ab80ee80fa7958d4d7c04e302bb8087008de66c422058114e0e9a03c103c1a4f54ad7c0b84865066bf136010b98065807674d23a4b5a1402056418941d9f25ae114c074c0783cac68e08a43790e60946c8d570ae798950651457d935450c4a06290315019840cc40ecf03b483c180f08079a07d301f840fe807f902cc93555932c8572247f9357008701ea60bfc05011a6c8c9b837281ba01bdc06f28d594d1403d4a138880f525ae98ca85fe086f21cc10e6486e5037401bc00e4006f8269ca14080eac0eaf077383ba80f9807d2079fa16649a764d2792d7086704e346ac82e1219419a3c85cc05cd032bc0cb00ece03b401e081e0e0fa707f501ea10b324d2544338271a355c15c815cf20ce138c057904fb927e491f4851e02902c32a688a2d1c1d7e0ef7079301f680fe007a542cc810e099568a46029248b3846f333ed0814081604530229c115408eb074d01dd01df6076e42cc92620138c4d004433c6aba67f215ca6724846d09bc4cc41dbf08de666fa10200812087e043f8110008820442047701d301d5c076202010101408e4075042cc8271898cc4ce342b902b9c15cd22fa956c3fee426f133103a9417090ca0cccf45cb019681d8e0efe07cf01e990b3209c6263302aec0af246d16475ca79a64c213700a484cc343d22166495868572057382b98087128420af2c4e60b848599265aa14c00a620eb6077781f200f42c6ac44338155180fcc86f99134c9c426f010e099568e9e076d01e300f10955a05772d33a6339327815dc31d324b692aa88a028d9b46cf21a101a1e0d96034c1f748573814da563c1e800ea20ede07874c8fa64681e840f400751076f01e901e1c059904e31319880f516e6166c4c876561a2b980ae40ae794f309c602e1331cc98dc849a049b03a781db4078c2633025e90d448d4743420343c1a5c0dba03660457c13ef24121d6c0eef03e411ab110cf216208703e9b263382bb89420496d255547da85731d778433c6ac84e30237d0ca2caa64597930ad168e05a605a7016a01d7e0761077b83be81e4c07cc03ed01fc01fd44c49427c014040f4a843824ceafddc0ae40ae694f305bc24cea15c815cc0ae7253c81e958fc4133125f681681985c098e4dbca10010e6087314372837380e3207200392130b00acc8449020c22a6856f41c058fd2381a61e6100295ea8572057382b98941c4c21260e221f80e980eae952f08a6074d01dd07d7abffd952b0400446fa19450b784b5518e99284177dc85010281014140a0c0a0e050781d601dd6078c03e403e681f3c3f7923f103d69266247dd07b7226e8979612a7095905e30979a4bdb25f6816810b144be8429c014e42ba4840c42f4821380830894e0b0d90094b3941cb11cb686e5037501cc1fc3c3e5d97b88d2e43420349c08dc88db445b01031118e0f7e4643c62c8d1a92a0846f2341d1a1ccafa4e0181a101a1e4832069381a6008f088db423104d187bf42a7c97112f0a09f44b5d47bf23819268c461f0374048141cec6d9e080085c242de04a9c2564178c25d2a349d0d080d2e06cd92e990b14054402a2816810b9c840c43962396d176c0419037281ba8083087300703921642ed520ca5d1c11b989f4236e11bc92a0423c2349d0d288d2a434201a181a1e0d3706b781b041b740dab035a0462055f028c005bfa2d58971a88568ff905c2420622a393fd88b8618bd05bc0683a1a151a1c8688657d21a100d0c0d0f034481cc10e628d27035c836581a4c0d56034c01b780d8406e506e70457c0e02072c039c83868216c85a04623a5c8012ae058a061303db9231009ba25ae811b97d840b7f457f12d702aa413ea5104237911b6c7f70216011e18fe6048c135f086702a892d2096964b4d43e403e681f3d2d167d7acb3156bf0eef03be03bfa5a2c14081d5e0eea7d7b4b4344bb4a17a59f32cf11d3c0eda03c63ffc83d001d465094100111be85010dc812cc096623ffd445581158115c08af6c6338297dbd08df4328a16f00a0c0a0f03ac03bac10dc086a2057a341d0d0a8d0e434421a100d0c0d0f0344836181b2c069c06af01a600dbc0d5b03610457c95f48730437281cb00b40858a08c401cc10e6286e506e701c041cfe0e1a085b25c8012ae0f6e6514218b069b68638064383df90a2204fa04e384f08dbca38190dd00e7608e5b1e1a576214081d5c077403c601f201f340f9e07d3c9a5a571a22980e980eda077503bbc0ef80efe0783c9a5a57021d800ed126e60b84bffd256c92b550b940efb256307a6846f2203c11dc0ece93c14ac32566a1dd81f1c07e003d0b2aa808712aae11bccac842050229c0f0527aa958b278695542aae087125ae0ca0865993fb0ef603c901f641fce1d4143d2236590d98868406878341c1b360d76953705aa029b015790d7c8d7e434201a181b740d9708af98b588afc5aaa55405c2835ca48ac856c14c00a622a9a95288b47075f01d801dec077c07cd03f9c0b324a9a204ac6789f4d450182b902b9c15cc3ebd5ffe0219e508528190ae40b3625070237d0ca28ae70573129e1169c05a803b083be88fc44a7903d2a140426624982085b226399456400f4398a37380e481bbb15bd043863a70400446fa1945942e8976028092608943e8502028281418141e0eae03ac01dd01dd6078c03e403e78197e3f7923f103d69266210b644c7328ac193e8c9e6007a18b00c7005f4039821cc51ccc86e506e701ba80e720700070d0395c1cfc07280623a5c800af80c2608ab86eec1edc84ba47bf219210a2209ba0427010c009f4058a0595b243c16cc4a350206221b88ba419410d0a8d0e4905a1a181a1e052002850371c0dbc5d021cfe86e503981be78fd082c1d203688d6046b8a300138e09df08ab8f7e9df726f4410ce10be64b8a1b940dd00e8680f72b5f25082219c94220438076f3ebd821c07a098e981e8245f41da01e0e0fa707f502b9c15cc3ffc1fc4c8be8328327dd0cb20ece03b403c1c1f4e0fea02cc8fff00f50bf8910e62137881fe1ed211bc8b3624ce926e493ca840a040b02298114e0774077d927a90a0326ba0edc8438108da13787fb03b7e937449e043a603bf8938325ae11bcc9ca42040102410fe044002208110808ec0eae03b101008080a047203a8210e09340bff41ff7214b009bc40360ea549c242e121941172c0cb607cf01e9908710fd28cf0bf8824b6821b810d40438078701e84206414064d5c100111be8827043f011f81d340e9e075783ad81d8e499691d549ab445301dd1ffe5268d0e980eda077503bbc1dfc496d2057c96ba4caa219c8cf088de423b03aba00643afc1dee0f2603e601f680fe046c964b6c0afa4c4926491f3cfff293208eae7ffb498e42813ffda4b68fff50f1807c82057c6c983ba497982d5014d842b0858248afa42686c341c051c0c8e07437281ba00dd40730073b01d08fc3c2ba88fca098e457511f9437a2418d200790b6870301d04216cc00f131d0d0e4ece457c82ce47d187ff8271809c23d3e0dc88dcf437281ba01cfe074437550c1f0bd104004380838e8374e898e426322add156c8e674212810c886e42639098c894f87e5087b928d065142ac238e90e3c8e3e437281ba00dd40e86073b01d08dd7cfa791c748e3b438f238f91c7e86e506e701ba00dd40dd706f5837fc1c4c073e0743037a80e220e2f073b01d080e080c47485b226390ca2c9200332a33bc19ec11fe464f2326d167c09cf0274013d9244a11aa11be8651432e0286c18cc34db464fa2cf8167e064844f30279c6a789bf314bd0976921109c6242448e98693b09010d080512023101ab00d5c750a13ef23ca1ffe079846830f3a82cc923dcfb9c2b9969243ffc138c1fe21ffe09c61ff50ac7156f05f802fe05da82ce123dc2b3704460ae40ae60573a8b184df8468cb90c2a780b38fb2a224e5c862c8618920ae4c74e91d60aee63a70ae602ce455582bd480e86350140064fc17090ca0863a063b832dd18b4173a91048d9b46cf2367d0d080d0f068b0349c0d30068a910f0fff04fd0ffb832821705218617020ae413485f5601b95f5f42fd8187e061e061f02fb8af2c349d1a5686964b83a1a100d120d1606cd81a900db9220e63a60f4e77dd0c8709c90dee437c21be90dca06e806eb81ce40e6462ea0b84851e02900457d23f4120b06dd21b791b7c8684068781a241a7606b906cf06c1012fc84be55b2a16f89136841e025087cf8553c170908188947442d02ef8553c37b90df2bebb437281ba80e1007390707831190c340bde0265053a1178c480e0b346bca0b31015611b684621f628478a42e04be82e1219416a0a064c464ba31dc0c7405ce462d032dd1b7486de46dfa1a101a1e0d1606938343a02b43078b5cc1ae51aec8684068781b32427c1a101a1e0d96034c01b78eb0c17093b3c408e0ed9817050b809327434201ae4ed6417090c98c041192f04b6216d0a5f075b03bbc1e3c07c803ed03ee80fc007e190990ae68db709c6903d09c6901d09c6241ca15e4906a9027439821cc91cce86e503740375c0de006f806eb0468e35642dfd163c8b5b44c70b3b233f483642b9015ea36cd20388fa28ae781550ae663a708de42e12194108e0045a05ab9090d08dc8b7f4693a1a5116de86840343019480d820dab08c411fdd1776317a901e8529052b0296a40cc10e9f50414b82028954903a221d190dd00dd706e781be823471aae8fda704a7d64fb0e0b8486504683a34390d1486840687834580db206de06cf81931192e862e062db4a7831705ce822d263182308466c11b691765f7f0b6f16ff045a05ab811b93fd2160a0a220a2708cd0b3a1f570b3a1fdd04e20280a05b84e30746c8d1c38e9246646a60dca06e80398039d88e641c058316381a167648d20dc8a61b4372830b80e72311e0c3409b6495d8c47a280a7de81b36840c4ec281a100d440d6b06cb1d9987ff91b641ff4076603c083cbc0f3007d003e883ef81f7e07f207f303fbc0ff0465c07fdb1ef109b804e10fbd8f4f87ff91d801e9e89f70ebb87ded137604de21f41077088000a3f07bba3d9d1f9e8fda4acd82bac112e15e44695234ad1a1e06890366035dc0b8285c04555a2aa90b520b660535815048f0286f04378a1bc91bccc76d0372837380dd006ea0372037b80df80dff038601cc01d0c074a038481d040e30155a184c11839149ec3ca08a0852e0294014a80a58155a5b87037b91bde86f84372837380dd00708038801c801c340dcf070f01cc989f41bc10de286f24372837380dd00e470390839bc0ae28568461b8184030043ffc0a02472245fd017e48b7205da47e7a1cc10e62873247332399d0dca0dce037401ba81bae06f0038801c580e520e7f074701bb80e2a06f803a20387c1bac155a184c04cc48bb60400446fa19451ffe45c307ed2167818d4064e46438190009c80665450d8d4f114bc84ea44239006c146e84c0020c2124810cc97214b18a1650158c499e8e2eb098474321d112cbe86e5037401c041b9e07320998c6ea8328a3ffc8dd284fa07c3b1bb90dc886e646e7a37590dca0dce03740375c0e0207160396039fc1c4e06f803a20399c2ab446f521f78326d0c680c6602ed2199512d60518026330fc4262c194518d44069064da13150c8209e72081133105758c77465d46de636ee131a1ffe43e820ee03f3d1fb4859e086d04cc42536402143a1308890dd41b777f070d2e06dd1d6184e3119f08d9846cf236891b251f7407e18cf1060203fcc678828101f381f4d18621e360f2e079bc618a362a1e301e56079a8bff0651632e11a758d54467845d7818a40c540661033101da40f080ffe4683017f80a020c9b473fa1d050dca06e80372037b80de413310577172182bc97218328a17580c0c0c0e06630331c0ec80eff07fba34180bfc0621457731e88328b1a308cf08c0e06630331c0ec80eff07a723fdd3ef68d060577026ec09bc0f76633e8f668328a19840cc4076903c201ea51ffc9f7b468302bb8137604de07bd23da90c34158e596f0f2707cd03f7c0fe917fe11be8651630c214080a0a050605070283c0eb00eeb03c603c6c0f9007c907cd03e788cb80fab632ca17f821bc87a04398a7ded1b9c09bb070d05c807b7433f813f443e88b930d062328a14040f409f7b4577013787ef23d6a8b720f966325119008c7407a044fbc6418693a34a90d080d0f0697036e80d98115f0fb740ad8acd95e485231018408dc8f97422c01679f69c31a82ce4894f02bc8fe190b3c0f97602303df98c3e120502ed2986c26624d1a0800c61f04f5a481409ec896a130d811800830846c44a7011602c2a13a61c4c8e274372837380e0206e609989157a2ffa12641e340f1e079381e500f2c45b903c83176e306419450b3c41ca8b8645c903c8a3ce90b3c0d060575118001e1e85fe02809063490acfa64fbdd17ad168e076003be01e480fb20fb60ea0a36590d98868406878341c1a540d760af1a27dc13f407a4628107f6846fa19458b4c85a605a7016a00ec20efa079301f300fb40fb703f8116e40fccc5da4523440085771170c1facc5c907f7317181a0c07a54fbda13780f629f5a460f05ae50bf405f61cf1872082e12194113f45b3e1fdc8d0602ff40a782e1316a08b548aab45552343c0a880545068703678ea250fa184960a460856915f015568aaa6280a14e41b36840c4342010b01b2c15fa08d9069803661f6f835cb00ec6bb417098b228a5f0298014c41d6c0eef07c701f7022920aa6435ca35dd0d08068906dd034ac22be15e14577044adf5ec100111bec5554417022ac08ac08ae045783b681dd40efe0207010448af284f804fb827e81dbc87864683047ce2bd43439202a7de60af2d8c687d0077962000566c0af2456f44bb1044509bc09bb63050ede42e121941880040800acd81de9383a95e44342034a91a56869646d78343c0d120d160366035dc0db805c045553155c89581e1a1a0c11f3814d08de4328313e51d5e0f1707c783e6c11cc0caa22a3229180a483ffd079fa7d32088d151113ef026a157645384683a1a101a4e06b903630365808dc85c142d722bf8555d144008dcc526079fa15e4383a95e36088a1a108a3e84de06cd914640f588faa460f0225c1a0cbd4a383a868406cd8578d8a3ec51922810faa835d235d90d0c0d0f06c701b30b6bd14051aec8d77468781a240d980db702e0a2bfc3264349d0d288d2a4695a1a100d0c0d0f03448366c1b1c06cc06bb817058a0216ba1a0d02a20b848aab4555214e40a70040c42a305ce845b15aea252a33e80a520a56052d014b81a0c06800341040512a920e8643a221d190dca06e806eb81c041b9e0732037d1136489a88ec707dd815e42e42933103d3286ed09bc44c50f6509fa0b96a1f901dac3276843505c24acd82aec89888e9e03c70201c0b8c05790b90a4cc41e1ca0d8426f01e21112ebd5e0b84865060401118c2bc89c1d4695234ad0d2c8684068781a241a2c0d2e06d7836e80d980d77036e017013ac20aee0555312a1192eb01702f60339863f43b587aaef9860af2c7520b84c3f422351126d1d3c078e07950201c0b8c3ffc882b05c243283115888c6449521f4449284fd05cb51dacfff68800159b0af2270751a54869643420343c1a2c0d2e06cd836e80d9806dc1f750758415dc4478223d110ad602e442a44fd85b6db6dc3b592db61d46080088df5ffe2e0a4110c0444040d8104011ec08f70228214a00a54052c70f705c243283118c88b48e9e07639117876b417090ca0878e07dd81f9119fc09fa0acd90fa0b67417090ca0c43f45cb82e1c194e0ff6467f027e82b3615e4434a234a91a56869643430343c0d120d1606d581b301aee06dc02e0a2aad0c98857e0c6105c262141106487ec172d21f4110002b360abb02bc85791383a8d2a43420343c1a5c0dba03660758488543ff57bc916d2180b8f3e84fd91070883e43f60b9690fa0880007ea4b690f4683ce227e887ed0fe60b848afb2209a201c0b8c0579220083c398164836215760579220085cb48800159b0af2270751a5486840687834b81b7406cc0eb08ffd47bc896d27b8331dd64ed051e87fb08ff444b4044867d819f80a400524820f079c4787233f8bc1cc9d90af2c7760c9241f087cf096b0bb509cf04bf89eb8328a16f00c820c870332a168018cc327e84970e160800c21821bd2299814ce053403c703eec103e0fae612590df90bfc050121c2a1484148c0a3a051f013e80f8088df4328a15e42de807ae61cb2293814360a1a1f38823fd122e43aa0332a3a191d0e86e506e701c040e580739073f8389c0e480c47461310eac0f708569056f22d98124c05b902e02e35d0fb08d9644ab81a11c71c259a043423790ce2064108c9817051b2c8d97434201a181a0e0d2e034d011e108b4046c4242a1118081884641d1107d89f38819452ab4438e21c78199576f2dc3a0a30e2ee18cc0c1b0b87a1891112c073a5dc4237381bd422fe254e12b20237242b40b8288b6057f205c83d127ded09bc0aee5fb3435042ff017e80bec10de439821cc50e648e664372837380dd006ea037801bd00e200716074701c900df00744070f855680af20500161c8237d0ca28a5e61a9019954e7a0c6613810d9d011fe84e4210cad4f12e3e22fe0ca2865c6f973ffd028010bad0ca28579217e070cc865ec33e439821cc90dca06e8038b01ce40df00c474aad16e082002194584f4c2fe439d239d90cf20a3606e701ba0754c8dfe03a0810842e74326e86564323473fa45f43a0c19450e608732437281ba00e72074408150624820030bf90a5043130312245cd0bca0e8643a321b941bae06f0037f01be812ac84212e4304004328a1ce50e748e774372837380dd4070e07430e0651bd40711074781c600cca8421138103198117e29611937370e1c5c91738328a2938143604e8217b10940332c16f085dc87304de8a1b940e580e7f201205a0a13d239d940690a9685c48e7f43a0a1b940dd007300743039d80af245ce11be865142de10a990e608731439921b941b9c06e8037801c580e58073903800389c0df007440aad015e484d217214623a6f450c4885a0460d816280cca8cf60677818580c320a5e464da53a41434062c04e7023fd13d60917212110975848608de446fa194514360a1a0332a23fd0ce20917023c2464c1a5c869943420345a126d0a66136416f00e728e76473ba1b940dd006ea06f703a180e940e5a038c421c82de015e484d2427a439ca39d91cee86e5037401ba81bdc0e8603a5039680e30155a0dd5216810c800c9b431a017690c2c401945270146084eec242022c10975849611ba188e9173430b1b6d839ca1ce91cee86e506e701ba81bdc070e038881c602ab4592e84a605792132b04850f4c84de207f87b28e199098913eed97684bac24b02372116084b06f8e1e8c8f1f0fbda13787fb03d7a0e74a73606e7017690e22bef20a540a4e211b23a190dca073984890d9606df92228693a34a90d080d0f06dd01b3022be58060af26f8e84805d1e09f409f71e7d08de4693a1a510d080686069701b041b0e0478457b9fa18328a1995143e0cdb064da327d21e088df42de01ce51cec86e50374037b80df80e5a047fa1681164c0b2709290e7f43a121b940dd406e40703960f8dd5300b42d044cc4df3c24bc2284100111be8415044301110103608f620f2217f80a0205791c14811410a5441fb46e701ce80c48860c060d908010dca07300743117382de01c640e40072e02a0119182de037a80e22071a0390839781d1e08bf1c1c816c85f7c159a080088df457d90765082a088602220206c082008f6047b9078c15dcad7e0bfc050102bc8e0a408a0852802953891a030c0808286012902684100182c48a660533814d014d4078e07dd817440ba841c542ff01e893ef684de04dd82bb80f5c87b84ac73067a0e001e893ef684de0b7a07ae84bb014042de8417e429082918147404fa03e0215e418d4418703ec30198814ac18d064da18e00c824190474323a1d0dca0dce039601ce41d1c07240623ad518184c419c4342036580b808b6615bd05c24697034fc0d8206c41d3f02bd83fde0b1e5c71a216817b612c60ca2866545af3ad4873fa1d050dca06e80743039d9c59c16280b3c10831f672327d0c488e7f460d81b960ba505c0810007d842bc8167821063ece43122306c36fa0651472b03a18247a199622bec06106dd21f610d08059e06350349c193e846e43a0211601b9c072a0b1140b7209f213e009f409f720ad0fff4386704fe11be865142ff043791e7c873043992399918d406e5037401ba80e200716074701be00e880e1f0aad104fd0a180a5e600f028bc0cca88ff4307408782bcb65d82e12194182048cfb033f014780a4005242092a17f88240c1074603018100c0a0b8703d3304451a0e868406a78712d813804ce4447277fa09107e1480c3027a7ffa210c0f4d05c24328217f8820e8c06030202e1c0f4cc1114683a1a101a7606a20e25b0270c93470c412fc84be4e2c234ad0d120d77055522aad10b47c560ca08cb74905836e90d0870762b3640ee207ea15e48150ffd615760579205401e981e769c1d4af221a101a548d2e06dd0343c0d981d61028037e882e12194112ec3fd8055d815e4818290de4af221cc10e628732434a234a91a5686e506e701ba00d0c0d0f034481bc01c3406f8070701ad81b1c06cc06bb85568099205c14555b0311180c060505c38329c0f648a7642d721378c6447ded2a5eb7df2e412160426f054bd0f64408007afa816d0c34052c0527b00a87951025912ec09f71072213787fb01e227ffa1ea210dc086a081940231f2f08de423b400c85730c74e03d417f9ffe4140601bc1404e11c100114ce053403dc21f0115dc0a2e73453ffd102c0f4785379ee29ffe87aa9ffe8f3f9ffe87509ffe876e9ffe87a19ffe8f0e877b01e480fb21d4146cb221b810d448021a0e8d0e43420343c1b2c0698036f1da1850f91ad8743a1d151b9c06ea070d0383c91e500f603b412c44d7c17090a6207d922930e76268f0572057382b9864eae0562b3615e1046da11b980aa84640697210310d08083b06cb02a991634170218d4094f08ea0c9b85b3815080b8086cc4687914e828f01480148c052408afa482c1b748dbf4342034581a4e0699046db01002374106820641444808c8d27434a234a90d0806860687836380d6806cc1b6f0526827d0119446dc117848b4898c0c60192a0bbcbf6211bc9b810d9784788693a34a90d080d0f06971f7188af9f6e82cf3f8682bcb06782b9172188f3a2cd81a1c920b4687814780d307de60ca2852a050d900650cca8640030b0326d0c68176a0c80326e0b3cfe3a0c8227ae193e8c9e431a1059846fa28d80a3049c211be8a4e24e708df4328a297914340a1b295b04004263226390968096722c30c9f464f217d08ca4237908100409043f021fc088004410221023b80eb4076202010101408e43ffa457734ff82bc8c775c10c1d417fd285991ffa0ff69ff7430797bac16a80a6c055e46bf21a180d742aae7f46115f02bc898dc13eea2720eb8bfd24597816781d7689f71fed07e147faa0aea513b0dba436f21a101a1e0d9e425d04de03a923078112e05795ea505c2498c04c7ce0ccfe390bf405f602ed21cc10dca0720039c82aec15d43f9d02ce019417f46115f1fd8031194d6a8609060f019c40ea48cb7428506d990d5086a943430343c0d740d6e0555a29d913ee84b20ca08c260b80a18687f3606660753a1705196e85ae428a01b19373026ba1b7486de43420343c1b3c09f7425d04de189c875282e1236590d98a12143420343c170c0d3f03550351c1aec212c5fc68aab85773f8685df028e809f219f612f504380f5104381e7f0e0737cf3ee57f050bc702f21213870384c6846fa19457ed8bf6e1f6a21414141efde60b3804387eef0c1e044b96fb82e122b9c7d369d9e02920569c3b6605ce453716068328a1991f7cc10017ebc3f6743d2a4cc5f9acfd803a4287a04dbf031a837ce9238193f133103d01b8b84bb0fcdd10ce11a31fa18fc907ea4952f426f03d6836e0061a188f3f4f1fa6a3e78e90c1d58125c74e27e323f171fa4a3ab8e90c24b8371687c804fb816707db47e2a1d7e0ef7079301f300fb407f007f501ec509bc092e04fb81671f6dc10017e4abed94635022f8193e8418473fa1d050e8486e5037401ba80e600e760703838f82182fc367e468fa73a433f2147573ebd9f8f213781eb4faf67e3885023a433f1a47cf3ebd9f8c21e30e90cfc590ee87486153c3ebd43e40fb4d13ee092e022c016700870fbea1d7e0ef7079301f300fb407f007f50fb650f62bef40df3811600f7287a544dd027dc0870092e02ce0fb6908dc237d0ca29c1742d3016a0fad41891188e8c2f0841217690e808bc702f2037380e54484e3b661c1d42e0a17010d084c9e0dc88dd643728375c0e720e7f073391d582002237d110c227e42c0be9b7d9708df4328a1698169e0c6a3ebd04e0382f08df4328a1414141c0c6a23890c47484181f60db842b9973a4fa6c3ef68ae602b92e7488e104ea82372531c46dc468df5ec237908dc88db422d10f786f717219f5d8fa9cb90c37b90df086fa437281ba01bae0739039901d189a3c373d256643a20a50155a44f7a491c6f7c1bc10de486e5037401b90dc241bc11bce86e506eb83a180e7810144c5d0400483e88df82002299814ce156a15ce7c2610d65b8a09b804de04ddb1a88b98a1c311c3486e506e701bc01bde5c860ca08d07468721a101a1e0d660363036580db206de03262325d18b4062e065ba898c19cc2dfe0a5c052a026821c210e128e164372837380dd40e86039d01d2453d64d721bdc86fa43728375c0e72074671670529080a2497426cc6c111a1e0698084e8f879f0fc1cf11bae40d60ca2bd891ed32219c7c303e4643010303c1e560fba03fd02e7c174c0f4e47fba13f07b5686e4437321b941b9c0e6e039c81c902684860145573bb782e1219450cca8e864743a1d110e8a86e506e701ba00dd4172d0384038681b9e0e0f0ac30468c09923dc60b900f8a5172e0b8703d921e9963a604de049721a99eeaa17092a5e3e2345cd024b90ee417097c3a880702e33dc896621b0c8c5227a998e9886ed5fca909d49231c2b82002237d0ca284211ede019952a920e864743a1d110e8c86e506e701ba01bae172d037f01c800e5c073906fd038681c4e0e7e06e781be823460418442702178085c1257022825da9112e089604ab223fd173c0bb6030602f18179e3362031125d29191e0c26057d827bc7b8c3ddc03ff01e701fec0f6b43d521378125c31d33ef705c25eeb21728172e07a658e996db9ee901ea01e768f0e6fdb05c243282f6f87b948b9a031302e3c63a6815e7b84880717fa090f506c417090a6207a158e991499ee00dfb479dcf6f85fdc88a609bc09bb60f506514301018180c100f2b07dd01fe8173e0f4e47fba13f07b5686e4437281bf80e1016b712ad11a304970c74c2db697c02f7104004328ae88c08a2b3b9080a21bc10de286f246f3a1818181c0c0f05cf82e980dca0dce03740375c1c8e0721073781cf026848601456fa15580a92262f159d06514312818a418ae066003cd01f840ff205d005d381ea51ffc84fc1eb9af5e1183c0a9e7ad50f6a5eb7213781b9c06f17adf158407b52137865ba3d6c08a30dfe0388bd5a8433824b912a4225c08a086f04378a1bc91bce86e506e701ba01bae07050384839bc0e7816b7430096d6820022559108e5c66080088df4328af2550bb006250314818a818ac0c57033001e680fc207f905d383ff963d03c960228acee465d406f04378a1bc90dca0dce03740376c1bd60dee037e037fc0e0a0e260723839581cbe0dea038481c440e3407210395039780e3c0e5a1e7d0f46117fc04c644c72f470230c8425053b85c65117e889602440acf8200230ec22a6b054080104ea44fd0f430098cbd12460f3cf3892f83de9099416b707b5226e99aec10010b78061e0260027ac0f8a894e0252010611ed4b34707bd22b7d0ae089ba028882a6868802dde13f43caf1e5e8f3c9187c0c1e04c72d1a47b54100111bebce6430f013a9129c04c0020c215c510ccb358049308ff82002237d0b7804c644c72188924be0ada1e628f34811fe889619412495510340b5f025d22d1809ec8b2a08d50400446fa16f008f204944218010610974844904238233c24aa85a266910400446fa1580084a3282020c223fd08601252080085bc05ff01319156c855a453d029dc157e041842d0a188908600ada165d040042de015b015ae3c9f42a482a3c17fc041844c721889108e042502b082add0b121686080088df5e4b813a9129c041842188cd60942430f8dddc219d9cc410010ca2bc691e3fa2ae869fe8665424e012781e748e865d11a1b9410ce07100497027e809d284ea422c018b02e5011ba0ca2892e1e338f1d9175c060606070c7a077ee188a080086515a7fa19950938093a074323a1d0dca0dce038081c90776e131609320f2b69ff04004328af11869fe8665424e024e8093c041202e902ea81d0c8e8743a32e88d0dca0dce06eb821ec0e0207100390039e80e380724037d013150a9c861e0274a13a97846858518df08df4328a2eb80c040606060703ee80ff40b9f05d303fdd63d0062245ff0f07d10ce133144c301b910dcc8dcf4372837380dd009fa1cb801c400e320720073d01c900df007ec5e11aeff1e10c237d75ea08ff42dc8570846fa11450de086f14372837381bdc0e37072381cf80e22071a0390839ec13f43c0c047fa225877f82b3a080088df42b8216e4124c054e464781fb1109c04321cb82575010dc0f864206231e8983c2258159e8b5f02a0231bc922cefc808a286f043728391c56fc4cc50dcc8dce03923bb782002237d64ea38b2452f8299814ce0534053501d681d6e0eee03bc01e381f1e0fb607dd81f881f8c082602e8817500f4487ae44ff8eed919f40d06080a21f911d0c8e8743a321b941b9c0dd7039001c900df4092e04fd0e5c00fb0bbc0047fa16e456f422580acc8ace42d482d7c18760fae42b724a9d6c14187856fce8b10a200a4e02940eeb00f7089ba1dd6a1495dd2424b9dbe4186815be8e47439221b941b9c06f006f7b7df867f01480148c115f43f22482c1b748dbf42ff01a101a2c0d27034c811b92540045807d7231a8771038b3474321d110dca06e8038801c581cfe0e1e76cb0739439d239d91cee86e506e701ba00dd4070e038881d040e30ed9676c6bb7942ff3b648328a27e809f407e443e021460145e3ad65db58199571668c1b039ca43497d943a190dca06f0039c818910ac8114252c2d36e13f41f9211bc86505d4f214280a123acd03ec2eccd16cc0b7a0d4684c950d080d2706a781b181b2c046e446da466c08c011c0423c27bd40ce827310697a1a610d3286860687834581aac06c90687036fc135eba4b042b81f91081885fe045b03eb918d4059e064fa4a34595cebb90bfc07e45d83019457622bb290332a14606a9e1f0218363b2342d482d7816fe92a71f5d05654390a1c891b9c06ea039d01d24188cb5460338230981f5c862c1aa2a19316d6006d943421748846f247016fdc04784d4b2325d1a5c863903420d5140d8c16ba11be8e864743a1d19744686e506e70375c130c07100390039e80e4806fa1d7a823fd124e2b7a11be889602b322b3916be0488097c09da9d7521860246a919c188f08df5d6fa245c124e1a87056f22dfd0e4885a906e703a1dd6a4237d0ca2bad642d482dfd254e0fae45af02d7c93a4237d74a806515c59a19950e748c1b06e701c842b2cbf046a0a3ab24dc0a349d0d288d2a434201a181a1e0d2e035501b201b360dba0354036380d6806cc15412e92c6dbc8b7f437281f911bdc0e86552908de4d43811e116fe8d2e434c21a101a1e0d2703630343837f816ba11be8739439e21b941bae0dee06f3845a847fc23790ca0920b02932cd841acc8d67435a235a90d0806860687834581a5c06aa03640366c1b7406a806c7034a81b343a4b03f2217f874e6ba78065ba199874fc0b7f45ada54e846f22d9816d4047842400aa7dcb5419410ca405b474dd04524a340721832821f6174ca86521d3502dfd11bc846e4950201e85b3054390dca0739154fb8b3846f21941196eba5f05bfa7bbc5b7c237911be85a905ab02d6c1f5c847842cf0245c210638b3474321d190dca0dd7039001be86fba159a11bc891e16df08de42e1219410c988c975d1d832dd199e0c5a05bfa173918ee0bda02f502dbd123c26be0b8486504329018e419cc15b445bfa2edc0bbc062e3ec908de4328232dd199e2d5e16ff39a203dc226e8744c092e1c8a399a82ff01f9119fce87e26923a1a0c3039d45b3012358497027e873a6370e1cb801f61741286d9436d236d90db8b9f8434201a181a1e0d160683834b81b1c06cc034b04a81b6f4237d0c988c9743160e7a91b9c0def038881c842ab439e94aa48225822d4856644c3012204ed419410db28db659b0acca90d080d0f028a0289c0d900dba036602dbc6b6032de0c70e78a11be955a047fa29790b7207164372950e8328a38b81d2c0a5e4aad237b90dca0e8e1cea019950ccc35461b580d5147d74186095f4237d0ca2850802950286c143439b60332a3a191d0e87464372837381bae06f0071381c901cfc06fa047fa114515bc84c102dc824980fb08c8f1a81027bc3e0419c40c3039a603ec248d50e48872546e701ba81bde0e9716c0a18e00c8c0c975b3a87c09a828d4080c98b96b192f061a056fa1c910e4c8dce06eb81c181c36c4fe7176850802950e63d1d0c86e5039c8311d7302861a04dd07b88328ae2cd0e748e7746e701ba80e4207181cc18e5a918360cdf0acb089609108566846fa286c1434396a4743a1d1972c40dce06eb81f910e4806fa067f023fd15bc85b903ec2d4146a04064c464ba18e818eeda1611be86515c59a19950e7286e506f70b5f4a874237d1d0c8e8743a321b941b9c0dd7037801c040e580739073f81c001c4e0724073f01be8188e8624447fa30980c34061803048245c0f708ade422822d980b720926022281f61727804ba03240131509d0326e71ae89571c72813d90c703935428f38e7846f2e4550a28392743420349c1a9e0d9602372267916fe883a08c9824193bfc23790ca08d2e0360836e808f08cb745ad82dfd1b2e92a7034302bd80d3406a8100ea12151074267a2404e38e11be8521051d028f813f404fa03f221f010bfc38bb42950286c14342fcc437281bc00e02072c039c839fc188e86245c59a30980c3406090743a1d190f708dce06eb8389c0e4806fa047fa245c15bc845045b3016e4124c044503ec2e35d12ae38e3434238d584e702799a6dc16f00d8206c417dda11900a8a0b1f42c922bd90c700afb02d00c9e8262a13944f5434ec1a9e06b904cf224f8098a89571c658e319717c1a160b84840102a282519177c15520b84840c4251010780aa8854402e721b390d0c0d1e06ab2fb99b870e2cd0e728e77437281ba81bdc07186e111bd30ca30400446fae055104e087e0443011101d340e9e075783ad80ec00ec703b401da410360410047b023dc0ea2af571c1481141125405280295014b0712a89fa7127387b467f03b590bfc1be3439ca1ce91cec86e506e701ba01bd60e26071b8391c1c9c0e560743037a80e22071a0390839781d1e0e5a03a0b84e9c33217f864ec8ed6439821cc50e6486e506e701ba00de80710038c81c800e5c0e8e037b0389c0e38072403a238428df1a1ce50e748e764372837380dd00deb0713038dc1c8e0e4e072b03a181bd40711038d01c841cbc0e8f072d01d0470840ed64328ae0e437a08665430c0e0c80ae08adf4234816e015f4353a0a9d06515c1c819950c30383202b823aad0b7035020ebd0c1b1aa302b39159e9712045f879b04ed419450c300570456fa16e00cf0054e4235025ac4f7c1bc11bce86e506eb81cc01d0c073c193b11738df684cc4703286e5037801ce42e42924b22e70dee074305c852dba45ce6c9407a6079f81ea40edc0ede03d401d400f4807a1079da3c386cbc37ed429602968149e050004fd81ea91e7cb7c9067f024b80f3c89ba02888c05c11b684621bf70325d0c98863c063b057496a8a11c0062d1b4e99b308de84970dfa119f40cfe1bf287aa9be181ea91a0c263717c1855686f9037d0452737dc846fa146561dc225847fcaf0458bc85fa02ed21cc10dca0e8e1be5a306c4e0404504224adcf852f2af0458bc8a1b02fd05c045b749bfe0c34c02a0e30a6a54375017d81cee6f8e080088df43248ddc10a520a56029701a080d0010144aa483a191d0e874443a2a1d1908a286e506e701ba00dd40dd7037a01bf80e200720039c837e80e000e1a0713839f81b9e0e1e03990383c0df404c90b900dde56f208c2e0a748bd5d112c0449047fa1061085c3362064789ef82002de084e7a05da431122ed8178c05e202f08574913b4949d421002becb994bd5d0800844916dc810610c44885e021702f7c4f7c10011e7c84e4180b811b908b009d64274a2f39b9cc23796e020f3e5a810c05c1e8e846e446da116008c0046204638dd71143636c9064ba1b650d080d0706971b82846f219456e7085100527014a06e9206654338814682380079e44dd0149924160d66420621a1008b2485208008e8643a221b940dd006f0037f01c400e720e1e0228a6f8d09c809d64274a17840842255a11beb7184295028686e588e8743a3237381bae0dfa037d0423c47fc237d0ca28665430c0dc8811fea6e9437281ce46cde6f8e1bdc8def437c21b941b9c06e8039c83a580e6411b3188d06515b87019950c30370713d4218305f700c464dba0a5e874321d190dca0dd7038b01be82ab4297a0b70064417ea0462d2ab418b30e9509db1b6da1b650db48db6436e21a100d0c0d0f068b0341c1a5c06c806c701ad00d98069602372236d254028bb07a32db780a4c89ba03cf21868145c300a42950556924f4ad4c44b7818313d4414280a1205ae2ed708df4328a325d0c9886381b5f229380a50051805178db240cca8e8643a321b941bae06f0037d2c3b83330306c6d6035450ae923d19176c163153d423a3d185c62de6d4036a243330306c143636b01aa283d192c62ad4c0747a55681b9c0e2e14bd05c2432822e180c720cb74d90236e90dbc8dbf43420343c1a2c0d27068712a88328ada34332c10011d0c8e8743a221d190dca0dce03740375c0de00e2706e781be82e42955a0228211240830885e2e070671030c0da150bd20c7713d423d1d0c1856b60b8486504ae922eec18b40cb746dd236ed0d080686069381ae40db008db42aa2163863f414459b0c237d149c0a2f0338216c447fc237d0ca28a1b050d0199526b888ff430c0183016ec27a845ef817c05b028571474ba1ba8392c13e009f4172d479f234184c6e2f8315e0855684d4a2f1157cea17e84e7a8c3a02ed219040a30073157c28a5e82002237d6a1088a6045581158115c08af03a603b681dd40eef03be03bf81e0e07840207010440ee0b624427c027e80f0c8d0602ff06f8d0e72873a473b21b941b9c06e8072b01cc01d0c0711072d01d05aa24d4cc13fe092e1af1a14a414ac0d060341040510f0c8e864743a1d110e8a86e506e701ba00dd40701038801ce41cf40e1a03990383c64ec09d64274a18b0127c094f02ed25c0418de85e90b5dad41815f6060903b9226e80c9895d2436ca1b691b6c86dc434201a181a1e0d160683834b80d900690036801ad00d98069605dfa236d08dc883b145d846e422e423790ca0b58d42ff02fbc17ee327643c321cc10e6287324372837380dd00710038c81c800e58072e07470389c1cae0e9603a20d6790ce206181ad78d6850c700c97436ca36d90db8b50503420343c1a2c077a469701b201b7406cc034b01918196e88db47732118816de047845ad8b7f8288029380a30051a04eb23b990ee4862c180b826e80c9888db59b0a11888e0413d80cf8b54d1dcd06514332a9ad54e7a05bc1aa30286c168c054004eb25c950c580ada02b601931165635050ef506514df1a4cbc0e72873a473b21b941b9c06e806ff838981c6e0e47072b01cc01d0c074a038883a3c1cb407411aa201e196aca05da5ab801995129e0c6b13af06180328a253c098a84e945270cd1c097484f64323019e17eac19450bd20c2e1aa281de56a8c066543388d5610c88064503bd2d4087734d5541dcc851809ed354e4527027590c58354b48e02c05c93f419f10b7035020ef50510028d01dc9137433610c990c1b597517c02f4506514de82d4f00ccab53a02ed2253c0c68275e14360c6613ad05bc063f8d36d18d405a042a6016e0597433e819fc051e0290014900a4a115f43c32482c1b748dbf4280817f80d080d160df1a349c0d320739439d239d90dca0dce037401cc01d0c071103a08194511b692a003bca816c18d4077a44eb2d36d13ae8465050d8253c1dcc92690ccb33b35a7cb4ff825a127d836e2d4011a2c1a5a08ca301711b71b81367531dd18f40c9d8268e8e864a36322e8328a18940c52062a062b0315c1d9e0f0603cd03e980fc207f403fc82e9c0cbc0f6a58f40d36469c434de427c0d36c13f43ffa19f40cfe07ff21405a6d427fc69a40ffe4683017f864dc39fd0e8286e5037401b901bdc06f263a908df43248d1f90a200a4e0294014a46976933143722373d0dca06e8049701bc00e2006f80b8ca116008dcb01703e2a28bd61dccba867720451437821bc51bcc86e506e701ba81bdc07050386038980e280e47072b0397c0e2207180264b4a5865ba18e42e74100111beb48d03e2a13a9129c041844270d2381ef48a37593d026e8122e047909128cab112ae04c002190311d165c0c26660709672e6308df4517823fd080085bc027525c6522ae88ba061d01300083089ee4218811a081e4100167fcb4361a1f0cba8677234694495055691bdc8def4372837380e200e2704a705c650830845802372c05da00411450de086f14379237990dca0dce037401ba81bdc06fc0723839581cbe33470388839680e300f7a452f226e8187c0c3b085b2100111be85bc04a705c6522ae1bbb020c21f150860051102b8ad10011fe8b77422f02d182cb42379122ecdaa266286e4437321b941b9c092e03880389d9c74237d0a10052a052b02868129c34124998a261812fe06e646e7a311d1b9c06e80497030980c340e27037c03de913d608ff44dd01f15122e0511180b8cd840a4c88db464ba3599118e09de03422fbb82002237d67720451420c21bc10dca0dee037e0389811feb362048b81fb9125c1b3a064ba31e80f8a896a13d733bf4284014a867b488770998a1b910dcc8dcf4372837380dd0092e037801bd00e20072903960389c0df008df42de0286813ae88ff445fa116008dc8450580b81590158e07c542c3213d9119e168a11beb2ea04c72131108a28c3a037821b941bdc06fc06ff838981c6e0e4719a383de913740a1a047facd1912d4336203e2a1fb90a220c7a19b08c9799770cba8131c8c3e1957acb84aad41b911b9e86e5037401bc00df05c860ca2b2394312818a40c540c56062b83b3c1e0c079a07d301f840fe807f905d3832e81ed4b1e819a0a33e80a520a56052d014b81a0c0ffe59c6a4cc50dc886e6437283738125c09fa03880389c09d4897f65670451437821bc50de486e506e701ba00dc80dee037e037fc1c4c0711038d01c840e540e5e072d013a9668e0f7a44dd0100111bc88df59ae827ac0f8a851104fb0cd6011fe891704a70106166c407ee463d0325d0db2b36143420142490a42338847c36d966548d0f024b11a084ab813000c448c2619aba2259941c100111be85bc047fa245c661804ba420c213d90892084702128233c0b44056842c405b2830d155d846fa12e909ec88cf04932fd5862321891184c061a02ff03de91ffc89ba067f0cb6813fe32ef42950293865fc32ea02622255c08a286f04372837b81434cc8a11bc86d946db21a101a1e0d2e035a0427483fc237d11fe840042de0245c08a286f04378a1b941b9c06e4037e01c440e420e5e04ebacc3008308449045f010900b6415a20800884e04b5010c00f8a84944288827d80b722fbb43f721a1018f406d9192f1331426081b910dcc86e506e7024b813f407100713827ac0f8ab0170237211604ebccbb12662b2e00dc932e4596e916a8380a38190dca06e806f701bc8b90c237d65be08ff46f721b95375424bc08a286f146e701c442754130809800986195fa14a8149c0451437821b940dc80ddb06f701bf01c4c09eb03e2a27d814340400446fa23fd129c041844970c05c11b6846063d5328a19560cabd1254155a46f7237bd0dca0dce04fd01c401c4e09eb03e2ac05c2e105c6608a28a5e492b0de682002237911be85100294011450de08de6437281ba80dc80ddb06f701c6011fe89170912828bc0f8a89f604a70106110cc8a9a03f7231e8192e86d946db21a101a1e0d2e035a04274d404225822d486f146e701c440e34072104a70237d2e328488022f079b092ac32385f5c1c8164cc1c8611be8651467b8249c51bc2fbd8ef4100111beb263420a82218110e076903a8a307864b604504295013490e1087094372837380e74c8a20800b23e441701e101dbc8c1e044b8c9590de08de743728375c0e78c8a2648a86e5038283a1864509014039d237380e1231eb426521141113e852802950530d12fe561a0e10073917ab81141113e862442953210860f0c8e80f5207a25eb30897644b31e8191421b940de0322e080a0c7850e648e6743740375d8eb41d110e8c86e806eb8373c0df4c7520e600e86080a31e182002c83d14cc0fc60b87a5b690e408721472321b941b9c0dd706f703a180de2073a070b8556826b88452450f02618ac34c7a063f48529052b014b86404861a092fa11412b0886f0426001b94f2ac555c536806e4038284cc4099417214a3484d286232186863ec29b463e9052a0aab955a8372037b80e0a1331026505c850de28dce0384814302694219915b612520e72873c43728375c0dc80dee06f3b1d486232189117bc0bf70bb5073043992399d0dca06e806eb81bc00df00dd60998972184bb0bfd509b80a470292028fc0a4204de04dd8c008635031c058e1ac6f41eb407b163350fff03e883f998cd43dd81edc07b9631508df4328a18686362319a42d302d380b500c1e0b5ca15c1231e1c8211be8651428281418141e0897060f026d96336134a08008fff024e024e81276079843c4a1e29112e0c1e030d0134509b492480e11065147ff8c629181c060803b203bfc0ff08f7647b32225c2b1c2cb74228214a462cc1bc208008fff18ba0c58d0f0287840207010440ee08772444b830780c342f570623239d90e7886e806eb8377c1bce043e113f0400446fa3ffc110e076643aa23a990c340c1e18b203119596e8739429401b940e1826da14ac5b561ffe315d43ad01d951d9e2ff70ea50fff1893a14b80a50052a0296055691bdc8def437c21be50df486e506e701ba00dd40dd7037801c200e200720070d0373c1c3c0732070781d18627c0f6747ab21324b9043ffc62748ffa4ac70f7a989b2225c183c16da5eeb040047ff83efc1eee8897044fac4a0136e9237184f0106109c80421021004e99878065182002237d0ca28fff184b81ff01ff40780079781f401f7c0fbf03f903d9d1eee8897022821bc10de28de64372837380dd406e406f701bf01bfe070c072381cc01d0c074a06fb81c240e340721074781c6061a630f24527014640a3408ff4332a16c40c22067042b422459134c858502129e6c8328ac3ad0c380c370332a17690c22a57a1ffe09b744ab8c3801ff6b0a807c3ac27912de05da45db14e5986a2100111be865142870287811fe86655374a2dd84e460430257b050014bd065147ff814a414ac309807fdac2c4136e8957184f03e1d617c097b449f026990c2206100332a176919dc0bea0ae30650435121a910d08068906dd036dc0c988c97463b018f0196e8c5a31590651433b030dc0cca85da43088335c134c8bcf0ad108df47ff8c05c605a88db42400118008ca08ff48478fda8200225b812de041842ed21840b824a744328cc2150ba00ba707b523de9112e0c1e030d01141596e86f246f3a34180dd00dd7073781cf00c02188a60f48480183ea14a460fc0f56444b15618225304c983381ec01dbec14e080088df58330c19c0f5c0f56430d0c0290a3208ff46f7249e90dca0dde03780114108a28449042f043e982784008200214a414ac0a5a080a255241d0c8e874372837381bbc0e1a022821145107e043e492b8225c7ab410c856fc10016092889718260b4cd14cc053454890529052b029697a9c1eb81eac87b403d603d6c0f10061a181b214a414ac0a5a080a255852a920e874224811451b9c12712a9d08df5805228b80a320f57581683dad5f062637587708de580b8236d08dc846504638118808f08d2e4697a1a610d080686068781b640d700d0e064ba10310c7809de054713a983282349d0d2c8684068b036e80db8064c464ba31d80c780cb7462d15d28ab0a56092aba86e5037801ce4188c8c1b5af70fff030103b1c1dfc079607cf03eec0fe00fef43fc81ec9112e0c1e5eb1092e5faf05c2449b03c5c0f2412624942909d97f2a23790ca0850403db21eb10f7c9b0448f29dc082e1242751a5c869843420343c0d440d9e0d82012f90b9c895b1ead2a440f5d0bda0b9d09f75ee90c6609d5054e0ae3065146f7a1be91b9c0dd7074b01d180cf8199611be865146f703a185f8ca6e511ff0651474301d280cca8641318d08de57cf865097d108de8f36015010c68276a0d1c06aa022709af838b21c610dca06ea0743039dc9ae4237d149c0a2f047fa2258159c87204390a1c890dca0dce037503a180e7407491381135c8697034dc092011e20b680b6a219708df53528bdfc11be86514df1a6db40e72873a473b21b941b9c06e8039803a3c0e8205da431a0326d0c820665450d89c082dc2297a1b9c0e965b030dee5310a1b940bec6f920bf405da537fa1cc1143606e5052f23a38145e270211ff08975ea505c247ff8b9d114be0530029882e6c0eb20eb603bb03bbc1e3c0f8e03e401f640fb407dc07dd03ef90fc007e10407017140b9009c617690bd2d112e2f5242948295814b4052e0aa484509699a14a82ab48dee4aaba1b940c34bcf61eb6af1a17a121be91bae0746080a0bcf05e823f1e2ab4bc421bdca6214372830b80e72311a0ca08cfe0d5d015510d7286ba46bb235dd0d78868403430343c0d120d16069f81b201b5606b40366034ac1b6e06a503262325d097c8630432901428199e052645bfa8d7c16de8b1b11b706f0437283a182028263707e3a33f835742d3c0fad050058bd0554435ca1ae91aec8d77435e21a100d0c0d0f0344834581a5c0dba035401ad01a560db703528457c12fc84be449f0255c5dd88a56052d0341820288fc74743219310dca062c0388011b908b0276a11bc88df432821141088a0896047fa245c08f0850902932144029860f6f42560145009a80f7f465ba133913f606660667019301f8eabc15ba50c1e060d818301eb697010328219455d382ea8022821bc11bce86e506eb8391c0e600e86039e01769202806654df1a98dc0ce205f007e3a15510ae28cfe035ca35d91aee8b6603420343c0d120dba0366036dc196e8b7f4667864c8200211240ac42db9437821b940dc80e4703980106115be8a9b0bb505bc0297014a02ab48dee46f7a1be10df486e506e701ba01bae0729039601ce40e480e96072781cc80e8c1be342ed246cc0bec05f0057d015510b440fc7456fa35dd19fc1aba055f815840d1207d646db816190c5819320b84865047ff8b4910b940b97030103018180e0605032d032d80ec40ec7077d83bf80f2c0f9e07dd81fc01fde87f905c38329c138c2e024297014a00a54052c0aad224bc1bdc8def437c21be50df486e506e701ba00dd40dd7037801c400e7206f6070d0389c0e480e96070f01cc81c1e07460df1ab8bd112e2e354306030e80ac405da42f80adf86232b530185c262107fb233f8c3ac1001113eae110aa72217810be042e170f0530c188c95570617098841fecad4c067f060947e74194518360c3a094a019950ae287ba433c027bc0f8484ac0ee026e609ac410011034042002108276909d285e1027221769185c0bdf02f88311913de91b308d52ddf467d014a414ac0a5a0683040512a920ff64743a1d191b9c0dd706fd0389c0df4172142002237d08a08449044b0553911fe885e021705da9122e05b907eba6ce8192e8638063d027bc3e14b4cc0f64adb4531b8b6f408a08449044b014005b9eabc1050d898844d4a2c5e42fd26ff846fa14005782262113528b17911fe8a5e42fd0249c4dfe950e463301b940de80e8e0d7aa58c445fc306c0c181701022821124112c05620228ab5bcaa7419451fec8cfe16aea306c0c1827a84b808b5f10de086f146f3a1b941b9c0dd706f701c140e180e47074301d281bee073c02648199537c68bdf02f8017c45b022d9442b10adf846fa19450ae28adf426d033dc16ec056103dd2552511fe891644fd811780f848fce4256061a825f42d985bfc237d149c0a1a033e22dd847fc114108008449044b0158808a2ad6f020c21b9921d08dce02f801c9056fc100111be8651442f810b815be87244392a37380dd40def0743837ec11fe866545bb028d824a4246c5b7c61d515f62d3c16a10b5105a981721422821114089204ce44cda55390a12093f0427048013bfc37b90df486e506eb81ce41d1c07460b18935c82840b1dc26741aa10d528686068781b680dac6c6a0de086f146f3a1b941b9c0dd7074303a3c0e78b2ee183c089716928b2dd08a09eb74617018680de086f153d421b941b9c0bc63c1b263708a108de432823ffc59f0850205030281c0a080756075783b9c1dd40f17078d03e3c0f9807ce03e821f481f4c08e60475032a8195c1d1d44e3074601f548d06131b817d84c42155a168085af03d643ffc36088d0f03548369c58ee04cc426721280305423791ffe2c8a420502298114e08eb074d01db00ee80eee077b81df80f008782078302718599e852e0295055691bdc86f8437281ba008dc8708039c81cc81a4e8d2b4df1a1a100d120dba03520457c12fc893e0ac3098e0baf4b31d19f40529052b029681a0c15490b5e175e965a01e1519fcb30e357a882a597227a845db06af44414097e449f08e90baf44d71143658c6185c175e460f0225c2dbc311a4c6e046e4693a34ad0d08068906cd81a9012fc84be449f0255c0a002ca342fb0af05183c5bfa0b84a62113528b1790bf405da439821cc50e6486e506e701ba00e100e1a0392038380e882c390ac303b7d099204a002e72256c2e621dc61ffe2b5b467d033f80a3c0520161922d1c0ec0077c079383e681f6c0fdf03f921fd00fec89c6131bac768222845082800b1c90bec1c335783262113528556858bc85fa02ed21cc10e6287324372837380dd00708039201d1058720a5e562f8ae7962d4b0f539ec6f8d57d68739430612c1846fa19450bf405da439821cc50e648e664372837380dd006ea037f03a380e480744070f8b0e414bcac3d0332a9cf44e0408ff45178114109c8044904ab26f0846fa28d811fe889608a108df4328a286c143406654b808b02937fc237d0b84865047ff86f08572086250627018a01d9c0768078383cd81f4e07e207f501fe80b8807fc43ff227184c6e2ba002800af044c4226a50aad0affd1836060c139ea5c040bb4873146e701c90580c0a5e450d023fd16ec045042b10570828d014600f7887c44256013c1377e4d6211beabeb42fd017694dfe95e543982286c0c3406e5052f21ef11d1c1631138101fa111fe986a0517848f825f410010ca29be34db681ce50e748e764372837380dd006fc0387038dc1c8e073006f501c440e340721074781d040bb48634064daaf2814bca72214b0a19e409d4a70a042385bd445fc237d0ca28a4e050d828684dfc0665447fa19e024a410010ca28b9e0617017d8188e90e80de821ce50e7486e506e7037b80e1c0e47073583a181bfc07110aad05c854c50041844ab02a6c10bc05714b9806fc817d684e4033c040fc275430785730295e0e19217d84c4205da4aad2913838421c250dca0dce039801ce849aa8c2e188d08de47ff8457d23f4120b06dd236ed0dbc8dbe434201a181a1e06890693834ec0d720d5606cf025f9097c895715b2a21f80880044103a601d381d5c075a075f83b180eca8ecf03b5227184c6e08db5419098845010955a060f0a0083a94170936082b6002e7298484a3c640c2e1410010828041513260ed6820023ffc55b4882f024c812701276049e03a703a7c1db60f1b079381e501e5c0798479b03cdc103c041202e902ea8138c2ae246830acf40f128c1e044b88c54268c6c111a1e0698069d01ad00d9406cc036f0a91515f608de42800ac350dca0dde037801bd00e202b2205bfaabe008f084801591a14a8087c1146117e13a611bc88df43282194516ae0b56023c232dd122e28c00338814990a1004ea4633019950e8c8dd7037d023fd087c45aa11bc8dee07430ac0c16fe8b57157a211e10a1028c00a4d08de432822d9855f0047842848149919d40cb745b7a1999571c194151800b6e0c428526846f2237d0ca0865145ab82d5855288478465ba1501122e0671071b223fd0cca86e803a4270282c52ae1912a0f3a8328a38dc1c8e0e8602a7019950c3015c608008fff151d2299814ce053403ad03adc0ef0078e03e483ed81f6e07de07dfa1f881f8c081f02e881750138c2a464683019450a002a4403d726c111a1e0698069b034e81a9c06a9035a01b280d9806de03710a91515f62a9c42950556909300dee46f7a1be90dca0dce06eb81bd00e480746045f86bd518cc0665430c0adf8743a37380e482b7a54d82a824372837b81d0c2a9405bfa2d98a874237911be86504328a16a416ae0b56023c232dd122e0671047fa1995112c0c1b1381215a124a61d2611bc88df4328219450e2c0720052f214400a4c850a0284832dd08f08671048b82db816fe85a902b321595112c0c1b24e908de4328216f00a100a1a050d814995180047845ab82dfd16cc0cea065ba2dbd5442150e437281c800e5c173f42d9018240acc9189422281339090a84c842c006c310d4486a54342034581a0e06bc1143040c912a07e4951385c2860f0225c159c87204390a1b941b9c0dee037885568b5e417091ffe28b103fe03fe80eca076603c083cbc0fa207f207f301fe0544889be04df83ddd1eceaa251506a2e194c8461a8d864a7a90bd22a19541b08de45bfa2da80b68047848e0022dc088c12162ba485380c35025f94b0c04a10206295d81a0ea2b5034201ae42aa457495404097e52c3012840818a5760683a1a100d7222e545a308de4351235191a8e86a4434201a181a1e06890683834b80d900690035a01b301a56046e446daa2ec0a4c8482022e295811f241844b18c3ffc53848a5a02970a7481f9e8fff14ee03d9d112e29b645db031b80c20a4ae0ca28fff14c822ed84f5205da47fda1cc90d020cff242f2908539f0681067f86658328a3ffc1ece99da07fda1a0419fe066543a221ba00e642910430805da87ff8a5d5531e29bd548429b987ff83f3d1ffe29b207b3a1840112e05da439821b940de011421ffe099614d6214001ff6a7a94453065147ff8a641176c27a9025001769529c0ffb44bf21cc11ccc8c6a035221b940dd40689038801c580e700e7f070f834ac0c248c9b42372337808b0a586524ea5721ffe052a0296055691bdc86f8437281ba00e20073202ed22ed80bca0bc7030803d9d13b4845802372349d1a56868403448341c1b3606a435ef0fff14a603fed52c8222945db089104f5205da44bf23d9d0e60893e044b814300dca0708134d19ec4c5206204cffc297913ac84f209c90897028628dd82e1217391b3686ce434201a180d440d6b035c81a80097c9b0c0d7f887382594176929cc18021ffe28f4148803f3d0a000c6a1495a2ed80bb48730548981b941ece8e6e073f812800c000c9f464da25f90b3c0638035121a911fb48684034481b041a560af602372821508b280761ffe15d2548d03d9d523e868406838366c35ee982b42008a3051f24349c1a7606a206b581ae4a36c225c0a18291302ed212a451ac94a8134d0730437281bc0b5e43ffc51f805da439821b940de016bc07b3a6c111a1e0698147ea128012fc86a2435221a100d120d0730c918a02ba50fff05db0574931400f67444b812a40a1851ae1ffe052a0296055691bdc86f8437d21b940dd00dd7038401c400e680e7f039901d180bb48bb60ae92a37131400f67444b812a44d343ffc1f9e8c67053f0a335178c09da422c011b91a4e8d2b434201a241a0e261230570fff0844a17a10b3c093e07ed225f90a8806a2526e81a101a0e60ae16f4939611bc891a02470247c45182dfe11bc8650448d011e1120c045905bfa103119d4046416df08de53a8a102010fc087f02200110411dc074c075703afc1d8c0ece076781008080a047204e309f6d1a0c263702002194550dc8609060f01830183607524b808a20d0bec1be3487401ce50dca0dee073583a182ab417214332a98a018fe0418454d926d832829cf54c4206710aad0a1d8500486a246a321a100d0c0dba0354286f83282366d1b3c868406878353c0dbc1885099d065147ff8a0850d080d27069d81a881a9e0d5f06b3036580da4046e446da12f912fc845804ab8a0c84c42155a1420a1b390d0c0d560b5e01d490940277f428009fb80a4c9b664288013b80c148eaa433302d584dfe8b7f42fd02d9836da273a0ccb05c243282a02150040d5646aba251d0d0c0d0f05c302ed81b7606a1137fa19990acc1001185c05f60623a43a00e7286e506f7039ac2ab42628020c22a6c2e60105a07552119475dc10010d540d9b1404230b80bec0c47487401ce50dca0dee0735855682e42a628020c22a6c10bc1730022827adc1d5488960abb040a0753c98844d4a155a14008a0082d781d4a132c9f9a11be86a44344834ac08dc88db422c011800a0027ee08fd2144014bc8a1a050d823fd4dfe85fa0df2a6e98284014704dc8a7220af2a30980c3409ae1d4f05c2425f225f9094005ce44ad825781d4e8eaa430d0560523fc17090ed49af203ae29eed14ac0680080a23a190dca070813e209dfd0d080d9b13e48173928f04e5a448827a904bf21d49127c52fa0b848c1e139ea1d490bd227a902e72366d0d089dfe0b84a7a64304830780c18075253d4217a44f5205ce46cda1a101a9e0daa036c813390c98850a0c61224436bf05da4a741be693cc03a9d0c340c46439ca1cf10dca0dd706f70379c2ab40450444b82258abb4269c4f22277d44fd83aa94efe9b98205105c242f4830b8188c873a46e701c244efe868406cd817394488097e449f012800ea48897028609a6868f8349c935417090ca0a768137fa2ed8357a220a025f225f912b605ce46cda1a101a760daa036c8251d0c988630432901428daf4237d14361631431b03a391d1e87484372837380dd00dee038701cc01c5c073a0389055680bb49be3452f22f182e2c935e2df108de432829d050b4805a503c902dfd1b2c86cc43420343c1a0e0d2a06a3812f938b025fa487a864906830271936a419450c180c1b24b70618032085e152c9019f20ca287394af8a1b9418cc5be611bc8d9b46cf21a101a1e0d96034c076185bfc237d0ca28a1a050d823fd0cca8b7623a7065142de017e80c181be34db681ce50e748e764372837380dd0070e0747839680e8204e4431a06f41193686410643819952c62168211bea6da431a022e808bc090f0244099682754306c18cc05b10ce117012bcb0400446fa194514340a1b031a023fd0cca8c9b4493018600c8005714218854e82ed257950e6097014372831980e2013aa0ca286fc07430125116ec19964db41be3526aa31190bf407304b80a1b9418cc071013ad0739439d21b941b9c07300388a65982002237d4c982632445581158115c08fa047d83bfc1e0e078402070104408f42637133989a504d4a05000228a9ac5149c26bb135d05da9355073082fd06f8d0e748dce038897338328a17692bca92540e650a5e428409aa10c340450444b855750dca0dde087d0772534f899d877341c590e3086e5037501cc01cee93564d2e8dce0398893550e7286e506ff8389934ac1c001c4e14e913d50b9e02fb030b837c68739439d239dd0dca0dce037501c140e180e2606ff01c440e30050002282225c09920956133ea2938274c2979136c050803b9299d81dcc8c8609ed05110256047e825f416f00a54052c132c06f8d0e72873a4372837380e600dfe038881c680e420e5e132ca2e7809d289d644ab2319818d40897060f016c83cd815a22e66176a0bec05fa02ed21cc10dca0dde037f01c40087c089f444b82558274c100111be8886023f023f80ec80769040d810404c6e089f421f237791bbe86e5037401cc01d0c0e760878217d926ac379d4c4e8dd702fb01cf0df1c91f9305c142416ae12160892106220668c474398241200dca06f02e43044908a106f046f3a1b941bae0730039e24d586f721be10dca06e8039c81cc926ac1b911bac86e506eb81ce41cce05da42fd01830312417090d480d77025f225f917b6041e0aa905c2432823ffc4b0a25d6420088f90097c897e441d01284083c093f020e011b91a4e86944695234ad0d080686068781a240d1c0d3f035301aa80d5c0d6f036a01a680d980d7704c782dfd0aa89f2105ed85749151c8c4e0627818a0195620854613812150a3809ae0dfc84b2846f2349c1b2c8f6a11bc85c24328296d408188d074342a34390d08068606878349c0d440d6606b581ae41b2c06c9034c011b911b6897e45bfa246c08f0845a02410149919d40b6f458d01551177c29da0b84884e1248a1a101a0e0d2e03640366c4b3404be52c30255c12be095a0257017390f788fa707f501fe80f88861a05170530d493c8c1e093d155a846f219411a8c8d47435221a181a1e0689034801b301a560b7f42372236d2540091b042b8119008b8a26716df25790b8505c242d482de84a9a8b8612b0095d9492286840683834b8494804be44bf22ef8e5e423790b84840c4683a1a151a1c868403430343c1a4e06a2035c81ae00d30046e446da25f9120c0bbe023c21551118c2a3a11bc84010250814e812fc86a246a321a9149ba8684034301a241a5c0d6f068b834ac151ca31e0ada88db846f2237d0b8486505262a1004083224e5431281898189c0c4f031403e9c1fd407fa0ff681fa14a3e85f602fd017690e608732437281ba00de006f80aad01141112e089603da223fd127e091704bf21a891a8ca4dd434201a18153e0d2e068b88c7823c4100111be9d1b0df1a10610e72873a473b239dd0e7886e506e701ba00dd40dd70f5b837b80e0a070c0713039380e600e6b03950377c0e300de703da213242ab417214228224fc297e085f042f022582e6208ff43de293c00f8884ac0288825dd09e09bbf0d4509fe0ee085cc0145e09ea457d0176914bc84e604e7029f82c4c17092ba4a4d345ed8937412fc841e041d1cf0835221a950d120d16069581af008dc883b0aa91be342fd05da846f212f926b4154f035121a910d0806890a83a341c1a5608db448d05594aa1c8e8849808fa707f501fe925bc17090b9ca3b251c1a257c0d0804be4aa78341d25241709171e248e4427092450d080d07069709290097c895704ad092790f7885280aad2186829868c1e24f50d46435221a180d1206900695a39882002255c12b404ae03de21f110c340a2e0a61a26dd183c0e1a4c57a47f869381a8824fe236e08188d074342a34390d08068606878349c1ad606b9035c01a6008dca44211b709173f7b0a2e2ac308de42e1219411ffe049a049b024dc0f3205c602e4849890d448d4646a3a1a910d080686068781a241a5c06aa036a036bc1b7406a806d3036ac0dc206b40366034ac08dc88db522822de8120c047844630246809180462031f06f091354066a030a1743846f219411ffe0b7f448d811e108b4048202408317c0a4c84cc067503058990c2379120c0478446302a391d3c17090ca0a418449b01e64100e040602e30172424c4879c4351235191a8e86a44352a6bc80d080686068781a241a2c0d6f06dd01ad80d980db7035e029d80c988c9742aa22a390c74058c065ba333c5bfc877044a80fab076b01e181fdc0ff707ff02718466e23bf1200a10042ba4895f02a30553c097c86a2434204e8c1a0e12a0305708de42e1257490bd223d611f3810311a0e8d0e43420343c1a4e06a206b581ae41b2c069802372236d097c8b7f448d82f6c08f08554422d0a7691f2025f9127c8e9a11bc86a246a3a1a910d080d0f0344834b80d980d2b05bfa11b911b6845921ef052e0295055691bdc86f8437d21b940dd00dd7038401ce41d1c073203a3043c10bb485e002f082f1826b886704ac302d78c3ac8dc9127c23a30ae928ec9127e23a647b5a14a82ab4958e044b83078aabc170908188d0743420349c0d440d6b035c811b9097c8bdb0f0d0554849f83dad0a18561208028e561b368d9e46cfa1a101a1e0d16068f8349c0d30068a046f211b9254057ce0b84a38343420341c1a5c0d9b02e72257c097c8d46435221a950d0c0689068b01ad81a5606bc2aa105c24351035ac0d7204be44af8215c085421ce42e721b391b3c8686068781a700d3006de451905c251af2100412fc86a246a321a910d4a8684034301a241a2c0d0706970366c0d6c0d2b035e055402e741448d2a423790b84865044bf21a891a8c8d47435221a950d080686068781a241a2c0d0706970366c1b740d1706c701ad01a5606bc020621739467e866a05ad8149908f0891a11b7233d441d846e82e121551463c05ec05eb064e02d741709170c231b04bf21a891a8c86a44352a1a100d0c0689068b0341c1a5c0d1706c7034ac0d7822a0117c21031461e053a118f04a802d742379120c0907107d093e025003dad112e050c0ac321c210e1286e506e7037b80de277920ccc2301449f012801ed68c1e0286056190e1087094372837381d0c073a26b9097e4351235190d080686068381b400818853a450522d15172a1a101a0e0d6f0206212840a74097e42aa2351d0d488a8e468781a240d980d2b05bfa2c6846dc17090d440d960370025f916fe85de05df0128009420bba02aa2103123120cd64342a40250d0c0b6a035c0a8e82e121941457c868403510365812fc8b7f45df012840aa8840c4342a34390d0c0d0f035c01b7820822a3a0ca08d0706dd01031196e84a1029d025f9454e15520b8485de0250810311a0e8685434201a181b0c0d96035c0160516fe8b16151d06a246a3a1a101a1e0d6f036605cb854748974097c86a246a32351d0d48868403430343c0d120d070346034b81b740d8e037081ad00d980d2b09502285846f2194116f40b5705ab0489c23c415142aa489fc0aa8842c11b706504667819a45dfc23790b848650454f82eec0bb8226e5138a19a816b60526423c212381234216e11bc85ae4483046e846f2194116fea266023c24624196e8cea2a5b08de448f0246c42dc23790ca08cb742d72339c0908149a0b84885a042b81551177c097e435221a241a56236e0b849af21114a88b04488097e425f217780942064c436ca36dd0d0806890683835dcc80c23790ca086a246a32351d0d48868403430343c0d120dba06c701ad00d980db703262325d18b40cb746730339c16fe8526424205ae82e122ef81776628a0b849abd1105012f94424221f44af887390b9c94371ad705c250fa810311a0e868a4342034581ad606d906cf829d8192e982c0b9d05c2435ca35dd0d08068906cd836dc2f5a173a11bc865043512351d0d4898ac43420343c0d1218d3436401ad01b6e0652032626cb80cd00ccf029322dfd123e2dbe0b84a1ed04bf21a913158868905ed036dc64bc1709083c055445ed817391b3686ce434201a181b5406d9035c01931192e8a8e431821630d9f417090b880b8f03ff262b02bf2897e425f21b650db88684068b0341c0d2c71620802085a275505c243282858119f40d06052b0296c437685cc05cd01898195e078202e202e3c0ffc84fc415105c2432828679172c0b970301019681df60f9e03f801fe4170e0ff6480a213f01d0c86e503840566c386215e444bf212f91a56893e0344856181aee1e432ec905c250bd05cb4432a8530029881dd80fb215a4154d2191477b01e483e3e75060b84a18c476b8201c0b8c836211bc85c24fbda201808e207854d79084e4428a86b946bba1af10d080689068b0366c1b6e06a52fe12174427e01fd81f8e078503ce1dbe82e1285b50a60053103ec83f1d26182a9a42d48ef603c91f0990b2085991dae080741b11dbe50aa078582e12171825fe07853b7d08de508621028102c08a7077d81e0908dc66d465bc62d50b540536081f0d9782e121941357a05c142e0216b0267e05ce46cda36790d080d0f036c81b782184325e0b848aab4555229d91ad686b6434201a181b360d4602e722f6c25f4170942588d0f0366017054252064c46dba1a240d480d77385106a2035c9f4282e12351c1aec70a20b84865045dd8333c155685ae435d21a186c74365d0d988686068781ad81aec83160b8489f702372349d1a56868403448366c0d480d7704bf212f915568aaa45df1f3e82e1283a50a60053103e401f640fb407dc07dd01f800fc20aa6435ca35d91aee8684068781a241a5c0dba0366036dc22be05c142e02431c215a1f6307e3a2bb80fac8faf44e30816d09f044c641888792079501e6413ee126c43512351d0d488684068781a241a5c0dba0366034ac22be559a0f388cfe027e06bc824d886a246a32351d0d4a868403430343c1a2c0d2e06dd01ad80d9806bc0ed0829d8555c83010c4a07f403fc9f7b82e1219413f14862606270313c0c500caf032c01da01e0e0fa707f501fe80b880b8f0653032ac408a09f70acd82718414e07fe502620579048a82880818a03a102d0fdb87ff8116408dc8694469521a181a1e06a806d301b300b828b5a0305015e43d6e07b4449f9f4f9039810313fda07e84280082100af2205b07eda82150d0806b94003203e11bd08de5027029bc0fd0a07a4342034b80d8804784ff7a03b869381ae41b2c08db455321701163480ee0802203a028003f6d138c206b50270708c3f4423790af21d1b102d81fa1254e05c142e0244c440bc8684069706324fd9c349c2bfe1608154d059e3a43203803f421400e11c1931315806d946dba1a100d120d0706bb87710206462d521287bc20c9898ac025f236dd10b4068906bb8aaa867f014780a400a4603ff22718157680ce1a5c06c40ff784788e118fdb900ea1190914c7e8508b40d8748f5846e8374074185750746c3f341fee03f42806040561ff61fb708de500ea1a101a4e0d6b03630365808dc88db453b02a9916340b7e448305ae868381b100818846402a28591846f23ffc3fec0fdb5000a1a101a5c06ae036207fd008f08459023721a510d0c06a806d301828400684460e1987b48f5b846ec3da4349c1ad606c606cb011b911b693f0022c82a990b5c0b1a16fd059e02801d218ff783f6d3b8207c4423104f184631b7f8ff4214e4116c046e4583a424834a4237911be92a70bc607ecd0d080d2706c30236d08dc9fa1022c07ee80818868546872700c0d0c0d0f035c01b000d300d7b023c21570122e048c048d82df90b520afe055322a3915ac8c260623a1ce50e7486e506e7037b81bee155a047fa22581434245a08580464023082a9915fc0b7e42b48b6f8200223791ffe0d07069701aa80da8040c4950221380d28841843430361c3f42047849458309cfcfc2d5c08b42c1a122e1eee03de22568113426be0d728d77434201a241a0e0d2e06958140011bc92a0046da11b90fd09d2142cf06fd47edc2bb83e0a1f143ef70c9f4ddf0c9e828f0148022be91fa06dd21b790d080d0f035c83678fa1427dcfb6414e4555c341d1a1c86840687836580dbc05c14ecd85c086dd01b30fb741b780b829f630b811f1f0fa607d7d3e708684035101ae43e7a7d0a3e9e16ba11bc865042da02da887947d5c2064327d161e874046e7072a860f0189124605ae63c8c8d0f036f0457c0b8285c048989f45844791ac846f2241c0908267a1a0e868a4342034580d4406b906cf9f42855522168386212fa0b849c2b025f22aa917b6173a1b3c8d0f034c01b7822be55a211bc86504697036e822be05c142e027cac08f08b5b0242032dd19d47c9611bc865042380247c264a866a0293247e80d689d3d12fd08de448f044e86cb21b310d080d0f06838351c1aec0aab4f23025f9083c10323a828d96436621a101a1e0d070695035d815548aab44fb95b18edf275051b2c94373b6705c2432821808180c0c070302819681d8e0efe07cf01fc0170e0b8e06538195815767b6611bc84784f6f234b9085248a60a6c706a1236236e11be861a0623a1ce50e7886e506eb837b81bce08ff4aad011202284349c0d7c046e441b8abe846f2113908f08d1e43430d2f8200223790ad21e50420081064138c1d1b020c279b90d080d070347034b81a6e06aa06b787adc0f649ec20f4da7af108e0113a1b2e86cc43430343c0d500d2a3b951e9b424007ad01fec84fc31910c1e044b85bc0b7e4100113ee0459023721a511a568686034481aa01b0e0d770f4f03f393d4207ba430d079ad188e885f381309ae428e07488ee2c14e4154c9e54151d08de423c279e00b808b7e467f01478148c0ff64f43a22792c1c89ab434a234ad0d0c068906c7035dc3a1816ba135c049043dd2118008c408c6030d01f091fae8c474643828b812dc0739437295d4846f22d98123c091f05b5026b81fae87ba454d018688cf4349c1a9e772a179e150211be8651430d0311d0e72873a4372837381bdc0e470743055d91d1e08ff42b8a307816cc0b7605bf219950b520a1e211d070c136f0b57045b82df9162c160a138c1d1b0f1883fd919fc04fc0ef1a79191a1e06cc3c850d4706bb012f910b42aaa0b8085c14f1922168097c8d46435221a950d0c0689068b01ad81b6e06bc032627764555c44c4555478651a5c8d2f434c21a100d0c0d0f0693835ac0d720d96036483438081889f702372236d08c20464021602dbc154c8b7e457f0a768efe810311a0e8685434201a181a4e0d4f035c81b181b2c06b83c170705038494ae846f227dc2b36846e446da14803bb0047844630246c151c0b7e455322bf82d741001109c04184224827dc3baa8d274695a1a100d1206aa06bb82aa910b40856026b01ee90c340c47439ca1cf10dca0dd706f70379c2ab4114208188d074342035ac0d720d96036c82aad0b82864c42bf0a76846f21204099c771611bc846e446da1184118e0464023c21f091fae845a0ee08fce84fb811b91074083704cd870cc3d9413f01556841e12fd059e3b7f051136e309fe3a431d9e0ed9876e51a5c9db63b0b1da14ed5a36e914de0684035c8aab82e1236590d98868406878341c1aec154a38311da146dd21b790d080d0f0351035ac0d720d0e0ecc840c846f2194122be4b8a1b3c92eb46879239846f24284328423790b8486504555a2aa90a8c085a025f225e9148c0bbe02e0217050b9c8d9e49758343c14ec86de21430b6e08f105c2469721a610d080d0f035101ae41a1c0d9e020622aad15548546042d1d3a8ea8075043ad21d700eb0a34b93adc1a621b7486de43420343c0d720d0e0c65040c8ead075851b7486de43420343c0d720d9e3abf115f0eae85c18eada14e8555c457c21ec1702383c170a0b848d2e434c21a101a1e06b906cf02aad27de053a0b9d05c246cb21b310d080d0f06838366c1aec0aab455524fbc150e05ce429d040c84e384f1846f219410b4805a516fd041e0687835d8555c1739177c25ea11bc8650428102818140e0504075783b9c1dd40f1707c701f301f3607ce03e903e9811cc08ea0655032b8157609f73a3b093f13351b700de88311d382645ce0b381d183a330dd6480e1bed854f1d11867f014990d688d0f06a3836d8384c25fa1f548d060280072e939a6742215548aab442d014e420643ffc39de097e425f273e50d080d1a0693834ec1a9e06d2023721828116c1abe128f05c246838366c0b9c895f05ed81031116c05390d1a846e82e123ffc0d4486a4434201a241a0e06aa06cd81b440da80daf069586ff0386285ce446da11b915cc08b602062257c0852042c0463826a818f606150bdd05c245c3014e0398086a2435221a950d080689068b0341c1ade0d2b035e0155115568ae6046da6ff0be0c25f9094007ac42701c33842d0215cd1b4170938a68572057302718390a8b8605db070d91ffe06a246a321a910d080686034481a380d5406d4034801aa01a560c27046da11b9393c07b64e0d9c9b84d5a26b910ae113a2574061a0623a1ce51cec8e77439e21b940dd006ea06eb837b80e180ddf038c0379c2e42955a022821114296e04cc0f5905c247ff871b50d448d46435221a950d0806860344834581a0e0d9b035401ad81b4c0d2b035e017390c14046e4a77220e838665ce20b84897e425f2255c38b88d07434521a101a2c0d2706b581ae41b3e046e42e724fc017b6155238a88d9b43420349c11b6846e442b820e8206471082e14271838741c4b43420341c386204be44ab9c468693835ac0d72046e49f80aab82e1270750d080d9b02e726bdc12bc095b03d621ef90f6c8c1e2ffb1c2b43420341c3862097e425001eb1183c16f02dfd06a44352a1a241a2c0d2b035e15e382e121a880d72097e45df0aab82e125fed0bbc19320b3c108308f104235317239fe27de173a1a4e06b92bc7083a08b905aa0b031320098005ce8de886dc0188e90254916121e8c6105c850de08de743728375c0e600e86039e1173839ca1cf10dca0dd706f70379cb90c23791a0e8d0e43420343c1a4e069837f1046e446da22d88bac1194278c11b911b688c6352f046404631b82824308bf8328a319819340665430b0beb83722373d0dca06e8039c81d108b9c6de085b41cc10dca07390623a6dec312410010e728e76437281ba00dc80730038f02add156c853c053d01769152e1062188e902b0c491bb60ca31bc6031221ce51cec90b4037281ba02bb60e8603a09baa88318183018361701188f0f2a03cc847e893641a103574311d0c4885f2252b0400485b22639129c043208310730439921b940dd00739073f81d10188e8624464fa32790cd841520ca28c9f4dcf8c9e871d039fc156e8ab6464fa32790bcc0be70bb5063406331084894186e5d0dca073008d49b80834206aa820021c041c7404c6455ba2ad9086445de0dc88dd643728375c1cce42fa36e00c47490f239fd0dca073007431033839801c78dc04552c2064231846dc45e420042da82c841cc10dca0e7f242b0c1b030617018263226390800894e04a79159839ca1b941bdc556a095826ae20c611d2485a15db874321d110dca06e8039c81cc820b0189211bc887f022084ce83282359c0db41aa30a4d04a012fd08de42e12194110fe04410753a6c64097c897e44ad812800b9c8d9b43420353c0db26c3a11bc85c24328232dd36408dba46dfa1778176e0684068b0349c1a9e069902372437c4cf417090ca08ccf062d17a5846f21b650db88684068b0341c1a5c0696023c211b911b6845922eb05c2432821a890d48868403448366c1b740db7065ba1931192e8c5a063b85ce8328232dd1b74868406d501b640c6019320ca086a246a321a910d0806860344836e80d500db7065ba1339199c193212fc84a002e1225f9097c893f04ad82568d7c434381a8e0d9e04bf21280d7bc170912fc84be449f8128012bc04ae0c4205ce82e1261502e741bf80e20095613b505c2432823ffc33e098a40cfa86b2d09340937074d8201c24d886a246a32351d0d48868403430343c0d120dba068d81aa01b4c06b40366036dc192e864c462d832dd19ce0ce6029322dfd0a1205aa03050223c4cdc23790b849aba440b0229c2988868406cd8173931b804be45ed068d064bc223c267417091b2c97f50d9905c24328268bd0a600531029901d64101c05c80d19a316c34b41a7f0d4b26a8816fe8d96436621a101a1e0dba06db032dd19ce325e11bc86504675032dd1b748dbf4342034581b0c069902c12116823c41941350e0b7f4d468325d19cc0cb748e0048086dd41b651b6c8684068784c950d6846e611bc8d9646cd21a101a2c0d2e06b5046e423c423790ca084700d2f869850d080d3f0355036e8264a0cb745bfa1b311b348d0f068b034a81a8e0db606b5025f9097c8c974293219c818ec0997046da12c9091826ba1b2c119b16ff08de43282247c0a2a11fc16ff065045ab82bfc34a60cb74a628dba851384b2846f2194134680c974673819c818ec1a49023c253146974691c348c12fa34865c260d4886890695846e8a62834fc0d5404b24d1d014990d688d0f0695046e846f2265c135c848c046da68c4695c4ccc36e419311b6e868906bb8554846f217090ca08fff0cffa6370097c98d745ed0257817ae095b04af821fc08820474064ba1b650db48db6436e21a100d0c0d0f068b01a480d640dba06e301aa01b4c06b4036601a58340a86520d00a16a80c1404ce428e06800675c1941196e85160285052685bfa16d09bdc17090b9c8d9b43420349c0db2064c4c7522bfc237426b8259417090b980b9a076701e08bfe465ac33d88ece03c11958846f2170933b488a7045502018334c86da46dba1a180d12069e06c381a9012fc99a70583a2ef84a3c23790b8486504cd221024080404050239066990db286da46db236dd0db8868403430343c0d120d16069f81b041b360dba034f01ac01b0e06b4036601a900d2c097e425f2669c33628b56065ba66a0142e0526428a028982594170916fe99a902e722ef80b028af7458b88db82e122e184a3c18b84a3c19310c5c64960b8499310ccda1a100d4406d9025f2325d17b463ee0ca08d07069701b041b74197c0cc90193132da4d2e0db48db646dba1a181a1e068906c381b300d480b7f44bf212f93306040c44af98fc8328220e8083c058242c222bdd18b6410611bc865045ab82d5808f08cb7428a865b50db48db643430343c0d6006b4050b8526864ba18e4c7dc19410f32126c4351235191a8e86a4434201a181a1e068906dd01ac00d6806cc06db8325d0c988c5b321305c24c98863fd171e18dc04bf212f917b4095f05eb8325d0db286da46db21a100d0c0d0f0683834b80d820dba06c381b300818883a020f064e016fe858242c222bdd18b65cd211bc8b5705ab057d408f0914d428a974382e121f80080805c50c92a1b691b6e8686034481a780d48094712fd0650464ba193118b6191404a3825f90d448d4646a3a1a100d0c0d0f06dd01ac00d6806cc32130650469da1a791a7c868403430343c1b740d6706cb81ac4196e8ce706730149916fe8b57142f0bbe02508155110b410320b8498fc42e217a28bdf023790b8486504326263a90c5c0c5b05ab817391b368d9e43420343c1abe0d66034c01b78944c17090ca08c974326218b818b605ce46cda36790d080d0f06cb01b7821842dfe0d4898d343448316c1b6e19320b8484be4c2a22f68983c19410d4486a4434201a241b740db7065ba18e464bc2a1c5554247c23c424fc088c63160c3019f212fc899b48dc0d4686f7242d40df086fa43740375c0e6407463163074622e706e5074310f086e701ce8623416a815ce170614bc86e50e2d102722e710910e65044906e701b9820c417090d4486a4434201a241b360db70afc85ce8317012800c9896df12fd08de42e12194130b48684069381a881acc1358446da11b930a88bda05eb811680d0a8d0e43430343c1b8e0698036f011e11234091b0293233ac0a1432de1b3e840c468b068a82e125ec10d080d07069704a811a5686964344834580d4806dc2fdf185003f523dad0fec0faa03ff03fd8138c18634250025f90d4486a4434201a241a0e0d2e069592a08ae9261690d08135844ab8256c12bc0f7b4bfe87c68683834b825408d2b434481a9012fc84be449f8257c206423790b8486504bf705fec308485a402d285eb116fe86cc46878351c1b6c5fbe0b84982507e701fa01ebc95d24bd821a101a0e182b449f825f92e0e06a44352a11b90d120d16041d836dc0d780c9742f6055482062257c294c04be4a77257c86a3423790ca0978c095385ee10cac07b244e3060310d080d27035c81b642b2c88db42372325d0c988ae6057f8160016fe8554448d816305b7c341c1a5c12a04695a1a240d48097e425f224fc12ae040c44ad012b80f7487c2451714c385c797a282e123e6c0fa411b746b321ad10d080d0f06cd8351c1b6c05ce4bd684be82e122e18170e05c40bf205f710f9491b7431705bdc35a423790ca085a402d281f9516fe862e0b7b86cc82e1219412f800f5e4b6da128015cc097e4b8381a890d4886a5446da1a100d120d1606b7836e81b6e06bc064ba193118b40bbb065ba15510c74042c151d062e032621b650db88684068b0341c1a5c5d1a2f4497b043420341c1a5c12a0434b25e34ad5c17090db2135845ed0c97846f217090ca085a402d283f781fce0b7f42e7250dc6cb417092f2a8684069381b642bf205ce46cf2367d1a1e0d16034c01a28950417091a0e0d2e06cd84a810b9c86964afca345836e41b210d92868403430349c0d0a0d2f25410aea030c062082e121268126c0f1703c903ca80f32079c478fa25ed0d448d47435221a101a1e06890366034ac1b6e046e43262116818b60aff09928b7f82002237d08a08451444b010b894241031127e083a03d901ed02c523dae11bc85c2420502058114e0efb03c103b7d0edc878542372349d0d2c970743420345809400d9b036e056ac2e74188915b45cfe2e8a237a08b411ba0d2c4a821a5c107e0328236e81b8c0ceb196f08df42de01595159c84890b650bce12ad0d0f1a1d08de43282141013341eb20b6845360c68275a2e38237e0c34136a185c0c8617d705b416ff09f704fd07aa846f2246c11b68696468b01b703264237d0aca8ace424497128aad0451830d09b6820021088108c13b2117e890f024412558328a18a418ae275a13ac84ea422c024f8b84c19450b780cda0b650400429a03f182db49258491907208b83846e822c046e8695a1a240d4825fa0954269a085c27be117c10620ca286180617125b844b815e42dbc189209a496090c490e860ccb16e109c90d0f06db064c8b1886658200229980a680c1e2c8b08df4328a225c0af20624439ca1ce90dca0dce06f701c842ab485a602d40acf8437840c851788ff867b0a5e884a86a4822821cf11bae379e125c5b4a08008a66029a0ace82d705c1892f84ca846fa11f8b44c1bc4229417090ca084380acd857910d288d2a4695a1a590d0c0d0f0344834581b5606cc06bb81b700b828aab43262333c177618c2112e114215d40c2e0c450579044b8acf844b84d28328a59642ca68a560b54217580c0c060803b203bfc094804d043842584c384c30782d4687c907db83f18b4fc5a740fcc0f9603f4812902ce2405211be86514b46a283c0eb00eeb03ea0129009a087084384a1b941b9c06e4039801c08b45c5a2409485a2a2662463a2d0059da080088df44430221c11fc076902692405121201c22080088df4455822b811f60784080a213a51d0c86e50e2106514b38218a418ae161509d516411d0d1640437281b900af2133104c721c091c0c963046e701ba00e120e7604d32188908980c2f2c7f0e8643a221b940dd0070106e7960f8200212701274093b0262a3078b23c30780a1804a40b2621ce91b9c07092b0d0aea0c4904e9452f21460272446f039cc14302c841c0a0af2089724b1073a48c804d0837281c20ac3410010dc80730020c2176914fc0c6e02f4239a91b9c07020262a21784c7429f82b2c2d788dd41c050e0486e506e701c140e1204ca09a105c242372349d1a568696434201a241a2c0d9b06bb81b700b9c8aaa42f60c9783982399d0dca0dd7038083758b07c1c410e2286e506e701b900e041331131d08de42372236d08b2048c08f111900e75159b0ad708db82e0a1701261c1327434212de82e0a57d42e04349c1ad60d960237229d915fc17060b84865043130313864b42d5c16ac4c96120c11720d0c1ada0e72873a473b21b941b9c06e8038701c440e8209d6464da32182724576c2ed45784155495b1155706b946bb21a101a1e0d2e03661566839821cc90dca06e8039c81d102028311a1c4c09fb13df08de42e1217391b3686ce46cf2367d0d0806860687834581a4e0d6b035c81ae00d30068a02372236d25401568457382b9827e00554421601031151c84590463047882e123eec0fc4173a08dc88db441d810b020643119216a4dd20b848c9745ed017b09d1c2b9c2b36154a435ca35d91aee8684068781a241a5c06cc069595668683a34390d080d0f034c15688693835ac0d720d96023722aad0b828afe27e1052e0aad237b90dca073902bc830780c34311a112e0c1e134d0897060f146b8ab0a225808921576437281bc02ae684514294840512a9c925d246f08df46f704948aaec10010de007390228a311d188c954e42f0021780bb492f525fd0d2706cb04d3c2e0c237909bc152d0a918478830d011410de086e5038281c30099226da11be892f024c08ff86f721be50dca06ea03840383c0994134a254053ba26b234ba08008418488e843e822c8478857393048378237990dca06ea074301c60a54c23790ca084be4a96835191a8e86a4423c21a181a1e0689035801ad00d980d2b02932236d142e891b03350b7f84dd813787ab42379097c8d4743522343c0d1206b4069581499090411ba11bc84de025f235191a8e86a443430343c0d120d8e035a01b301a560526446da4a800a14091b02e022dfd15ce16ba08008e4703980176914ce053405770ade846f2170926b086840683834b81b8c040c423c2116408dc8d2a4695a4e8d1a1e068902f602f580d9806a405bfa12f916b60a3b0675914d8206215181554855445738a7689cb84008300a1769246639ba1ffe14e202860f67846f2237d0ca284de025f24d611a8e86a443420286814360d0f03448341c1a5c06b2047fa19950d680d2b048b819c40a4c846e446da11e10a2c84590463840c83420349c23742bb80c340c46495d89b78a5e8400844b89a68230010b811b6843e4693a10649004100111be883f0225010f911fe885e028c8404452f41328268c23fd0cca864002dd067c880a0a5e838521ba038941ae91aee86bc434301a241a2c069e069581a949aac23790b8486504a1b22aec28c61478064ba1931272c0bda02f6031dc0bd4063909d1811b911b69358445384ea40d080d0706bd035fc0d900dba0206210a428fa88e7032a1443832821570229a9034066793b8836d236dd0db886860344834580d3c06b60352035dc0d2c146708dd06e50de109a6422821c251b9c1bc60b8493f002aa22f6c9aa423790ca088ef07738239811d40caa06570510d0db286da46db236dd0db8868403430343c0d120d16036401ad81b1c06cc06bb81a580b5c0b7f49f7811b916de93f002a2055482e12325d0c988bda02f6018c127460dae4237234582752069108b906841b370fff079f83d380f5207a007a7a1e941e8c875003d201db8125c14284573933f846f2237d0ca2857909f6a1b650db48db646dba1b710d080686068781a241a2c0d2e035b036380d980d77034b011b911b693f002aa2151026168f47422c811e1122e091b023102dfd1e7c85ae433304fd50c8c0665474321d190dca0dd70388039b80df40601447fa2f180bc24d7a277a937442f081b941cdc1806107629da15cc0a86155505c243282325d0c98863802f6031dc0c780639031604f6115cc0aaa435ca35d90d080d0f06dd01b30196e8ccf0b8313d449dea1a100ccc4d421a0e06c806dd023790b84865044fd0325d0c98863805ed017b018ee063c031c818b0196e8666066784ef5274613b84453846e87a701e801e7c8f4649bd0f4789d1811b911b693a902062118416de0b7f46cba1b310d0c0d0f035b035d814ec15521074083b04bda15510d4a8d160d7906944695a1a180d12069e0352035dc097c897b42aa21378083c251e10bc12e211bc85c2440781008080a04740497027e8192e85ec063b818f027020554453b235ad0d6c8684034301a480d284dee0d728d77434201a240d240d2b023308db89ba21b941cdc060145e3017809b6419451d0c074a080a019950c3005b8028c067c846fa1c400e72135c4743a1d191b9c0dd706fd01be826bc08ff4467828bc847c286808bc276a0ca29014245d0dba43420349c1a7606a20237212f912f6883a026f094786d50630887d85c0864ba19310c720c5b196f0730437281bc0228c4050819c1cc11cce86e506eb91ea8328a1818181c188a11bc85c244fd04c3015548aab42f6029bc192e930b436e2229c1a2c069608dd0400443b91ed8380a38190dca06e8039803a181cec101421e10b5a02d6023790ca08d2e06dd109f866b0cb782a20aaa83282366d1b3c86840687836580dbc4c460ca086b946bb21a101a1e0dba0366017050b8085ac208305c1486885c08967065082e1215180bd8040c464ba341d0d081b6615548aab42a3029bc206429b8555c29b8968c1cc50e648dce0374038681c1c4a520ca28bc703360c6f8743a1d110e8a8dce037401ba81c3407320707840ec26d423790ca08d9b46cf21a101a1e0d96034c01b780b8285c045ad016b084fc349c0d720d96046da2a9923c805c142e0210b021f68a8e4697a1a1835c4194119fc0aab435ca35d91aee8684068781a241b7406cc06db817050b808c9742d610c2891985da823c2245c47fc16e033e419f109e812e624901ce61d0c8744437281ba00e72073208148c47890b1014828f014800a48115f4905836e91b7e8684068b0349c0d324a821b2c86cc43420343c1a0e0d2e06950237908dc88db422d022d8940c1cc10e6486e50374039fc0e88490a178e176a08008651442f048dd09b4851a092484c9872b21b9473fc226c08c2483e08f08cb7450b81454293449183514125047fc1404229e454a0818846108f10857097d046211b704c5426ca1290264c37bd0df28dce0375038681c1e415e24981996145c051924e10e1a246f08ff4272011784eb421785f5c1709126c498a08b811ba0c8a176a1a1e36da0ca2866e0336058686cd234586b541709093409771e1d061a05750622870d23738743c19950bb491f00e891231159d061a246f06ea0e310aea0ad10c1b242f06ea0e45051911ff0e3a437281cc01d0c101422ff08ff43a32375c37d41838332c1b9438643738713c1a10697410010848042513b50651464fa327918cc416e09581f12247619460992136219de067a165506de22bf11c51c0f0400442f09b782dc056e853b919f8372873088481014831221c851b9c1cea0cca8618188d10901cff068406dd115f83420349c46dc12410a2a32de11be849102490a5e88af85c1846fa24380914297a0ca28c9f464f242090c640cef0399219950dd01d1218d4327e1a5c11e211be865142d302d3c2c3423791a5c0d3708f404788683a34390d080d0f06b301b788fa425ac190c27ae183c13420a4c86841acd040c43420d07830c8185825d432dd2134365a0d448d4743420343c1b7406b408af852687ff83b790bfc1e060dd01cca1e2c8c870f2304390831094f0bb506860d29070106eb115782db0490821a010d82064343c6abc17010b6c475e0ca287304399241bd0dca06e8073f81d10193c8c9f4320104d82e0a436c2e044208623c32182ed431fc33e41ce51cec86e5037403a180e8242260c488c4743061039846fa1945169c0b4f165506ea0e850c9f44eb21d011b9c1c4611bc8650428481428865c1b943a5424fc4cf418d83384142429341a18354423790ca08a06050385268328a1830183605da4332a16e08c5c16c0338419410cd40669133d0e3a471f21b940dd40e8603a110898200210f0087410620d68149a151e1562188e857148c78739846f2194112360b6e046da32dd2134349e179c176a11bc91810ca105b20acd0dce0e1306e51c8f10b648ae098e82a505da83220185833e4285866b417090a642bde0800855a4567210c8108c106216ac0b5721970e3a438f21b940dd00e86073b1173855ba43040a7c10620d08349e08c81032116c11ba0c489038188f10b644c72459922c80be602ad22f3c2ed41260112c114a16760a77156f098e42b8a10010a90054902ed212a020c4194119f6067e196f04004253012940bb484b608310400485b2263912d4094e08310400443d021d820c42cfc86d435d8555417090ca08b8e05c78cb782e123ffc14be053003ac83ad80eec0eef078f01f200fb407dc07dd03ef90fc007e10497043bc2236912602e0a170122560aa6435ca35dd0d0806890697034ac87dc27dc13f407a142ff0fc78891840083662343c1aec2a9a204e8e6746eb810f008740dd6083106e443728dde820022718154c86b946bb235dd0d080d0f0344834b80d980d2b02e0a170121f689f704fd01e851f8e8877021c83418083086e446e7a37590dca06e806eb81ce40e880e6721e108de42372236d120c091b08f108de4328216d816d6047845ad8cb7857710338328233ec0cfc0cb746dd21a100d722a9a0dc88dcf46eb21b940dd00dd7039c81d101cce40ce090211e20bf405f60bb5100a08310b6b219f0dd6480e01b911b9e86e50374039fc0e8842260dca37ba16d405b4046f2194116b405ac023c232dd0d328d161b7f0650427e04265192e8ccf06730cb7855b22add152e422a0e02073903122311d216c898e42f282f982ed4138826341b9439cc1ce51cec86e5037401cc01d0c074120f308de432821ae51aec86840687834b81b7406cc084e817050b808b5705ab011e116dc32de11bc892b024b047883420dba827e015490c988d7743448db786c3a1a186cbc1a186c3c1ba037c41b94743416e424a418c83384327d193c8c6720b30a7b0bb50651464fa32790c640c6708248665883c0651864fa327918ce41420a4c8a2708f108ff420c21be10dd0373e20ac19460e728e76437281ba01d0c0741064fa32790c64416e0ca28730439921b940dd00739073f81d100c428c9f464f218c882a419450e728e76437281ba00e600e8603a0904f8320066583210beb832105da830605da826484da864f2414c19de1996193e8c9e4318817c82ed4327d2098066c0ccb0c9f464f22f1c18fe176a1bdc86f8437281ba00e7207320818062482da0cb7852f2286c332c1a181b0e160a16ee15c609928c1a0bb50c2e0bb5065143060306c8104379c228c2b982b5418912060311e0dd438fa185c065142ed2305c0c3019960c300c1b0ccb0c2f0bb509bb203d0bf605f705da8328a1891188e8c1a0307017690c2c19960a2204ac13550dd71ccf08de43e403e680818847846872343c34c419450d0006820ccb0651450f029380cca8619136f04184733a375c6eb423790ca08d07468721a101a1e0d5f034c0285d0ca811e2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19906 24001 == neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| pos 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| pos 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19906 24001 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 52] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| pos 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113)) (b1 : f 1 = true) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b52 : f 52 = false) (b71 : f 71 = false) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 25, 52, 65, 73, 97, 104, 142, 145, 152, 181, 193, 205, 207, 227] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| pos 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113).testBit k = false := by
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
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b71 : CertH5.Sinz.extAssign p w 71 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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

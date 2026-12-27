import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 4496334851))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 110512261111943) (leaf 110512261111941)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452888604806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (.fork (leaf 113810124955783) (leaf 120294539230241169366663302)) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 1187857))))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))))) (.fork (.fork (.fork (.fork (leaf 47830836371463) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)) (.fork (leaf 86322065875085) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 123708011454623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 99517145063557) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628003266567) (.fork (leaf 100616656707719) (leaf 127005875314855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104984289447)) (.fork (leaf 128104984289445) (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898317) (leaf 33538124849165))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 25841409253391)))) (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 1450033) (leaf 35737416622097))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 64325524299827) (leaf 64324987297813)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 8657575999) (leaf 8657575997))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 112713432342661)))) (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 57730333810761))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125705) (leaf 128107668906181)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 120410416455883)))))) (.fork (.fork (.fork (.fork (leaf 113813212455051) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (leaf 121509793849541))) (.fork (.fork (leaf 121509793849485) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 131406606491851) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 132506252353737)) (.fork (leaf 64327135158341) (.fork (leaf 64327672045637) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 65426781003799) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 136904298930377) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 142662397308512430458568856) (leaf 142662397276985583665217688)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 1794139) (leaf 67626206978075))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911)))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144474900589715786290544798)) (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758))) (.fork (.fork (leaf 123710025212121) (leaf 123710025179297)) (.fork (leaf 123709890961569) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)) (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205487591464) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (leaf 147498100627510491568734376))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 68726792429613) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)))) (.fork (.fork (leaf 110016824881924623630434348) (leaf 1957999)) (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 140203907735783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 140203907735759)) (.fork (leaf 140203773452495) (leaf 149311710744885116767158446))) (.fork (.fork (leaf 141303419363561) (leaf 132507192074417)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028021)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))))) (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905775325369) (leaf 136905641238745))) (.fork (.fork (leaf 136905641107641) (leaf 136904835801273)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607285) (leaf 70926889607277)))))) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 68727732084845)) (.fork (leaf 68727732019293) (leaf 68727731888189))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4243717))) (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4276487) (.fork (leaf 4309255) (leaf 4292877))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (leaf 4243741))) (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227409) (leaf 4260177)) (.fork (leaf 4292945) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))) (.fork (.fork (.fork (leaf 4325719) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4276583)) (.fork (leaf 4227433) (leaf 4276585))) (.fork (.fork (leaf 4309353) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4440541)) (.fork (leaf 4407775) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (leaf 4473319)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4407791)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 1204235) (leaf 1138707))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))) (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080799796)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (leaf 1925139))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (leaf 483363))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261241024556) (leaf 11543470124)) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))))) (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (leaf 1597547))) (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))))) (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (.fork (leaf 136353267253326) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))))) (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ff81ffc0fff238f943797db207f003f881fc91fcc0fe7038e81c780e80074103b001d840f5807ad07bf81f000fca07e6a17107fe07ff14350a1988506073301d500f4807ad676d07b283ff03ff80e7c075e07ab01ef40fccceda1fad07fe07ff03ffc8e3e50b603f801fc40fe48fe607f381c740e3c074003a081d800ec207ac07bf81f000fca0faf59f087f483ff03ffc9dc04f0a285492e880e44072303a303a380fec07da667850a687ff81d699e2d3b320ffc0fff25d1137d10ff40ece03d881f140f8c07ea03fa81f699d988572057b01f4509c6473903bc214149f624d6166c7029380a5204e603c321f859fd0503d458b816500b1c50582830262b908f08c3643ff032d9196e865c464b81934193c0c96065f019941a7e065303318337c2b145065423d0247808ca089613e52f4a00a72062d420e217e412bc1e4e08f0cc334241a114811bc24da186c8c2e46f7a1be11a9c06a8037d037fa827c30d9183e504e46e7a1ba51a9c06aa037f037dc18de18b608f098ae465b2325c0ca80cbe28160120d123c0479461b212397a5006b54316a35380dfc31be26824ffb2810a62b908f08cb6464b832580ca80cbe281604fd14f94848361cb02338123d3f7a08f08b3643ff011e808da04532619a29f810ac84bd0b6b8f3e83ff030b90be24ff803c9a233c0a1c18ae465b232dd0cb8865d464b81934193c0650064b01950197c0671067381a301a7e0663066f819d82b140cfe04ef213c109d2895e0adc0237c4f94904e4a398114c9bb411e51bde94c00df30479459b230d90bf20b5767f68f9580c5a848e437d25140847c11e50bc406414a29a499c380411e108f28498024202c789f820483423282258315c861a461b21ff8196c8cb753e533f01192e064d0417014e40b0a0586069f8194c165ebd280312210710dc886380254825780d50062d43c9a359c1b2c05f97b0318d4197d0cb6465ba4fd14f948c97032681148119c044a065f019941a7e06632619af1f424a411e1166c87fe02e08184c0c200b9e05aba373d0dd086e94375235380d5006aa06ab01b280da406e3036681b440e000d6e06fb81b24445e4f2d43f0a62b9196c8cb7432e21975192e064d064f01940192c0654065f019940d180d3f03298198c0cd00cdf034a819680cf20cfe27af027581e7c88df27b193d590a5204e60265101dd0f0c84f4029101e4d119e4f69424c0120d4f948896029cca2b823c211e5091c9341448f02c5e27153d7d186c8b1e051f9461a5651341823c211e59e944f56428c81478091ca85826830c364298214343934062d42c704d05165e8641424c016140bbb3d060ffc0a4e0273013240f0c84fd5e3e9295513ae13aa08f08cb6465ba325c0c9a0c96065f019b40ce2068c03318120d08ca0494422c022580892099f0827251cc4dfd3c749e4a867c433f2325c193c0c96032d439a8200216690a92854a429f029f80a7005392acf0cbe43302325c193c0658033e0193a12441ff81ffe04a10383039580ea80eae03ad21d780ec6076642b246a8a38f810d09da24ee6676ca15c89dfa4f00476b22bd9e2641ff89c9a85649df3471f074b22bd810ec1ce29da6471f2777908490a0c070e03d701ed9458685d18bad471f038881e900f8207ca4f6ea2bd80ba209cf6e410fff03ec01ce80eb40f4f03dcc1f483ff01d200ed00f6707c783fd984252e8a9d9884342768939450e7c075e07ab01ef6109417500e86076307af01f0a0fa41ff89d90876325d107f683ff11c7c9d6a84a10383039580ea80eae03af01d991dacce5202b20ac386b3a4cf90c418186514af1aea0ffc4ba226fa21fe80e44072303a303a381d9c07b103d901f140f8c07ea07eb01fd49ca44cf7059b21ff8561c4cf9273633a6109c404e503bc214149ca734ba0ffc4e7403e8b12489b180778430b218650a08050203c9a3cf90b3488df0467815d008e8c48f065b232dd0cb8865d464b81934193c0650064b032f80ca606840345019e419ae117245b3109a66a042cd90a8a4e544296014142c5ac5e043550d5e83ff139550a5805050282014082c5a877843c9a3cf90d5404e5035481b680ffc4e59030b33630665e1f460ffc06111fed0e3303e8c2cd90c3291b3185f05f19c3707fe272581d180ecc07b103e2c21282b2138949c624e34271e139049c7c8506073301e92109422dc1cce0e6e84252b0e1acece39829881cd80f47084a8e3e4551271703a580f6d084a0e060e1f0389c212839501d541d5f084a31062b7a0b16a1aa80d5206da1fab817a9139ef1528e3e04a10383039580ea80eae076b2ac38310646d2485907fe07ff11c7c9c0c84a10383039580ea80eae03b021d991dac856415870d67431062b7a0b16b1ae90d540a572c0d0ffe26fa337e1974407f007f301c740e3c074003a081d840f5807ad07bfcde483ff01fe80f8a07f59bdf07fe07ff11c7c1feecba20fe907fe07ff137880fe4871d038f01d000e82076103d601eb40f8007e567c30b3643ff12e880e44072303a303a381d9c07b103d901f180fd44d9766e53374909cb373e166c87fe26e581de1173c0b5766782b0e82bc27d383ff1363899e007fe267c8ac382c5a86aa26d081de10a0a4d2e430c2293809cc0786457301669166c87fe05aba581416cc0c0e079f21f852cf686e346a701be8392885f903c9a1438119e18ae6247832dd0b48864d04af93c983ff013949b348504028101e4d665e3cfa0c308b3643ff4d3183ff01f457da44492267c8ac380ef084e526c64d8b8296014ba6b0cfb5459b536249aa818620ffc0504028101e4d1e7c88cf02cd23ff811be05740473b123c196c8cb7432e21975192e064d064f01940192c0cbe067701a181a2c0653034201a280cf20cd7153e8169112ee060304c7a27dd0b6a0a36051b816342b8c1ff89a5c07784272934e80fa2bed2057b133e4561c0619430c217c4166c85740c57232d9196e865c432ea325c0c9a0c9e032803258197c068c032981a100d140679066b82d5d0b3487fe05b3030380b48aa7d1e7d473903ff01f8586320b3643ff133e4561c061845aba303871983cfa0ffc4cf6224901f4599ee2b0e267c818650c3087e16688058b52cf686aa0371a1af40d840ae606a701be8166c8c3645aba2d980c0a0b7e0316a13315dbe062e986d0b36461b224fc445e86b546b7a35380d5806c0037e815d899f8062d431702c3c16ae8b6605bf0133197eb2eba186c863d031e135b86f7a90c837cc1ffa67841ff80ae40af603e8a138c99dec3190fc30401459b230d90ffc07e166269316499048b66264f018b50df48df646fba1bf51a9c06a8035501ab00d8006d2036b01b700dc60de706f781b441b7c06ec035481ba41ade4cbe061722ddc16fc0c0e176f83cf9082c99db5722b2ad00b280b1e03c32f4a10a4005160a610bf7665921650163c3d28428a014c10a40897f255b2bb7c0ab4427e08f287fe08478123909304ca54279025980a608786428f12ad024d63cfa166c84cc44cf225bc0b7a140e4417144a82c7017880c0a135b424c028fc28a686414a30035380e00870143690379c1bde06a80355014c1185c8d4f037401bb417ee84f20835a25bc281c882e28650401459b230d916ae8dcf437421ba51bac8d4e035401aa80d5806c003690379c1bde0dbe06fb8355c0c5a858e09a0a1260147e05306632030b90c782e450a0fb3748200a1ff817ee84f2028981331133c8786421681059105c9f16166c8c36449f888bd0b2a4ba946b7a4d040d5806fd0316a17885abc2cd9186c8625031702c3c9868893f1117a1654975286b54a6184d041a9c0b5746bb837bc16cc05bd05bb813315dbe0c2e65fa817e44b753022617411e1196c9278464b8114daac42cd9985690f90d810401423ca2cd916ae8dcf437421ba51bac8d4e035401aa80d5806b806bb81b480dac06dc037181bf80da20d6e06ab82cbd39340c6f458f014c10bf2048e42902b918253684164227025fa5a9418690ffc0b6625ecb2f7c97ea04cc44b7825fc1e7c99db446f81468196c8c970677034fc13ee86020c49059a43ff03ff81ffe096603c9a233c315c8cb6465ba325c0c9a068c033b01a100d1405a465d3a14e017de0a1e05870ad78360235380d4c06b503680375e5e7c1ff80f0ccbc046a701a980d6a06d006eb92f3c956862ba0d8286c24a3421aa00d540b1e035c81b741bfc36a7436981b940ab41c9a17bd053082cd21ff80dc60b2f458b92eb912fe0f3e4cedb123c0a342f00465ba1691089405390467012c0c46c35dc0d8006fe25a921455dbdc24fc0b2a4d6e0ffc04a904b301e4d17de6c2e1ffe4a2742620273c9738856431ff047947ff91c7c96184b8d25c0a11040918048d0381838bd0e400721072712c80394411e51ffe471f045b82458122e0702073b21d100e8a074a25900e9787ff91c7c96ea4b62438901cd80f4a07ba47bf01f0c0f924b201f2d0b36461b23ffc8e3e05a902ea02ebc18ae062c071f81d0c0f8407d943fcafb7593f4050502e88138d5ce430d98e3e4b186599a14181ccc075603da01ed4189e0f6e42828174459c60f4e65a821cf976f825b826641ea90bc005e9437821bc50de48d4e035401aa80d4c0dcf06eb81bd00d8406f9255b018650c308f2f42fe0676d11be0cb6464b8146819ce0cee027d26e7c274430d98e3e4b2b431501ff50a0a05d124cd95eea59392c950e54073e89870705071b44c3a38f92c7d1d7e0764076ba17452e651c7c963485d10810a3f7d5875130d2be113821ffe07d607d701f601f6c0fb7071701ce81d6c0f4f03d401ee4c45c3ffc8e3e0572254f81f581f5c07d803ec83ed81f6e0e2e071781ce81cec0eb607a781ea00f7207ba03ee214140ba218db6579a1392578c3ffc95920eff43eaa40400bd48b36437821bc50de48de646a701aa00d540d56035a81b100da006de06e78375c0d600d8f036101b502fd804d005aba178066e6af72255b011e5115e04d8426d2259c875a089f49c2a12100b1c14821ffe07d5480802cd91ffe05ea437821bc91a9c06aa06e78375c0d840b5745b3017809568126b03cd2303812fe41ae0b348cb6465ba1971192e064d064f032580ca80cbe03460194c0cb44a5c02d2211650a70045302290f5707a429f2a08f28c36638f92a3d0b060584038e03afc1efc07e903f7012281fbe85d103ef2bd3d0e7c11e58e3e4a86424601c800e420e4e039422bd9c3bc2cd9186cc71f2535216a0175e05d802d281fe57dba850502e882bd80de086f14379235380d5006aa06d781b781b5c06dd03610b8c86b0e8594055b07e0823ca30d98e3e4a4b4285028580eac07a503da812241edc850502e88b7250e7c10010802844a0b2b2102512de042566e9040042cd2f1a00b48853802a4229f80812844a04673d21a38f92909116e070203a201d281d2e85d1057b2d59a51f21ca80e6c074889c74a3a438281c480e4b071a8e3e4a2a251a03e580ffa0ed7837f0b36461b214140ba20af61b9022f7817be1b1b185d095e0839076403e183fba10a43ffc8e6e4a114271013940e580eee03bc83bbc0eea072d03bd03b990e9a0e0f03b883b7c0e100770076f015908eb1090a186c8fff238f927c10ba80c570316038fc0e42074303a283d780f840fef03eca1fe51dde856424fda15c815ec27d30fa149f80fc1052e0849a22fa163857a97dba85c102e8027380fa0c9c90f0b0401459b23ffc8e3e49c4420a81298129e0705070701ca81cae075503ab03abc1d6c8ebf03b201da40ed40ed743a6a1590938e359d24ea057c491143a7a0b8205d003aca1d718e3e49cc4297015e2118508b484660e9e42bc09f4a4a6415c815ec27d30eb30b36461b23ffc8e3e499645eb02f7817be062a062b01c941c9c074803a503d9c1f1e0fee07dba1ff50ef4856424d5a15c815ec27d30fa7499c42e801f4d9346852c1117a30bd2bcc1ad60fc6c23d0617a14100a040795599787a0830b237bd1a9c06b51117908f43f1c3ffc93120fae03ec03ed81c5c0e2f039d03d3c0f5007b903dd0640c77351c7c0ac8478624bba22dc0e060e66039b01cf81d2cab0e1ace8620c56f4162d43550581914ae71028e3e496d429881c440e260e6e03d201f040f94c86b1eed471f24b183bb81dec872d070781dc41dbe070824358ee7a38f925180f6c0fdf072783e580e500e9707b701fe00ff82b0e1ace925290b82104603ea215e08e3e27d224a601e21139d178611dec7e711dd0b3645abb1d110bc0179a90dc493a438901c501cde07a507bf01f0c0f7085d0132fafb5135a4100108f0859a43ff11c7c923284410221811100e040e1e071b038f80e481548438aad6740cb0865a42e8057c4192e0c9e0384a19c40d180cd6034985b39700c05c845b3812e84dfc16690c3487fe07ff03ffc8e3e48ff42ea81758175c0622039001d101ebe07e802ce02cf81f3eb59d02e8057c40f08b95642e421a4965041a4e08f28c36644aa14180a140a16050b81cd00f680486062783d390ba005742466923850a080502087d83c591e5e95f1046781df1916088ef4255025dc0cba98c1098d0401459b22d5d1b9e8d4e06b3035dc0d9406d903780379c1bde15f1030ca2fdd912e8a77054f220f8083c279e16cc059a6458062b9196c8cb7432e219755f808c970326832780ca0096f064b032f80d180653034201a280cf20cd702d22a99c54fa0f2f460701861847c13f60b348504028103c591e5e88cf2247823bd0b488cb6465ba19710cba8bef064b81934193c0650064b032f80ca606840345019e419aea9f608d204b513cf4892438e121a83ef521d091128749039ca17404d6889ce072f215d1e68c15d0910885d00c41a1c5958742cd98e3e26b44297014a414ae162b243b0ac382c5a86aa037c818612db42d5e0e4c3cd12bf70e1f073381e996b3a2b1042e8472282a2921880af1213e8e4c8479459b230d90b0605840245113815ac41b8e08820702070f01c481c6c0e3e0392055216b3a2b0e032c2196931060c97064f057c40d180cd617fb0709a424214181c3e0e6703d183d580f5d1ee6907c872003a203d7c0f8607e81ace8ac38310647228d0b0401423cb1e58904c84100209012300e4c07196414a620d1b9e86e946a701aa80dc60df723e0214b871c485e171d32ac842948f50cafdd1e959042874903da01f223dcc11e5186cc7e34285014300e6807a523fc89f4811de88ee640991f9c2bcf20420b8818f858d43d698200b1f9c0ef895f1437821bc51a9c06a803530363c09b484d8422401134095204164264210940cd28cd6464b832786e84f5720b82188346e7a35381b1c27d20477a23b98fce077c44e701361095204c84334a325c192c0cbe854b32d257fe019a52f030a960802847963da91ee508c00461040f11ef10b820b970c41a373d0dd086e946a701aa00d5406e306bf01b341bee47c04527814b0098427d2027e023bd11dc8731425c011b008dc098f4b3ebd5c861b216650b308b0f21212ac844e70f50c72f4d674561c188323912ac88200a2cd9186c8535029b029b81cde421f613d814b8445ec1d706b7a424d0d5805e17ca307aa07bb81f888f3e9883439e2b0e956422738166c873c03c02ac383d422ffc1c25b00b823ca2cd9186c858302c201c701efc048a227021b8d1a9c06b1036f0373c16aead910fbd471f02b911de51c6c073e07ab01ef40fd007ed07efa1dd515ec27d30f9d4774445b81c0c1ccc073689c7476f439001d101ebe07c38429471f23b2a11041c3e0713039301ca10e108af613e98716a38f91d6d0a62071203d181f201f2c8771457b09f4c3dc51d5c0e5a0edf22fd0ee7a38f91d390e040e67073701d241d2e8af613e98739a3a62387a0e351d048e9245fa8e8d471f07b722bd87a751d0d15ec471f0fc9471f239c07d4a39fa141a309d1cf50f4916da8e7607e24fa745fa43da09f497a4c2bd83e643ffc8e3e0afe038d038dc0e7a0e7e075f03d5c0f7c0fce07e781fb00fac8fde42b211bfc561c359d0c4189ad10a5c0a570bd8962d830d21ff81ffc0fff030511be115fc0623038d038dc0e7a0e7e03ae83af81eae07bc03df01f951f9c0fcf03f521fb00facc2120325015908e0084e204e781dd10af2e6aa8dfcc5fa0fbb2b0e15881154c0f9a87744272c2208200216690ffc0ffe07ff91a9d094204a20251812900e0807060394839580ea60754075701d690ebc076043b101d8c0ecc8ecf03b4019280ac846a815870d6748d9284342369090b12042104603a6221dc3ac414b8139e162d43a621aa810ee06a9036d0fd5c3ac51ad82be2074e427191ae9139e074c4263219a519ac8c97064f019c48d588b8f2d5922a802f4a65f842903ade0b82102103a621394098c8669464b819c48d5842d51d6f09ce1c9da114c0a38137a8bf43ade0b34861a43ff03ff81ffe467c42d0817500baa05d605d7018881c7c072003a101d100ec80f5f03e181fa00fea8fee03f821f618424064a02b20138c84282b0e1ace91a041f7eb5e40bcd22a802f4a65f842903efe0b821021082303bb9846261920b34861a43ff03ff81ffe463542d182f5817ae05ec02f7018800e480726074781d240ed207b403e401fb41fde07fa47f323ed98424064a02b20138c8cb489cf04e701de51e1c85797c19465142b9062b90cbc8652069f018310a4405238c79040055870ac404d68c55303e9217040ef2857a0306a34dd0d3c8d3e464b819400ca40c96066b8197828b2c250099105721484ae8f13cee05c103ca2140170d411e10c3487fe07ff03ffc8ba4850605070283c0a12070e070f81cc81cce075503d101e8c1e9e8f5603d623d780f628f67047b011f40c3a0c3e0325015908bb045f90271918484d68c5fa0f5309cf04e703b791dee96c9464f019c019cc0696034c04111089446021969219a5192f178e0ffc0fff02e181718177c0bb604df2131426ac15c9f66417048bb845f55f6607a995870d6748aa60ede427291785139c0ef759692e5090cd28c9e064b819c019cc0696082221128200c84b9735d1008166d0401445781101081421fe0ae42b0e082302bbc3d3410d08baa41e64587087603d321749161c10010b3487fe07ff03ffc8a9a85310299014cc0a680711038981cd41cdc0eaf03d201ee50f7a0f7f43e101f151f1e04030202816780c94056422da215c87d983dda561c359d22a89154c0ee084e522c7a15e8171e0548433e219f50cfc8cfe467faf515192e064d064f019400ca40cbe0338834fc0cd0065a033c819740d3c066c0ab7823bd28b284c8460f2eb7809da12ca1ede90461588257c40a5c0a4e02948295c0efa962d4b5621aa8193c06a906bf8365c0d9c06da032e0343c0d3a3f5762ac815e411de88ee42310235808028478430d249ac08da291b43cc2119413fe90064241a17f0192e06614b1a21948089006a20ab7818310be20be604f721891107c1bef7cdb0401459b210b40984841645bf95ef84e7840852e6421d808740f6f624907708200211e10ffc0ffe07ff91371116e045c022e811780e06072a073301cd80e74873e03a021d0c0e8c87480325015908a3ec5331e28a21da276415c878a2887604e7811d50e708cb6432f21748192e06520aa88404047a28cee0346034fc1a7c05010ab7c4e9a27da13948a10451a57ac451795870d6748a06073845c7811d90b348cb6432ea19793bc48c970328019480d180d3f066b834fa25a415c8561c359d228182bbc39c441182be2072e4473a32d931588c97034615af83962273c11ce8cb6432f2325c0ca40cee0346034fc1a7c156f2275a15c80af444920e7144e7428081cc182430ea289c8073842e92cdf8ac6c2439f660e778241a114c49b411e5186c858202c18b2e82bc81ff81ffc0fff2253211040e040705070f01c481c5c8e36038ea38fc0e4487252109019280ac844b2038ab13041c1e89cf20e30ac38204290b20b3484e505c7855210cb0865a5bdf2325c193c068c069f833580d3a156f2135898fa2578383d0ba512ba09caea9e139e10100aa888f450a060501070b2940838641ff81ffc0fff214511078892e07f103f923f9c0e3c074103b081eb40fcc357b1f5f07fe224a219283f0c1ff889081f867da42b0e2175c2ef834621a391a3e8c97064f01948196c06600328823b9890423be1ffe447e0fab0400423c211b008dcf5620ac818d1461b2170488e48629223a01de909ca0b8f585b42b121a887d3a21021310139e446b439081d148668b86a884485452214111910e20073421b82f4892e6311810e280e6f87a1444d4271862b9196c8cb7432e21979192e064d064f0194819ce068c069f819d81a7c156f221985ab0e3dc1005885484130271862b9196c8cb7432e21979192e064d064f0194819ce068c069f819d81a7c156f22198397d2d580e5e4af8a144c12ccc51e0b34a50202fb0233c09d2060c44efa2ffc16bc16925c34c3b66bef0479461b216080b06071c073fb61283d501f7956443b9d856056be0802847943ff03ff81ffe43ff4208810480918048d0717a1c790e4207234727012208632064a220381c2109ca359445c7c37184e78944c880285c102e90d83438b430d94cd094560ffc0ffe07ff90fdc87f2854587c10fff21d70f97823ca1ff81ffc431921efa2458122e074143a283a390e94064a21f201ce56c1a85c105c78ab21139e1cb60a8a07fe07ff03ffc09c70e920ffc0ffe21e2a1e941efc07c043e201f190f92064a21e5b0f4853aa1dc6139e05d217172140c0a02078c5281079983dc30f19139e36dc1b0726b48ae0b60d83ff03ff887608756075f81d850eca0ece43b501928876289cf21d9217485c5c8503028081d414a041d4a6dd81d6653aa1d368640c394875342b16c1b0401459b2259c32102d5e09c70e9a0c1c85fe848d07fe1dbd42b38c57232d90cb88c97064f03258197c065a034102af808b488b642002cdec23c4100185b811e208f28c36432510dcd0b04058302c201fa40fdc048a21bd2138c870407825e3801dd5139e05d286eb2d6548232373d1a9c06dc037181559152e2cba0f9cb60d42e08570d139e2f0c429620aba1aca1ed61b650a70ad7c140c0a020f1652810f2f82cd262b953aa0cb6432f2d5811dbe8c97032901704139e0ce70677034f85e90850302808a53d864a3cbe186cc33a431490cfc869e84e503bd30d010a8a05d28679434042a28b0b50ba4077a613c8100152ee08ee4477b093111bc0c970204a20bcb1a4d8343e9c1704867685450271ac2da15887d3a18aafb31859843231717263450b34a9d50c5723bbd196c865e428181404192e065214a7a1e7919ce0cee069f02ffc0b6d01320b8242b442e92c4783ff03ff80fe207f247f381eb40fccd5ee0ffc0ffe055f815803f9430d90ffc42d3217a2297885fa864a03230323c0c5a8df7435501ba485c487fe02e09096885fcc2eb03bc262b97aae8bff3bc507fe85d907fe07ff01fc96aac85e418f9a1704644842681f3d07fe07ff10ad5561c42d685d542a14355035b9217d09983e8cfbc459b41ff86ad642e55117b0b8c6b741ff82c5a86aa216f81f457ae10b620ffc42a114ea877882250225808128451090707fe213407d194eab5ed859b255742f441ff81ffc07f643f8a1928858e3edd42710273c139c0eef5e380785823ca1bc11bccc2bc46a703558163c06b5037301239445e572a0de08de646a7035580d6a06e6111785989abd87f29b0687d083e8b0a792b1a868c43472347d192e0c9e0329032d80cc006510477a23b9080084784232823396bfc1aa40db4116e7fb507fe1b0687d1823c21ff81ffc0fff034621a39192e0c9e032c032d80d000660055f01169116c88ef44772247d94ac1ff81ffc0fff021a107d00fe207f247f381c780e82076103d681f000fcc35571f5f06dc4ab7359b82cd232590c9c8651464b832780ca40669069b81a841a3e098f4ab781839183c8b6e153385a4a12d0cf540800bd4c1eab9093111dc88ef464b811b411bc067c069b8f59c204c32590c9c8651464b832780ca40d3703508347c2adf06fa11dc88ef421401068204c23b911de846d046f3d5c845b2cde422d430790c1c8bff6ecd0aef51674226135a2ac3831063bda3f3e37be08f28def437ca35380d5406b50372816610b328b1e2bbd09ce199b422e84e739579c6821785c7e485202f4436391b1e8d4e035401ad40df406e42031072d03bd01dc41dbe070803ba35ed8577b9aa861b259ed0dc686e446a701aa00dbc06fa036e9075c429042520ae43ecc1f7f07fe07ff810d083e885d4039001d100ec80f5f03e181fa00fea8fee03ec219280ac83c4b421d03bb9139e05d20aa88404045501c4051e8a15c815ec05030280bc27821d106f0837a41e2087e1078c340841e55e2a3079d0c9441d420e2c1e683ff128684e7c1e487ff97cf82b224af843b071582e08f1510ffc128647ff819280b9a05d120ec21590be7c86d20eb42c3c2ab507503409074e10ec1f4283a288760e2d0fff0be7a8a70166c8b57487e10714561c8572043b01c560e24fb3038c421d87a74100110ec07d203e6903a83ea4fb303f24fb38307421d839cc11e50ffc0fff02a28fb48801a8572057b106a1122c09170381039d90e8a0e8e43a5092750c9440f104e7a4af820021ff81ffe417103eb01f640fb48fb607db838b81c5e0eb603dd03b990fb8864a20788273c10de04350204a8e04192c864c43272327d0ca2b59043c6a325c0c9a0c9e0328019480a060d37067781a840ce80d1f0ab7813a08242079a60bd05544aa542cd90d4c8d5746a701ab00d800dd60267225fc5abd02a90c9440f1207aa273c82ca4162438901e941efc07c403e4a4af823ca1230091afd9a08008b36461b3045c81ce8b5605eb02f7817be05f0039281fb00ffa886f021a8fe600812a381064b219310c9c8c9f4328ad6410f2a8c970326832780ca00652065b034dc19de06a1033a0347c2ade04e8209081e8135440401608da1b010d828d4e035401b301b2c412744bf01059096804f4427b2149408c404fe446b047584ff213f511ac0525023aa118827ac16690c0208df149b027d90b6c1692099c954a04b7903d83d041001166c85a9071f83f3c1fde3edd43fca1bc10de4886f021a835380d54040951c081a980d840c9643262327d0f248c970326819400a060d370677819d0099c954a04b781e790c0301320ef40eef03b881c22073c10010b8205d203ba01de41c1e0ef64437810d46b20102681c00775076f8383c495e84e204e73e4b84e79036d0e0a0756075fa4af823ca2cd9186cc0bf2057a2bf81c6c07ed0487031381fbea381078fa140c4156852a179782d5d5b3e8dcf4375237591a9c0d56035601b000d920d5768fb0479461b21428142c0a17070f03d5c0f68048602448313c1edca381078b2140c5e8eb67e2aa2101011e8a140c0a02f082080087fe03fd03fd80e440723076701ec80f8c07ea07eb01fd80ef08ff74437810d408128c96432621939193e86515ac82325c0c9a0c9e0328019480b820662033c034dc0d4606660677819800d420674068f855bc8046407711c081e4d0a064070449f816542986134409a0c026823c218690ffc04e2027301e1978faf8d280c4859a459b21a990d528d5746a701aa80d5806d20371835b81bee0dd68081059a43ff1012d1b9e86e946a701aa80d8006d20371835b81bee107e601f025bc0b488bff0306217d80f26954a079f2237ca5bc1669166cc026436021b091a9c06aa035a81be80da606e5201f0e12c2d2411e50b34861a461b21ff80be8293642d608e000c0205fe03c9a3cf90c48862e0316a28f80a60850d028a018d1091c8585058f8b2f82cd22cd90ffd004e0b348b36461b21ff80a5a0a5e0647819180c5a86fa46fba35380d5406c0035481ba420fc8b5745b3025fc0b48b4a91e7d0b36461b21ff81ffe3f421ff7214b414bc064a0647819181fec0723074703b380f6407c607eb01fd80fb487784316a1be91bee8d4e035501b000db206a903748fbc4d8d42cd90ffc0fff1faa8ff641fec0723076701ec80f8c0fd603fb01f690ef0ab0e0b16a1aa80d5206da1f788fb5859b43ffc7f843fd003ec83edc0f500ee644e781748bee4fefd0e20075603d281ec00f6a0edf44e7817482ac68d4e03530373c361cfd5e0eea89cf02e920ab859b2fd987f6e87c403e482d384874ab0e20ad0479459b230d97f243f7245ab02f580e4a07ec02d3018a00ef489cf02e9055442ac68d4e035301ad47f301b1a55d186b040db4859842cca1aa80b1006d3024721278298414140a0607fd43caa17d80af28e02166c8c3642d4817641dde89cf02e90fb752aa215634378a1bc91bccace246a701aa00d540d5602940140c0d4c06bc06c781b680dcc1ab4054f21665099a8a7702aa813684b742cd97ec6ab0e0b16a295c0d5406a9036d0fd5d0e0a0b4f082b24af822081c21139efbb208028b365587058b50d5406a9036101b687eae84a605a784158a8cc2cd9208cfb5a0802847943ff03ffc08260414048b0245c0e040e76473f01d141d1c874903a501cb5139e05d20aa8a46f823ca1ff81ffe0a5f0296014b87e648916048b81c081cec8745074721d280e5a85d2495f0b3643ff03ffc7e3e0fae03ec81f691f6e0e2f075b01ea00f740ee64bf6261f41adc916c4355091d0c8741ff87e2c87a507bf01f100f8c87c903b8a174921d41ff87e043f11039103f59f7e411e57e1a84410246beec823ca30d97e08858202c183afc0eea8b2e42e92ba39f7821c15f7441ff80e20075603d923b7d0ba4b38e166c87fe1f7803fd80e460ece03fb01de1445eab0e15d522e7c5abcfbb07dd0874d42e915578390839380e1085d24885222f435aa35b91a9c06aa037801ba47dba3eda43bd217495d542cd9186c8baf0bd11046455107fe0324819287fbc6db85abc17385abc1b690a5c58ba0ffc0fff02b2815883ed416696f96408a0800859a5e2fa13880a5c0a4e02948273c139c3e0342a282bd87d6e84a2025181c100e52075303ae81d3178a0ef22080084785f55a102008b8045d047f023fc0e840e8f03962f1457ac4100108f0859a430d230d90ffc0ffe07ff8f9410a640533029a01c440f4407bc03e083e38080604050f6e81df50f9496ac464f019700d0a0d0f0477223bd11ac046d023101194200c8483464b832fd0cc286580340058d10c9a0652055f011201a2e06a2022d211407cda062442c6818b817cc056e42b4217f00b0a3d2c0316a17840b1cf48208f2863802ff015b9162e3e561f2e82cbd0dc686e446a701aa00d7406b9049f024bc247411e5186c8b0f02c4018b5091c94771bed0c3646b7a54450d580b0f037e862d9f162bd685eb222c3021d0100108f0861a43ba01de40ed88ef64437810d408128c96432621939192e064d064f019880cf00666033001a8478fa156f0292214700a3a048343122225808ca058609293e2403ba01de41dbc0eee070783bd949aad7ba08f0b9aa1f0ca12001c7c07240727a79490b8604ba1ab5098f9f08a1eb81ecc07b654bb823bd744c88ce747f3e081f0603c380f10a977315d059a5e68a1674167ef6fa0b34861a42ea81758175ce9260b34861a5e2a0f7d90b4205a202ea81758175c06210311038f80e84e9260800859a5ef62128809460704039481d4c0eba3bc80e990478430d2f725141c0a0f028481c380e6407a207b3018741dbc87a6477ba9f4811dcbdd84c7c2586912ac7d6a0800b9425969232780cd28670067301a58192e1044464b0112808128452021404de82cd218697b5c85a3061f81c901d1e059d059f81de51e1c98ae4200232d9196e865c464b81934193c0c96065f019c41a5c0cdf034a819680cf2e76a080084785ed2a102008b8072c439c21cb93d4223be08f0bd93438d01ef011ee047e03ba21e050f9aa7d20477223bd11bc08ce0fad0401931f0167d2d9d3d801eba217840bc00b36461b22d5d1b9e86e946a701aa80dac06dc0371837dc0c5a8b0f1c84b587823489ee8200220381c1e87154384a55210cb0865a464b832780d180cd65fed3d36077f21db10efa9f4e2b1a868c43472325c193c0cb60330023b96ac623be08008478441b0118c0a90848342b6819850c1c86520351156f8200211e1192c0cbe194b040982cd232d90cbc98c9464b819480c88068c069f834f86f96169217fe18ae432f263250ca40644069f060e833e2b8e467f4100108f0affc0f50823b911de846d046f0d58c090698f8023185e0d9694f32879a207725e972d835315c958d4ac80cb6877b2f47cc5741be97a508d4e035c092f823ca1be90dfa8d4e035601b8c1ade725a0960107279a42cbe08f0859a430d230d9196c8cb7432e21975192e064d064f01940192c0654065f019940d180d3f03298198c0cd00cdf034a8196819fc158a1e3e8f3b04f948483429c8112808c60494420e216140b0c095e0258018910eda85a4431c02d9878d085c11c7e818b50bf205e6570e8c6f820022cd90c3488af024c0114c08da0459449b21128162e058c0204a4d0424d413470312210943106062e022a855010abc8b574847a16f831021b8e0ffc0ffe07ff862b9196c865c4f50b2828200216690c348ffe0299014cc0a68059e02d001dc11edebc7445c78f2a1197c8cbf464b81934196c0683034481a641a1c0d17069b023b92fb019db02368f2a5186e058d0302056e82fc3c6f823c2f291193c065c3c69047843ff03ffc0cc80cce0338019e40d2c06a11e3e8f22c090688960232823bd09288cb742c301934176c0684034d026bd15ac84aa0bf1061a42298147008da05244477224d9196e858c0326818910d080c5e03180568823c218690a42051002888120d0c4884530236bc69823c215210cf89e3819fd2d7d2d67047847ff03ffc15ac856842480b0e82c60936820021669166e053e02a4214e4081284b1025f16659ca48f015789e2f5a17ac88b0c78a03c531ddf0e4500ee8ecc210ec87a278a239a749a1043a0e59043a0e993c4a1e258ef1910ec1d6210ec3e7e0800847842a282bd80ba405e94aa8840400de08d4e06e78efa10a0605011e098f09d0810045c022e822f811fc08ff03a103a3c08080e9643982180408ea8cb65ab02325c19ee06861da68570820021669784085a1071f01e4546ba1e7608f0a4d04240012040e480e4f4386238590c0208df02fb0233c49fc11d60800859a42510128c094a0ed6474fa1d450bec08cf03008237c13be958f13ed040042cd2ef1d094404a3025281c100e52075303ae8ef2d21e03be7457b017481dac85e94aa8840400de08d4e06e78efa10a060501074fa1d453cee852152bb2285166d110f02f4a8aa0202006f04378a1bc91bcc8d4e035401aa81aac06b503680373c1bae06fa035c81b741bfc06e0036a015f50a0a3b851b750bd510a1a8ae608f0874c42729e3b8f1d84788271bbb88200211e1777c3b0e44070120009020724754b0400423c2102011fc08ff0747ba9b8200210050b34861a5d868eda10b4205d605d7018840c440e3e03a103bb921e43b7a0887817a545501551080801bc10de28de646a701aa01aac06b503680373c1bae06fa035c81b741bfc06d41417a1414315c8cb6464b832580ce23b85172281059105c2edf4204a25bc08a426fe08f28b36461b22c780b1c048e4316a28bc0a60af7a16af05f918df0400423c21ff81ffc0fff02a2862b9196c865c464b83278192c0cbe032d01a08157c08b659bd845a8200211e176963b3542040117008ba08be047f023fc1d1e0404023e0ea6d15ec0e96430d23ff80a8a08ef465b2d581192e0cf7034303458205a859a42da85408200211e1101c0480024081c901c1ebaa542e90404022dc15510aa421969193c065c0935823bd0e1888cf02808552870b4e8dc76620774076f3b2c9d8fbb0e9b902ec3870948770764f3b181d928dc81761c384a43bc8df643b941514763e0779077b2ead849c01db2166c85d202f4a8aa02aa206f055bc90f98200216690a64053403b821f29761c85d2166fa140d43ac443db90410010b3484c41d58a14c80a660711039a81e880f7807c107c70100c080a059e1d1b81f2975b6372047b7a17040a90867c433ea19f919fc8cff464b81934193c06500329032f80ce20d3f0334019680cf2069e0336055bc28b284c843072307975bc05f60965157a428e013749fc415145236bab603bea11e10ffc0ffe07ff85ab149b20c9e03cc2197019ac05000477223bd5c5c846d0232817040906900642642263d0cc28c970329019600cf006800b1a21a88157c04d30ab78e4f022d4e871161e059402cb0e695b36c11e175483a9a4240012041c7c07241d52a2bd81c9e9e5242e1b7c09c7107158200211e108b8045d047f023fc0e840e8f17ac0e38839c416690c34ba3e42e0817a5455006f04378a37991a9c06a806ab01a980d6a06ba036201b781b9e06fa035c81af01b1e0dfe03730e981746e85d502eb02eb80c4206220c57232d90cba8c970328019c419ae04d01d3701e1172a48453028e04e0823ca30d972c6b9254587816200952062d424721319147e04b813fe218183cec2cd909a03a555d292e58d0b280b5742a08bdc8156c855409b5372043fc22e3c7cfc16690c3485451cd50e9050baa05d605d701888315c87845ca9232d908a6051c064b819c427042cd95c382d5e3eb456be73023a37746b059a430d22f5c0bd8062074570af61c23b7209cec8e6a80b34861a5d07ae870744c3a2845eb817b00ff8860d486c98ae9c58863443c4411e11ecc08f6023e83bdd315832d24477223bd507219a60bd0b224037821bc56ce68d4e0354016540d6a06b9035e0363c1bfce58e741ab8ca6ceb0400423c216690c3487fe1cf8a2838141e050907b3011f4187c0ef759692e72572848669459b8255c193c0c97033801a60192c04d445df011283bf6cdca0800859a430d2e6b517ae05ec02ce82cfc0ff88f0e4306ae5091a6e8c9e064b819680cc006700673019e40d2c0698064b0cb7d83942cd9186c8b0f02ca016586cdab9aa1cd60dc8121228d4e037d018b5147e145342dd1805823c218690ffc0fff1cd6a2838141e0509047b018741deeb9425969232780cd28670067301a58192e0bb6064b01a30135c84d542250639c200c845209bd38e2721105451cd3b9a8830d2188dc934e69970dc44388234173170e41005166c8c364457817a10de086f14379237991a9c06a80355035580d4c06b5035d01b100dbc0dcf037d0363c1abc06da0373013400c5ab925451f8514d73042d5945abaa45d107c1171087d11b3166d059a430d217540bac0bae03108188872ae85e8437821bc51bcc8d4e0354035580d4c06b5035d01b100dbc0d8f0373088bc09a0392542548132119ae8650032e98ae823ca30d96ce68b1e02c7012390c5ab190428b0113818de917a5c9507845ca60e54d193ce50a728811e208f08cb6432e2325c193c0cbe72873942428e0114ce33c17840bc00b36461b2e458aae419803208e4fe0800864e066b28af823c219800ce0599e09ba14920800847842cd21288094604a4038201ca40ea6075d03a7226390cd2866a464b81934197c0cdf0241a22580a201352567a3f7a0802847958c80136509b0844d024721494082c8b1e022a02cbd127c855402188ab785878e44d0e7c21dd0f44e418445e3904482322a5c1b9e8d4e036e01b8c0aac855a165f0efe4b5987d4859b2643c6b742cd9445e39000bd08b2f859b215686c2c2d5e2ab62cda6e4085d11c7c0a038c41c30d91b9e86e95587235380d540613037181bf81adc0df71117818b5161e1c9a18df0401461b21044088207031b902d87cc41c100508f2b7d91c1e8e1e509ca08771c682104408820446044781c0c0e50b7204c41a1ba10d50dcaa7160b8c91c658d6742f44ccb8cedc55802f442c79bd341005166c910e0c41a2538095007050395017a10de086f15acea35380d500610030a8e2c40d980d8f1ad1262b90a4a332e027e87528c5618ae82cd217a50de08d4e06e78375c70a0b8921b9021c142a908658432d2325c193c068c032e033580cfc2f6f4935825bc0e1896ca459b214e016ae85484607014f42e04100108f0859a422e01174117c37fa465b232dd0cba8c970326819400d0c068c03420335c5edeb87c02d22a99c0a702b5a0b34853e05b705709c3b821d9c39411040e060728438421745b904e1280bd2b708437821bc50de48de65acea35380d5006aa06ab01a980d6a06c40368036dc1b9e0dd7035801ae40d780d8f06d701b741bfc0d5e036101b800df206d411178544c709c0e4f074b3720828282cd970848b6616af3846077b21d34221c620e166c85d102e683b5d90e42cd9186c8b57546ca1895c0e417040bd286f04378a1bc91bcc8d4e035401aa81aac06b503620363c1abc06c2037c81b50700615131c120dc810e588e964282821d9bfc4100108f08441022181110445e08760271b81a858789c6db75416690ffc1548432c21969192e0c9e0338819700d2617d80935838590e1884d014ce8e0180b9285b605b389bf82cd22d780b58bc2a09ca18f8443b81a31192e0658065b0dfe82a90dc820800b70a08f10400423c216690ffc045c022e822f81d2c8474465b232dd0cba8c970326819400d0c0684034a0df7d0bf805b40617217250be205ae15ad059a43ff015c12a40853e02d685c983050dc51162e0b1e02c70dc946e6c37cc42e082e3c6e10872c0707956d843b37c7830d21839183c85fe6bf137931bb92383d09ca37c01bdc0de98384c2ffc2a908658432d2325c193c0d3f034e98a88200211e10c34b7614b502dd7d0bfc0c9e0c4f019c00d4204c843122c4350a2206310221011104d7411e50bd086f04378ad6751a9c06a802ca816500d6a06b906c7836b80dba048e58c8211380a2c117a25370400423c211e508ba08be0396213946ef68bff02ff06278099084a91bbe01cb90bd086f04378a35380d5006b506c78c6402474ddd1bafc2b7d0d0c8d0e464b819341a6e06a03151376142ff3766861b2dd740c5a86fa437ea35380d580dbf0371835bc445e057d2cf7059a430d22f980be815980c4918a7108296a08c5386244b50411e50c5c0b0f02f421bc10de28de65acea35380d500d5602ca81ad40d720dae036e837f80dcc048e4e4d024785c8c0c6f42f884a6d089004e36e83065a2aa50478430d2a18809068453022ca196152428c9702ff034fc3124100508f28c36422081118111e07031b902dca90d5006dd06fb3619859b21b601b7c27df45bb055c9b8fa11040e06372042e6b6f192682ac8843b0dbb06e2e902146e7aac391a9c06dc213d05e943792557dacecdc180bd286f04379235380d5406de0370041880afad67608b8045d08ed072c0707ad599b77a15406dd436f51b7c04248186c86fa0316a2cd90ba685ba0a29a28fdb3b437790d5406f20bd1109206e78408510ecdbb208028411211b36e748312424836f41c140e54dba6161ed9d6098836dc6bdb05e843782d9cd1a9c0588023ca1ad41b5e06de0247261816f441310139e361842718db550f4a0f7e6c1f0479461b2db110b04058302c201c701cfe0ebf1b63214b041568b2f4810a6004371cb8b96c2c408608028b365b140d939094c094e04a7812a01cae075602060207c169e290342e08da95163c058e16d981d490a0236ab46a701ad008e2daaa115ed7220d9806f6030409fe86d701b75ac3c11e56cf08484049f8da29161e13a3061b236bc0dbc0dcf037d018b50bc20a3f02f42514d0de286f2485ca1aa00d54055406c7835780d8404d96ce90c3644578d9cc165e86e34372235380d5006fa03580363c1b5c06dd02f4217840c5ab336044f129b8a618d9a86cda36730bd135e26b4906f046f3235381aac06b50373365b823ca16202126123a08f28c3642f08d991161e05882b7d36611b2d022bc85041ab91abc8d4e035501ad40dca222f165f0c364296014a00a060b2f4371a1b911a9c06a8037d01bd01bfc4a466c92873409d30b8150a02b6d25206902146e7a1ba51a9c06aa06af81b580db806e306f381bf81adc0df70848a1005186c88af02f0818b5161e358742ad02cbd211e052a1117a31bd102e053c02aca227924d8c53608028479461b21044091804881481a944c20428dcf4374a35380d5406dc06fb8418dafe41ea80fbcd83e1b9e8d4e036b01b71ac3cb8150bd4852c2147290342e08100108f0b5901ab0023b911de88ce023281025085208d70241a32f950c48c970567819f02a44100508f284450447855882f906248773a273c2aa222a815642151409c617e406e7b57e84e72c8d95870d67409c635e3135a2273c0e9a05e64773a557459b41705aedc1001115e087e02bd0265d0a0605016b6b0401459b222bc6b5084a604a701030103e0b4f03a6a4159139e05d203ae2d7190a58222f435aa35380d5c06c0214104004457858b52cf686aa0372235780d8406a806c7821f80af4099742940140c0a0235a243a821d490a1c051a1a49a55bd1a7e86a1464b83278196c064e194a190b8823040840ee4857a31a3076c474f10218200a2cd9094c094f026c0e9e837828aec80fc1b710dba8d4e035401ad40dc8222f203135601ab50263d6b068c96432721945192e0c9e0329034dc0d420d1f6ab3040142ab21561084214f2080088ef44772233808501026166c8b5755bcab7887ff01fc01fcc071d03a001d800f580f7f03e001f9467c207f45aab815e409c6354642e098d18334a335d192e06500346034fc0d3cd56608f09f5a4236b296865b21979192e06520346034fc1a7c156f51670cbe090735550271b54687ff0cf651ffc05d207cf2cf55192c864e4328a325c193c0652069b81a841a3ecfa6694834fc5a930d1f010ec0ffe07cf2d4f468f6cf661ffc33d94200218691ffc04c40281814040f20879c42bc821bc086a0409464b21939192e0c9e069b81a845f04062445f3a3808200216690c3487fe07ff055b41f3c85631a7f01dd968f68503028081e410f3885790437810d408128c96432621939192e064d064f019e00d240cef0350855bc470085f505f3830580b94862442db028dc09f284ec0a4915af4ab2965187ff0d24932500ffe1a658d3cc1f3c85791a6e34a8857783ff869b80776588c0c7a569d604ba28b30ffe0334a335d192e06500346034fc0d3c156f060f218390c0023c803ce214003c8418691ffc0503028081e410f38b4a257b4a1488146e0cb6432f2325c0ca40d3f069f063d031243ff8697c8b8f0ac6a1dd90d18850302808325c0f20879c465b015e97b4c16691ffc0f9e42bc8d2a10a06050103c821e715ed28cb6432f2325c0ca4068c069f834f82ade34a902d2216d0a59c180549b43ff80eecb1181949b230852f0295da35c18695ed28cb6432e21979192e0c9e0329034fc0cf20d3e0ab78be080a488a1f0c4934860a490ffe1a35ac7cd0df48df746a701aa80de006e90c9402cd91ffcd1c20cf08679464b832780d180d3f034e830794790183a2a94275a1ffc676a68d6b4784c86b1f39a35ac7cd0df48df746a701aa80d8006e968dd0fbe4aae8bcf883f2c8912ac42cda0800847842cd23ff8687084e204e7827380eec8783421d05acd2d9296c005c78327865a4865a0338033980cf20696034c01a840cd2956f064b832580d183442459b8255c6090040942250116508a6048342880149109b813520b34861a596f81691686e84ba02908144466e485de0c4904e368490400596925b252d800669464f0325c0cb40670033c81a580d4232df064b055bc0812852442290147141943ff867dc8b6617b90cfed67f80f9e443b064a00802847947ff055440bd490100378a1bc91bcc86a80355035581b5c06dd06af01b505f00857a07df2cffd68002edf020b2bb995df2858a024a929b87ff33fd87ff0133912feb8ce0ac6caba1ffc077659faa21dc1f3c85633fc30ffe19f803e790ac6057962312f5b19f40bce859b23ff816ae8dcf46a7192a8577a3d0859b23ff80de08d4e06e782d5d16cccc3e0c9033d247ff067651ffc056302e80cf6008741dda166c89cf0282b33a8200210e410dc10261ffc336e42e082e5c0ba0188342e883e791b9e86e943bb235380d5404e50378037dc1ffc33ab44e701e0d66fe859a459b812e80800affc1969219a50cd48cd6464b81934193c0c96032a0337c0d2a065a033cb38882cd23ff867048b370c9401869186c8ffe07df212e8131e8669433523359192e064d064f032f80cda0671069f8337c0d2a065a033c817a10bba05e10316a18b80c48851d19b9226f965be267e65be04094229029fc10ac847027f10ffe07df21581957c3ff8139c078357fe32d3822981148aa6410010a92854a442781064204cbb7c20b4bdc829841001192c06710ad8040987ff0cce01f3c856319a22295c0a5005020282014140f38879043bb213940bd486f04378a1bc91a9c06a8035501b101b9e06bc06c781b68166c8ffe05aba2d986230afed42de015c80a9884d0053b812e05efc04b618588c51c3c1c3ff86678077642728ccf90ae8c4620ae8329364eb0b3644e7840402aa28a8e0a8a04e3666b0a2e09b10ffe198701dd9663233290c9421cf8bec219755ec6865002e2025dcc54c3ff814ae09ce03c1a7a845ff80fbe42b00cc6d0ae4327542e2012e865b6cb4a166cb2ec16af0ffe05b30cc41139c078357fe03ef90ac032d461910ffe0c943012823ca2cd91ffc09cf02828cbb42aa20fbe50e7abdc80bc005e9487901bc10de48de646a701aa81aac06d0037101be40da8204212c70186116fc0c0e02df013315f0a9385449b859287ff1928861b23ff81b9e86e946a701aa81bde0df7030c2186533bc062d42fc99c5823c218690ffc0fff65590669466b2325c193c0c96032a01969950ccb0065a0323544ab04c882cd219a50cd48cd6464b81934193c0c96033881a301a5c0653032d019e40b48895760a504004c7c22a3c0d18868d43472347d192e064d064f019480cb006780339034bc0ca23119116d0ae664eb10100aa89d9684ab0112808b284530241a1440135e84d445db2317c09b814920800b29b0204a29fc08a430a727f1047842250116508a608ef42318483824c8483823308ef859b23ff80a8a328a03c1a273832208b364aadb1f3825d0ca1c64fe131a0ffc0ffe07ff819a519ac8c97064f032f98554166912ac18ae465b262b14f948c9705b38114c0a385f7e1ffc31e907cf2c8c114bc09ce03c1a5acc0fe885d01934a935432d4c945097218d40200211e10ffc0ffe07ff83258197c068c0204a639c08940459445b226dc08a60abe4241a1a050a20064d066f84d482cd22cd964768c97065f019c40d1805a444ab82d5d098c8dcf466b23538193c06f0034105a390bcc8453028e01774270c1ff80cd2069202632263d12ae1722080096ce44c7a347d0972bff61ffc322703c1a2cd91ffc16b303fa219200ba064426436321d58f9a1be91bee8d4e035501bc00dd21046179f0b36487d05e88200216691ffc320242548c650640a85130dcf01e410b4884ac03462347d192e06520334819440812b1f2425c817044c7cc51c629a10460bd50b3645aba3ff81b9e86e946a701aa80de00df718f9857c50b8205d002642c3443fa4c0a461b430d91ffc3194128a057c51f7cb14742f0828b8316c3ff80a8a313d03c1a2738635031a918d52100108f0847942cd22cd9186c8ffe18da0169131f004c845aba19a50cd48cd646e7a1ba5192e064d064f035380d540c960329819681b1c0d6e0362837dc1f7c85e10316a1340145c1666026d2123908900498022ca120d08a40409429d011a020e42cd91ffc068c464b819a4099085c105c781fd10c90644221f6c65e0952c67608008cbe43302c09d192e0c9e033481a3831f014814215098f859b2c63816ae8dcf46a701bc00bd08bcf43241805861b22958191c064562d90516022709b682ee8c5fd0d18868d43472325c0c9a0c9e032c019e00ce40660033701a84133ec5ea0b348b3642d226e78629a2d5e186c8ffe03462347d192e065207df219a41a6e065102f08c59d14ac0c8e0316a1be90df88d4e06ab180c8200211e10c348ffe18a28263d09720409420c012b008b287904229813740a26048358a3817a9629a188303fa255bc0c1c85fe0292214483124373d0dd28d4e0355036380d8a601a0de0980a0de3061a461b21704098a251404df218b50a3a641a0800859a58410c488099098f8434621a350d1c8d1f464b81934193c0652032c019e00ce40d2f03300194408008478582405869081285100225286382cd219a50cd48cd6464b81934193c0c96065f305a82253072859b23ff816cc30c842e082e5c0b9805b903fa23e795afac3ee0800859a44ab825580b48868c468fa325c0ca40669033e01944131e84094215015210acc0ace56d90ffe03c1a2738186cb0e3432102958191c06450316a1be90df88d4e06ab036380d8c04d0026c212a409908cd74c4f219400d3c61020bd086f04378a35380d5006a6035a81b100dbc06fa06c78134061a204c84254813610a1a052537cd0669466ba6279192e0650032181a301a7e069e51670c3647ff0bd6c61248545185f81e0d139c2ff35fdb04004c57232d90cb8afc0464b8327809720c96065f019680d04168e4aa9840983ff03ff81ffe30a6026323359193c065a0341058d8b474235c42b410010b348cbe43302325c193c06580334833780c9c068e0264213190b4885ac025c8102508942b6d44db845987ff03e79606007835808810010b348ffe181e0c14d14bc0a5717fe0b5f40fe8b07144ab825580b48868c4346a1a391a3e8c970326832780ca40658033c019c81a5e06511824040987ff0c188099084c64b0d225bc0970050e03ce21e41181c190a42e0237bd1a9c375e0b348669433523359192e064d064f032580ce2068c06970194c0cb40679182905a497fa30128200211e1609004094225014e8083884594229811a0241c18690ffc04b90a58a11480a3804594270a137909a40bbe431c8524859b23ff80b7c301c03fa219205f228a57030c21be50d5406f20bcd0c3644e702f3d0de08d4e037d0c049191c06450c5b059a465f21981192e0c9e0334819f00d1c05a44c7c07a9426441869171e16c94c53832780d42156f0307230790bfc49e65ee4beda1ffc2ff544e701e0d3d422ffc0477a23b90800847842cd2233808ca174b0241a169131f008d704ab85e0c26445590204c32f90cc08c97064f019a40d1c18f82d9d2044461b232380c8a062d437d235380de02f3e0b348ffe02f4a1bc11a9c06a606eb815d05f9429d503fa262b9196c8cb7432e219755f808c970326832780ca0096f064b032f80d180653034201a280cf20cd702e02169154ce0c0e153e879c8200a1508082c882e0c5721001196cafc0464b83258efdc1669196c865d464b819400d180cd702d22263d16bc131a1ffc054510220be440fe88b8f17ad817a50de086f146a701aa00d6a06fa06ff8363c1f7cafa24317015e8c65411e5186c8ffe0316a18e05f28857a16d9862780f3884c84a96a12a40b20bd721ffc078342baad7d87ff0bdb81ffc05ea437921aa80df20618460701e715ec60ae624d7053042902b8d423cc190c17fc183a0a6085195dbb0ffe0254812a809b01e0e080284794247216285c8c0c6f420b2307d37a414340a50052a49a318f8131f0504028101e410f38af632fb108ef44772119008cc046c02371034865b21975192e065003460335c31f0ac76506a26da1ffc6d520874383e08743bba0ae40af6074b2a75023a411e5186ca2a80316aa3d4298417800bd286f046a701ac40dbc44360ae462ba5c343dba166c88af021a021d81e9caf2a426001508099c86c04361235380d5406ad035881ad00d9806f202f4a178016ee08ae027e811c8219cbca9098004ce436121aa9785c1005166caf19026721b010d8486c346a701aa80d5806a60379036d8082c85e9453b816f02a6c1005166c85bd05bf817a50de086f246a701aa80d4c06da020b229dc2a6cb8687efc1bc9046c100108f08442022201c2509c81548426b219650c9a337e0aec126b446f832d94f948c970229988e8200a30d91ffc08af02672bb7c10fc842e07df217800bd290f203782bae91a9c0dd7037d017010c7a18b608f285e002f4a43c822e286f0449baede89af84018c30848e87ff017a90de086f146a701aa00d4c06b1035a81b100dbc06e206eb81be80d7206bc06c7836b80dba2e6707cf2138c08f28b3647ff0ba680eecaeb5024721278093a0fbe42f00157916feba7e1ffc04c0026723ef90bc045c608028479461b23ff809082ea70316ab918082c84c0026723ef90bc0059222e30c3647ff031fc0c80063e174f03ef9266c138509990401426001701085c133a08f28c3647ff02e3c5d00048e448f0ba340c5aa28f031c01e7115deb90e0802847842c50b918082c84250a40a32780cb406600241a4a6d0890554a08f0861a461b23ff80930051e051f81e710c5a84b80317051650cd28cd6464b83278197c0d3f033c8120d2ade0624429222ff8143c5a2208f28ffe02a2876580eec84e51724812390a3c079c426805acc09700783426d21361089a04a9025b2131913ae0669464b819b40ce20ce70677034b809d0add6455e24be1ffc04d00b59ae3a82c526f588b884ce426742e3c097014594334a335d313c8c9703280180171bc59983c1c325c0ca00d3f034f18a8824f012742af4b6cc3ce410050a88842e021904ce823c22cd95c348482028301d540f460f5607af08aa05ab2a6b442a28b37c0ae404e3170e19108c0686f185b32ab5940b0b36823c216690c3487fe07ff03ffc5c0a85a305eb817b4187e07b403f683fbc0b3a061c16aca9ad10a8a05720271aa53859b230d95aba854516eba16a0175e05d8062b818b00f8415ea562701bc10de286f246f3235380d5006aa06ab01ad40dbc06b906d701b740dc006d403732de7858f10b3823cab7690a4a2de00247212785bbc1f820b1026f5213f0479484781575093a123a0a60850d02bea1cd823ca30d95b28850a050b0285c0eac07a403d283d5c090c048906278138d6e1c1ea90bc005e949e3237990b2aa5be5b2a857a03d52b6b10bc005e9437821bc91a9c06aa035a01b300d842c4656d883cbd0c02194d24d7040144bf813f1099c842c08e32daa16360edf96cf83c590bec17d8465b21979192e06520346034fc1a7ca166166c8b5746e7a35381acc06ca06f3817e826e084b409e915cf0a612d5947bf0138d6c841780886c11e5186c857a156422bf80b060584075f81ef4091407de56b281e095afa077548b3217810e7c102511ae120e171e16c00b64a32780cb406700673019e40d42156f023c218692e32060e460f255e90a42051c028e8120d27f08624444b01370c6942cd92be286f046a701ac40dbc0dcf0aae910d96ab81f380fa00f4e1564215c935a411e10c34ad44457f02bfc0b000581075f03d5c0f7807be07e7823dc08fc26b4566f815c80ee884e3563304e30200a2cd95a6084a603ab03abc1d7e0765135a215c8315c865c54ea032782a3286c2435505ab00de4990a08028b365677214c40a6a0a6e03d283df80f88040d137889ad10ae418ae465b232dd0cb8865e464b81934193c0652067381a301a7e06760352034f82ade2d100af885ab03bf416690c348c36445781bc10de28d4e035401ad40df406b0036e888bc0c5a8638031222f98183c860c42da018040b4884e903cca2d780b58228f5166814340f1886344289814500b0a55625948aceb43e12cdf967021ec059c685720c5721971193c2c3e588105ea43782ae843794b3742aa2101047a30b36461b2176418ae15ea562701bc10de286f246f32ae711a9c06a80355035580ae406a6035a8363c0d8406d408b7062b9133c8cb6465ba197109520c97032683278197c0d3f033b019e42ade2caa428c814940a48acb30b560785823c211e512cc04da422701e49091c8a1e024c04838298214342d58078544b30921c3c94b20c591815d0164d8b2552bd48eef55ce215c94eac11e5186c858202c181dd558ee2cbe4d68857214ea862b90cb88c9e1643057c42d581db20f4807bd03e109ad10ae405ea4378235381b9eade2149e052a16240b1385884ac44023ca30d958e4858202c182cb90dcc8d5606f3057c42d661e0a08f28c36535a2285c189e05790200211e153a808ef447721188119c04650467823581e2cac51435401b340de215f103be25b002e9604834ad7811b011ae0f2f4204a13f90bf851b61b2c06f402fd04f5861b2315c0c5815ea5117a6184378415c96234a754777cb10953aa87a403dea2a8876f81dd5154457c42d581df208028b36437821bc91a9c06aa03530373c0d84116e05aba41f9133c8b6604bf813002a46a53e166c8c3643ff016a816ac0bde05ef818a818ac0e4e03a503d9c0fd80ff643e9aae4045502be1560b81ff515ec1b1b0c2d0400423c2afc00af22c0603bd2a75011de88ee446701194119e0795428001e8108d8046e2055050303caa17a90de086f246f3235380d540d56035301b680dcc116e02cca2a790b0a0a6f02bc8233c0bec08ef4f370ad782b9062b9196c865e54ea0325c0ca4077a469f834f80a0605010ab781e5546761e820802859a55dd215c815ec07fd4c57232d90cb8865e54ea0325c193c065203bd234fc1a7c156f0b5603c3d2be286f04379235380d5406a60361045b820fc899e44b30259c0f2a841642fb025f80c188c1e42da294f823ca8481573815f1109b01de95746059842cca16205754048e424f0adf10da4aba10da706b546b7235380d5406c0036c81aa4d8d41b8d0dca8d4e035501a980d8406da363504794378237991a9c0d56035a81b500dcc2b7c42cc21665093c577a08f2852e052b8273c139c077a4787a5acc0ffa8af60a10a30b91bde86f946a701aa80d6a06e502cca1620d04414c10a1a85a60a5c8aa216cca5b6166c8b5745b32a5f83ff012e02d66051a04cf813e5137c8bfe177d044a09ad059a55af0accd2ade8643069fa1a85313c0c97064f013210d06068e0c7905688200216690c3485f402fb02f980b48868c43472347d192e0c9e032901960199e0669033c01a0c1a6e06a103288263d0990956f03122ac950c1c8c770201021380a4884b242698459823c2186915fe058002c081c681f9c0fd7047b811f958cc1669183c8d37434e21a79192e064d032801a300d080cd702d2215a10b6213220800ab210204a10682b4c10010b34883702d8956782cd232580d182a680b49059a5578217d0558805a44ad78abf9192e0686561526b4482321ba5207686aa06b7222f82cd22ffc15be88de02b72401916de08ce04c7a23bd19ae86500cbb040042cd232d80cd208ef44c7a233816dc0b6f025e010250c98864d0687056e87ff8ab8d0b8c15af45c781a31192e0cb6033d01a0c11de856844670a76956a8ab1c0990866943352335d192e064d032801a100cba056a447722338fadc1669559a8c97034302ffc0adcaa6245b7a83382cd219a41a6e098f45b72a629481a6b482cd2ab000b48868c4fad2325c119c4aa20b3485b10257015a10d068684464b81934200c8cb7046f08ee82cd2a65c54be07ca077b21ff0315c8cb6465ba19710cba8c970326832780ca00c96065f01a300ca606840345019e419ae05a45533863a50800859a430d23ff81ffe0b5e02d70131909722a8b4204a233808388ad74224818c05874100108f0861a47ff03ffc0972040944670107115ae84920241a2c390a38a9a60800847842cd218691ffc0fff153422d780b5c04c644bb01025119c041c456ba124809068b0e451b018c00c66149254ca10020b3485ad3d57098f4264225d8c71418310c1a95ac2b5f047842cd218690ffc0ffe07ff8a9050b460bd702f6816740c3818ae465ba19710c9a0c9e067b01a100d14065a03410a9140ad48b0e4249162f87ff03ffc08ca08ce3c61040042cd2a7950a640533029a0100c080a291b5512232d90cb88c97064f01a18545c0798446f818042b845ab00efa95f1437821bc51bcc8d4e0354035582fcaa72a08f0861a43ff03ff81ffe126b0477223bd0f3088d60236811940a0010064241a325c197e8661432c019e00d0006830344834dc0c9a0652068701a882ade29f845f3018910bfc056e47bb22af8162e05e002a0811690bd2845003782a13c2af42cd90c348ffe07ff818310ad085fc0587218b80c660524428c87db8451e053042f4a1b490b7a0d4e28f129c602cd262b9196c865e464b819480d180d3f069f016912ade2936430081db92b5e8f36315c8cb6432f27789192e06520346034fc1a7c15af0ab7a3cd83620363c0da804d0533b047942cd21869186c98ae465b219710cbca977064b832780ca4068c069f85ab01a7c05a44ab781db1526c95f142fe017f80de086f14312235380d50062e035a836dc0df40dff036e818b5147c152d53fe01650163e055251ef047942800144c0a6084da428f2835823c216690c348ffe07ff81e881ecc08f6023e818741dbc87b654bb823b911de88de046707d68200c85a44ad78325c0be80669034181a241a6e060d426422c380ad805b10ad10cb6432ea325c0ca00c9603460335c2b5e63a61aac06d40a610478430d2404022dc1d9642940140c0a022913148d8a4cc52b48a0f028403cb90f6c926b446f8180541dca560529e1f920b34861a45eb817b80f28a9094c572233c0a4279d20b34861a4c57232d9196e865e464b819340ca40ce70346034fc0cec0d3e02d2255bc526c860102ff013a40f12862442fb0233c143e277a0b34860e42d6860c861b217800bd290f0037821bc50de48d4e035401aa80df406f406ff01b6817ec29170316a2c3c637c19610cb48c97064f034fc0d3a93e20800859a4299014d143b416380a822854497f8b2f823c2186915fe058107ef23cdd1e3c926b4467817d8fae416690c3485ec02f703cfd507862ba166ca76813df0a201169c0b4f05b307c682aa2289714558a3d83e64a2c424741ea547a419014584138c0e3222a803ee81f88516aa8d645df818140bd286f2435501be451bc18ae465b21975192e0650064b01a3019aea36e0a4c05050282280c946c89f2c773c131044f485253b0904004200a1669186c862d437d267981a9c06f00af887a8c0f008ee74c5721414196c8cb7426721331192e064d0254820f8192c068c0329810590b488425029c01025089408ce08390c36545918a091e6860e85dfa82f82270558851f926384c7a13210972095608130479461b27f400bc005e9437821bc91bcc8d4e0355035580d6a06fa037001b980c5a858e084781239147e744a08f28c36438983dd90bc005e9437821bc91bcc8d4e0355035580d6a0dcf037d01b800dcc062d42c70423c091c8a3f085e27fc820021669186ca86a4299814d00e26251414180a1d0316c1f293ce43c5e1eeca82342fe015f50c0c07984935a237c196c97d20ae10401459b230d9509c853605370a15528ac5548241c32f90cc08661464b832780ca40d37034701a882b1a5f86123c0b170ba8048387bba17840b1c05e9455b21bc11a9c1b7a08f0861a461b2a0d9141e0508070f894505060062d50e701ed90f52a82342fe018181e5c926b446f832d920ea13ea11bc08ce064b9006941728348227048e9418057d8c55069e8b64a32789fc45540370455802f4c11e10c348c36540f216000b020e37128a018b5504007dd42c709ff1147e9f0a0bf806063e8b0c36540a81d644a28062d43e622cd90bc210fa0bd30c3653fd214980a08050503090a03128ac1d3509ca9f4e4ff80ee7427281f880f1c98ae465b21975192e0650064b01a3019ae18f804c7a63f8264417840b1c9daa0b34861a461b23ff84fb285ec02f681c980c3c25140316a1f890bc2058e13e121260147e276a430303cfd11be126b465b2325c0d0c0d1602c68adf8200a11e5088c088f02070420838cc1005166ca1cf42530138c2aa898ae465b21975192e0650064b01a3019ae18f831d30400465b24fd1192e0452303513db4a18a11489fa411e52fca048e4af8108f8200a11e508260414045f811841cce0e6e073f01d24121e073950ea230d94f28276b02f4a1bc10de48d4e035501be81bfe06e0037c818b54f2a27a0431f030b82bec1cf13f281c9402c701cb51d2e952d0320a1cc50bf81de224d705263f3b278e13b5817a50de286a8037a05fa861b21850183e276b02f4a1bc10de28d4e035401be81bfe0d96037a018b517eea77d43201f9d93b5254b40a4a073144f3a49ad095204e3065b21975192e0650039e245980d180cd70396a63e02644178039e417a52b90514e0802859a459b230d90c4a0b0f1334055440bd486f04378a1bc91bcc8d4e035401aa81aac06a6035a81b100da00db706e78375c0d6006b9035e0363c1b2c0dae036e837f81abc06e0036a01b984de226ed45a782d984e40893f029501654445e8c6f4733839b81cfc0749040b81ce50a78229242a92178022cc072d4272815f50bf20e5f4c57232d90cba8c97032801a3019ae18f802d2212b426442cbd4e3685280637a18502bec100508f2a703440b82078090a090f1388a14340a4a822e115e0c6f4298214f00ab2889e5383815f50bf204b6300d08af043f0133912fe1482080284794eec031bd0a60849e024729bd4082c853c1149215490ab410794de912330803054302e02130429041005166c853505372292859b29ba91d5e2d5e166ca6e743aa8b578200a11e5166c88af08b921298129e04a8072b83af80ed2040c03aca544d445e04e50597a776018de84d802f8814f01d3ca29242aca1549113c8b1e024b09b110c280ed745c785ac52e3262460a6089e7029021d4113de04aa02870565c31f016ce4334a19a9192e064d0673819d8ac8c100508f28b36461b222bc4b9826614312818b8161e197e42f5224fc09400a4f0295014b00de086f14379237991a9c06a80355035580d6a06c4036601b881b9e06b0035e0363c1b5c06dd06ff035780db406e60637a2cb94cd0048e42098105008c004610733839f80e920817040f01cb5087c266b039ca2d5d166c8576133883a5d171e18c9093581cc509f88b7e09fd08af02fc812d80a7805594c03089e9333215390a82164e0802a2b108f30401423ca2cd9091c841316af26534296265b8200a2cd90a6a05360a990479532a07101090a090f0bf28944482d4944438cc99410e280e6f49df264147070395c4c96218638430c365117a1ad51ade8d4e035601bc00dfa16800bd315f11d3d24d210e7a2d984b20260642a28987c4c52154f435501af438808401423ca1114111c0e1f0389838dc0e4c0816038421ca14c405b5a0a5422a8470f81c4c1c6e0726038421ca12bf684e52d670401423ca118008c20e670737039f80e920817040f01cb51d2e8b3644578553d0d5406ce036d010f80af2054e523a062b90b7c25923bc50c3652f6818b50df486fd46a701ab00da406e30378035bc0bd285e0038c81cf008f2a5ef0af2a1661093c05304e4381434e3d424fc0940416a177e05e94378235380d6a0dff12f009785127e04a0115427f4082d471f080fc11e5090a090f12ed24169149e71421cce0e6e073f01d240e5a8e97439ca15e80e78858e02f0819050bf81de2315d0401423ca13104a1e8413020a022fc08c004610733839b81cfc0749040b82078121e155112a101ce54b0221cf45b3096b10a0a0501028183a5d0e628e5f42bc862b90bec93fe4b200e9752c6214942a9e86aa06cb81b380dea05fa02bc862b909ea0cb6432f2397d192e065202fb01a301a7e0d3e0ab7892180c1885fc0300827f8398c30d94a2a8bbf0302a53e861b296100c5a8bbf02f4a1bc11a9c06cc38a30df6435401b34e28c2cd9186c8625031702c3c32fc85ea4527814a80a5806f04378a1bc91bcc8d4e035401aa81aac06cc03710373c0d780dfe036d01be40dcc0c6f4597217c416ae8b6602c9a1669166c87fe07ff815040a9885740d74029bc1d2e85f9030c22df8099898ae4254825b9196c8cb7432ea1344192e064d032801a300d200695034a016910bb80b960b650545129f894bc74bc141529e417a52e0e1862166c88af02f521bc10de48d4e03550373c1abc06f9043f018612186133a166c88af02bd01cf14a2625164cbf217a90a5806f04379235380d540dcf06af021f8099c896f05aba25fc0e6288df0300849ad0a3441de186c862d4bf206fa82f0816388b3430d9389a17aa49ee852c0282814040a061c40470f838dc0e4c07284386a385d0af205f60467823bd0c020cb6432f2325c0ca40d3f069f055bc30641005166c95571271a14d414dc07141149093b4445e852a186c86b546b7a35380d5806f0037e817a50c5a85e11eef24df0cbf0934ce2049354b564100508f2a2a842228223c2a62934e2d588aee064f01970935c62b9193c19723fa2873e2aa0357a0a4a82860800859a421a092bd0a6205320299814d00e260e6e07578554445501c4042b907b75202024bc11e8821d87b7c14140a02050303e521e611e2e85f604678180411be0ad642b825f48341c100548848413020a0399c1cfc07490aa8891fd0ae4249d4262092710a0a0503074ba397d10ec8e0608741cb6099c8400459b221d810de0435039ca102515ec0c964327219451d2e8c97064f019481a6e06a1068f855bc490c64420bec6c2e0b348b6604bf816910e6285f40300860c9237a14b00874072d42f521bc10de48d4e03550373c0db46b5a166c8b7f02de81539444017a60800859a459b21869186c997e0aa7a1aa80db406e9021d021d810de04350396a1ce50812956342a7232590c9c865146a70325c193c0652037d02d5d196c06a1068f818b516cc0b7f031c01691099c86244282814040a06057405f708cc14700397e47860574043b090e848588e1f071b810e921741005166c8535038a01ee1153c86d9436d235380d5406b51117962d921581c204550710247d4893f0250014a80a581557023ca5544133c84ce44b7890782fca123a08008401423ca2cd9186c8445044781c98102c15fb4a98821bc086a04d10272067980812862d43262327d0c9a06500677819d047e2096e44eb813a047e4072851fc235381b9e0b5744bf88fd00e1a88df09f10c364378037bc338817a612fe051a0e1b060a44290b3646bba1af11a9c06a806e781bc4cefc1005166c954f4aa881aa80d7a06da037488f5438808816038b2153916ae8b7f0267213350a5005030afda13444b741005166c84a604a704cd91518b368ab6855bc28da8c1e42cd2186917cc05f44789059a430d27f9017ce19070b490572116621498462284c40281814140a0223af043b011e1476688f6023e81e2947543cba474e87c803c628e047cb411e111ee047e079ba3c7910de043511ac900682002186946c0238c03ca01d400f1287964437810d446ae840943170180411be064c43272327d0c9a0c9e0328033bc0d4206740312213a0146e13ea0800a38951ae8f3f8200221bc086a0409464b2325c196c233042fb0100108f0859a430d21ff81ffc0fff0437810d4119e0409464b21939192e0c9e033a81a0c0d120692069b81a842ade060c460f216d00b9485ae05af02b5d09e0863302498b0e82002385d0e1a886f021a81025192c88cf046f90818200216690c3487fe0437810d408128c9643272327d192e0c9e0328032d80cea06780349034dc0cc006a1033a08cc146788bd702f601674167e87a62fc88cea0c0252ce0c348c36435a8373c0df4062d431c01891466084e3465907a143cb2237c119e11d62ade0be6023c211e50b348b3643ff01831183c85fc02da0172916bc0b5745df8514d163e048e448f0120d462a8a1f030087898292228d809d204ee0f13040042cd28b0c0874077403bc821d843d0a2ea457b03bd910de043502ff0190c0812946d464b21931193e8651464b819340ca00652069b833bc0ce80d1f0306217d80be8076d4274016910a0005b603b7228dc27cc10010b34a1e8457b03bd910de043510f3a10250be80c9643272327d29cc8c97064f0194016bc0675069b81a840ce8156f03062180409d2076e428001db5119e277e08f0861a5159a28381c3e075503d1855444584043a1dbd101004cf213392c9605ea437828ae51a9c06b5445f0b364378289e91a9c0525105090f891570138d15141114111e54c613cc12da1c6e0ebe03df05544087422a70ee917e5445f0b364808021d80f9a9d9632210401459b28a6c452284a6021d1554843b07598200a2cd90a6a053602f521bc90d5406da02a6a1b48587954e8aa8821d9147488dc61b42cd943da2284439301f493648043a03bca40403b2c2d5e44dc07160bf2888bc43d090100267226792c9605ea461b21bc11bcc8d4e06ab01be80da8062d4298228fc18fe064021570af61116089a908741c22166c9b240bf2888bc16ae8400430d21ff816cc043a077b2893510de043503170102529cc8c9643272325c193c0692069b81a840b94956f0312217d00bfc183208008c3643ff03bd910de04350204a5399192c864e464b832780d240d370350817292ade05f40306218040edca2314378237991a9c0d56037d01b50aa4c17a50bc03b9e08f2893f0250048e859b21310202004ce44cf288502c961d9605aba887d127e0595268315b90de50b36461b2679816ae862d46e7a35380da406f00298231fc2f4c100108028478423ca16690c348c3643ff01114111e15fb4394254c410de04350cf30102529cc862d464b219390c700c97064f019e00d240d370351819800d42156f031222f980a22060c429222ffc0b9485ac3b37050d0295014944142873e0b94183608741dca0800861a43ff021bc086a04094a73232590c9c8c97064f01a481a6e06a102e5255bc0c488bff05f3060c8200a104c0828074503a5043ec2f5418282bec2cd9186ca1c642d502d580c5221ae41990401459b2865c433aa1b310d6214d40a6c07c4080f8553d2be206aa03bf21b6809c8054c10c8221d83dc41005166c84a60aa88546509ca043a43211c404af521bc10de48d4e035501a980d8406da02718864110ec043a03e826c68777c3ffc0fac0fb6075b03d3c0f74848a1ffe056403eb03ed81d6c0f4f03dd20ea87ff886151c1c0e57075b21d940ed41c2142b2065f842901d7208f28c3647ff885bd1cec874503a501214121e05640cbf017a90de08de646a7035580d6a06fa0373018b50b30858e20b50c3647ff885a51c5e8721072719a987ff8855442b4216110afa15900fac0fb641d50bd603f6215187ff885600fac07d907db17ce83df01f210a8c71011f9e0fef428f0fff07a7a3d781ece71061ffe214743dd21f100f9205640cbf070851eee967a186d0fff108f8850d0ac870e6166c8c3647ff815d042488bdf02f8018a41f6ea0cc5090284d42be216b31e1f04794378237991a9c0d56035a81b300dcc059942cc224b8091c849c027f062b90f4086013bc52122505c1c4087ff81f64be7457fc2f54151441d48564105c071014198a117108aa0e782e2084490fc6a0f0057795ee83f1a83c02bdca103105e21ad51a9c0bff0378057c41e1e96b14b8c83278311e183a0dcc8d5606f3057c41e1e96b14b60012e8193c098f4332019c00cf206a10334a55bc192e0524464b158a86f7a1be51a9c06aa035a81b9505e43ffc0fb20fb732270b36461b2159041701c4045ef8833141ae861846f7a1be51a9c06aa035a81b9441781f8e0ffa87e3506721bc11bcc8d4e06ab01ad40dcc82f22be220cb1e1f1ad00ef5166b0b502629c193c0679035087ae52ade068c42922325c0a38066909fc21374a2cc11e50b32859844971c95823ca57a90de08de646a7035580d6a06e602cca1661125c048e458f07e0823ca30d91ffc0fff02c10160c0fcc8fae42b2057c0597c11e5166c8c3647ff03ffc0b4a05a605a702d3c16cc208b42c10160c0fcc8fae42b202cbd0dcc8d5606f3017a50bc01f7a1ffc0fff0e48215c83fb407f007f301c740e3c074003a081d800f580f7f03f283ebd09c6059a47ff07f984040203d502383e790ac615510f8d076580eec98ae465b21975192e0650064b01a3019ae05a44dcf0131912de205f46a701bc0daac100108028479461b23ff80d9806e206eb81be81bfe062d45df818140c8285c042a0815080b228416424e020b813fe0409425e879c82a283ff832500ffe07df217800bd286f2435501b8057bc3ff80fe8a03242a283ef90bc0056002f4a1bc90d5406e00afd0ffe07cf2158c2aa21f1a0ecb01dd940488ffe0df621be92d660d4e0b3e078382f4a1bc90d5406e00af90c3647ff028b80c6c051503c1a1e4140040f9e42b186c6c2aa205ea4378235380d4c1d9603bb2803037da1fd21ffc0c2e42fe03038315c879c465b21468097008df20ed0ffe02a2864a03636155102f521bc50de486a8035501af00dba06e00ff5015f9166c8ffe061722df8365684cc03bb212a82c3462b20802896e421001090d9cc3ff833b47f862b1a156f02fa8c1e8aa883ff80874087603bb23e792020765a0802847947ff87f21088a088f0717a15902a620719461b217800bd286f046a701b780df4109020c50401423ca30d91ffe08af0fb7222dc08c004610381039581cce0e6e073b239f80e880749040b812140ac81551027187e0c3f408a2e0637017a90de086f146a701aa00d9806b006d701b74113c0559429e22bd835d03a5e3f3c7e3e1a9c1b320a8a073c42f0017a50de086f246a701aa80df41c94315f0c36439e217800bd29b0d22cd0739457b03a5d35d098ae4366219711a9c0c9e037805ab02be2397a08008434021d01cb5099c896f04bf81cc50a340876046f821bc086a07394204a2bd80c988e9743268180419de27de08f0861a47ff87d010b00058103eb215902aa21dd80f8d07d800f9a88763ebb1d9603ba210e83ea21f763cdc15aa11bc401a0800868c468fa325c0ca40cb60328823b911bc1026186c85e002f4a1bc11a9c06fa06ff818b50b1c06414a96817f01e6e926b446f832d92fa42b7e166c8c3647ff87ca40faa85e002b0817a50de08de646a7035580d6a0db7036f01be81bfe06e602a8872680c5a858e085a064182b20554436361d110eec07c683e2684c40ecb07c70099c843402719dc1859b216f4ec0c30d90d4c86a946a701aa80de00df72a450401423ca2cd9186c9ee242f0017a50de086f14379237991a9c06a80355035580d6a06c4036401b780df40dff0e4a0363c1b2c0d9f037a01b680dc006e60316a16380c828b2f4847854b40b7c048e44eb02ad90abc85fa02a981150082c857d42a6a20f8083c1bd928671eaf4f6e810e80e5804e33db9043a0ee1043a076f01de41c1e074c043b0100108f0859a430d21ff80ee48af6077b221bc086a0409464b2193929cc8c97064f019e00d240d370351819800d4205ca4ab7817d00b5805244306231dcece416690c3495af0ab781691183c860e4292217c818ee18923cf884e30ee0a1ea4f55416c026443dd81cee07180f4e83adcf52416c42a441f880f0098ae465b262b1192e068c31f10479461b2144c0a2c15f1437821bc51a9c06a8035a81be81bfe06f40247218b5163e063805df877640c82952d02fe01f91171e0eb703f10627828b284c84200251b41e6c9dda0f1d04e30ee0a1f3115ec07a93ce705f60467823bd26de277a1eec79b20bec08cf056b223bd0d08864d196f0400423c216690c349e520f20a203c08b8045d074783a5908e88cb6432f27789192e065202ff01a301a7e0d3e0312216912b5e156f05f70c1e820021669080c07240727a55210cb0865a464b832780d180d3f034e816912b5e156f02fa0c1e8200211e10b349e3142510128c098c8669466ba325c0ca00cbe032e823b911de846d3b0b07e23c5d0a76058705688f15857c43bf41f920800859a430d230d90de086f14379237991a9c06a80355035580d6206b4035a81ae80d8806fa06ff81af01b1e06da0373018b50c700bbf0efc877e80f1098ae465b232dd0cba8c97032681940192c068c069f8337c19ae05a443122255c0bb404c644d7a1128097210262d661e0208028479459b21458091c8b1f0320a2cbd2a5a05be0268077a4127c88e64205010b0ef241005115e045642050215c36e019560a9b0cb6432f2325c0ca4068c069f834f82b5e62a2095873323a3011e608028c364457828b818dc0a2f02f521bc10de28de646a701aa01aac06b506db81ac00dba06e60e4d015482a6285564210889e8ec48766408f0859a430d21dc01dbc077903960383c0ee4874c057b03bd9315c8cb6465ba19710cbc8c970326832780ca40cbe0346034fc0d480679069f016912ade05f4029221831183c85fe02d6018910c6885862b9910100ecb075a03e641005166c99b1483f245b8098005bd05bf810590bd284240379256e42a6c15143b08874c4eb40eb7823284838eb723b793ad01ea6186c85e9437821bc50de48d4e035401aa80d6a06fa06ff81bd00dc0062d423ca15f50c0a0c2e4e8a86418eb5075850ef29d680fc5072c473ba17800bd290f0037821bc91a9c06aa3ac11d5c3a6f06b5037d01b803934744a08028b36461b21780177e0b7702de83b9d099884ce4808020f8082c842c0e9e018b50df48df646a701aa01aee06f00366857c413fe096e479b2275c09e4051a061704dd43f2428b80a2a05ea44b7256fc378c1005115e05e9437821bc50de48de646a701aa00d540d56035a836dc0df406b0037a01b800dcc1d1c4517028bc393405520773a54c533848420113d0c364316a11e50afa860506172514d17ee8b1f028a048e8e4a057d82cd21869186c85a102d1017540bac0bae0311038f80e841cd607772404039ce916e07dfa17800bd290f0087901bc10de286f246a701aa00d5406b5035f0375c0df40dff035e035783934062d42c7054b428a6935d09e406cdc26641005099c899e44b78130012fe04a9020b21e7512ce04e3028d01e11137c84d54338a325c66f4139408741cb707cfa62b90cb88c9e032d01a0839963efe12ec1026186c87fe07ff03ffc0bc00541055f017a508b486f046f3211401a9c0d56035a81b780df406e60e4d042402af42cd9186c8fbf42f0017a50de08de646a7035580d6a06de037d037fc0dcc1c9a0316a72500b1c07f84a968514d171e079d42df0157908a004b804c7a59f84dfc11e5186c8c6e051782cbd163c123a186c862d42c701814a29c3ffc383e9c870e40a1c800e8807d84e10a17807dfc3ffc1c6e0e7e03eb270850bc01f761ffe1c7a4717a159032fc1c500e3316691c2f1c6507ff871cd0eb485640cbf0714075bc3ffc38d81c6147db2159032fc1c500fc50fff07a7a159032fc1c500f5304e0464f0ce687ff839b80f72904a38430401423ca3ffc387e1c45445b8118008c20702073b215903646154f474ba1aa80d9c0ae735d10c3642f0017a50de08de646a7035580df406e60316a16382cc43ffc38820e2e039d191382b20407c2f542cd908681c2d0e15216f4087470e20aca3e5e1ffe1c2242b2058b52aa206aa026701aa40db41b71043b0772821d01cb536146a861ffe1c21071701ce82f9c856507cba21dc35a03b9a0ac8101f0bd30ffe07ff81fc01fcc071d038f01d000e82076003d603dfc0fca0faf4dcc86a841ffc0776427286e810de086f14379235380d5006aa035301ad40d8806de037d0363c0db406f90dd201fd137f08434043b86dc47cf411e5186c8ffe0df306fb037da062d4df721458dedc215c20b43ff8df3c3ff8df4430d91ffc0bbf0316a28b82d661e0e1ffc0b8f0daa011e5186c8ffe0de701e0d145c05160316a12391f7c8401459b215800b20145342df0157908a804d0020b2113426cc16690c3487fe07ff03ffc2d9296c00c53832780ce00679034b01a842ade0fbe429226ed50c5c0515031221e4118ee15d2460ba2d7c5db411e50c348c3647ff018b50c7006244dd30514d0b20048e42ba81450183c8be70f2105fc02ba860e861b218650c308636320b0ffe36af09d717ef0ffe04ab812b40f0685130f210ffe025486da80eec84e5021d03ff836ae8401461b23ff80de086f14379235380d5006aa03530373c0df406bc036e81b680df21aca03fa26dc1107c0420021206dc41f3c8b8f02bd013211f7c989e42b0018e0367218b60ac66dba096c8513096b0401454f2153914ee5f82166c8ffe027186c60365a07f44dad03e790ac610100aa886c6922dc04ce436d216f4add415141ffc1b530c9403ff80bd285e01f7d06f04378a1bc91a9c06a8035501a980dbc0dd7037d01af01abc06c20200a3ff80af40fbe42b001780366e896f026001059105c09670ba68783861b231b82acc1005186c88af026724e15107c087e4217017010c7a6ca61ffc1928364d0ffe060719dc8316a28b80a2a25ba166c9b23322117e41b9f0b36461b26c6c0c328618431b02ddc0c0a6b622aa01be622dc1ab420fd043407ff067681ffc10100aa88133910ec0f9e4d5a2554036d41bc10b1c508e119e13c208028479459b23ffc116e0460023081c081cac0e670737039d91cfc074403a481d280ac815510cbf0553d0d5406ce036d01ba40dea06f90d6b02d5d16cc05740d7403a5d0c3284f217ef059a4c57232d90cbc8c97032901a301a7e0d3e02d2255bc0be8060c42fe0180409fc1cc60c5a95c90bd30b36421a021d8099c87394b6c054e87ff86b0c0fac07d807db03edcc8c42cd9186c8619430c218d80c5a860516af05640d5510498ab1a35380d4c06b506ef85544099c9ab4436d21aa80dca06f20d5785e98200a1539153c8432053b8416823ca16610b32892e0b27848e82f5211e50de08de646a7035580d6a06e6341717e40d4d0479459b230d91ffc0fff0d01a2f5817bc0bdf02f801c941c9c074803a501da01ece0f8f03f603fb80b4c062607f3a3edd0ac81a060d3b81f4d340a916e421e81a991a9c0d660365036780dc606f002cca57c4125c0518423484f68200a11e5115e05450d09a68900998842d0d31235380d5c06ca06cf01b8c0de005994af8824b80a3084f6420f087e8200a11e50d4c06b4035a81af80d980db7020b220b8083a083f0d23a13901e1e85160af8a12390de28de64354035580dba06e60557a1661163c154a08f287e34d1401ff50af41a3a428b057c5091c8de6458f035580dcc16621e1e84004261a13f911ac08ee465b21971192e0c9e064b034fc0cf204094ab7811480a48851c27e91421458f011c409fc130e080284794360a1b090d5006aa06b3836581b3e06e50379016652be2092e028c213d9083c11a608f2899e436021b091a9c06aa035a81b940b308599449701239163c1f8e08681551133d08760fa70ffe07ff865ec335a071e03a083ebd08028c3647ff0676118dc19e947df215802020155102f5213310de2842d0354010590dba041d041f855987ff0267932505546166c86fa46fba35380d5406f00374855882f4c3ff80c0c079c42bb126b82b1821d87cf43ff81f7c8401423ca15802020155102f521331133c86f1421681aa0082c86dd037081074107e19c30ab317d80f21063c0c31092e162d04014808055440bd484cc44cf21bc10de2842d06a701aa0082c8db7036e81074107e0552155f056308080554422dc267a186c8fff0ccea38bd0ac8197e02f521bc11bcc8d4e06ab01be80dcc062d42cc2163838cc100508f2997c42b20553d0d54104946cb81bd40df208bf02308121432fc05ea461b21bc10de28de646a701aa01aac06fa06cf81b980c5a851842cc218f409ec86180bf50b0f0af8059987ff991b85170654d32aa8401423ca3ffc32460fff0c8da1005166c88af02b2055442a9e85ea4824a1331133c86aa037821bc5102e081e05bf816f41abc06da06a701aa010fc90f003620363c0a98859942680155426cc3ff81ffe65421ffc0fff0c9381c780e8219451f5f0cb6432f2325c0ca4068c069f834f82b1a62a20802993205e721bc10de286f246a701aa00d5406a603620363c0d8404cc44cf210b4082c841d026804d9861b23ff832568d4e037d018b50bc23efa1ffc06f002f5215807df4100508f28fff0c8ea1114111c0e2f42b2013652b8e57c61ffe191203eb01f601f6c0e2e039d01d681e9e07b90c7f97ce859b215902a9e86aa03748b5786fba1aa8354c4f28204c1861181c5b960980105a0bfa18920c5c18920c0a18b60a20120e1ffe18f742b90622d0ac21f560800859a4256012b4081284bc0b4917bd0b350fff0c798635c3ee42f9c60f46384c78c16c42d2462b9196c865d464b81940192c068c066b8263d0990840042cd212e8097205a44257040982cd2170431b68b8e02e2063542d243ffc1f2e8565057b17ea8c60256bd0d188c97065b18ae831889ae8c572197931928652032202f981a7c307a315c861a465b21979192e0652069f834f82ade61060ca0335e0b3498ae465b219750cbc8c970328019480d180d3f066b834f82ade098f43072307916dc51ba0dc015f627b6846d11dd0cb64b8b865d83280335c4c7c55bc307416691a6e869e464b819400d180cd72d39062d49d186fa82cd218690cd28cd7464b819400d180d3f034f016912ade062442f90c1e864f030790d4255be0cca24da0838864d0ca7180042a285fa91ffe05c10c19861f431003b9a166c8b9716af0d4e28a70fff0c1f861b83ee44085139e0dcf4374a35380d5406d20371835b81bee17ec02cc216652bb017ee0a6104c40272861990a5c17ec435aa35380de061923032185d059b217a10b7260161a9c1ad6166c85b905bb0ab687ff827380bca0eff4b64a1f55193c06a10ab785f582e32184702cc21b8d1a9c06b106db81b780aa2055d4886a1140b3641869186c858e0316a18b80aea062442ff060e859b23ffc172e0b5746e7a1ba51a9c06aa0371835b81bee17ec30230b3647ff8295c0a58182b03ee22e5c304c2d5e1ffe060a0c0f83b9920428dcf4374a35380d5406e306b7037dcc08c2cd90988180542dc860642f443258204c3ffc0de08de646a7035580d6a06fa0373016610b3287d54bef0c3683540dfe86c701b18c03435380d5006c406c78134026c42cd90ba68b574377235386e7c30d91ffe0f974bf5241191b9e86e946a701aa80dc60d6e06fb85fb00b3085994bf785bdc316c3ffcb85411e52bb830da127e04a020bd17e3449f812800a5c105e435aa3538ab1c5f3914ae5f722ade307a0a84105a0ce21386163c058e2bb50fff0beca5c482f545f442f5415e0119e23be2d8016c94baf232786674325c343430d91ffe5c0e10ec3e5e186c8fff0b9f05f1d0de08de64b89970187ff85d381dcc84e50af883bfd087417a003ee25eb0bddc1710171c1692186c97b046a701b8c1bde0598430c218f40c5a8df743551606861b21be80c5a964e0bcd0c364bd1016610b328635030ca37bd1a9c06b506ef96df859b243e4371c100108f0861a4b6005b25193c065a0673019e40d42156f02f525e01171e177d4317018910a3a052442880120d08a6045942250134809a604de4264212e40cd28409464b8c9687ff827382d663bfe0c348c3647ff817a9139c0eff4b6005b25193c0cce033c81a842ade07d54baf018b50c7005e102c7018910b3085110371a14911a9c051c06db81b7827f085510228055d823c21be90dfa8d4e035601b8c1ade0598458b82c7820bc891e0241a147008a6046d126d09cf0bd5174b0ac69508820021a310d1c8d1f464b832780ca40cb60328823b908128426046b93f887ff82d982e0c862e0b89857c41dfe84e407ff85bf11ffe172a03ee25bd11bde86f946a701aa80d6a06e52e19043a0b59a2e3c0af4061a4b5025a6c193c065a0673019e40d42156f0312214742af4060e469ba1a79192e065003460335cb6743ffc0de08de646a7035580d6a06e602cc216650b12105e458f07d58a0786f2861b23ffc2df286f046f3235381aac06fa037305be0316c3b99139e16f60bd316f60bcd059842c707d587ff817803eac2cd9186c8618430ca181416ee05e64378237991a9c0d56037d01b980c5a86350b330b36461b218610c32860602fc955c861b218940b12105e4b2785e6859b22ddc2f342dfc5abc30385abc59a40e1489ce0af8a1bc5096c06a806c784d982cd21321131e8957025d05a482002193819ac068e0b50256bc0990898f44ab16b48200232f90cc0969b4b4aa325c193c05c304ab019a40c9c098f425e04098b58a3278b56433580d1c16a04ad7812e84c7c19680cc006820b472114c0cb40679034101a8427f0956f028e167382cd233580d1c15af0a5e05a482cd219812d2a8c9e04ab81a382d2432f90cc08c97064f019a40d1c15af0991047843ff03ff81ffe0483444b162f828d012e0131e8669464b8339c19dc04e809f3062d42f0875c8338a325c334c1bc0af8c58f061b417840c5a86fa4af2a3538163c06e30b31047843ff03ff81ffe05244288058d8241c12609fc41ff5171e1f4e0e1485132bf713f5135d044e09b50400423c218690ffc0fff0b2b01165135e8453022902ed90c6404834204a11a024a4100108f088960225054a8241c100108705776163c178e186c8c7e031e14218200a2cd9161e05ea437821bc51a9c06a806e781b7416ae84c0020b21080084815660b308599458f01638161e15e50c5b0abe0229845a83ff03ff81ffe0658034002af845b41aa81adc06e5206b0c36437821bc91bcc901f46a701aa81aac0728437d01be40dcc0619430c216610b32863d2c01040042cd21710171c087702d221a311a3e8c970329019600cd20cde03288131909720409422501165136e13520bcc8b36437481be416ae8b770c3106350c5b06f2480fa1aa80df257ba0802847943ff01114111c07234385227380bd495c709b509ce0bd515ce0dcd0a770a990b36461b22f780c321ff6166c8c3645d785e684e7077c86a70def823ca1be90dfa8d4e035601b8c1ade572e0b10123a086c1026093c0640082f21624316c11e5186c8c6e0497018b5163e417a08f084aa2b8b1544436a235581bcc17aa0a38120e091c85880b3306fa46a706f086c7a1aa0378c26bd0a384fd60eea8b8f0f9d077145c787b8835406bc8247218b51ade86ac0dfb06aa2ac306aa0db5040042cd22d7812bc05a44204a16d816ce045209c3059a42e1817182d24100108f0861a47ff81a310d1c8c97064f019e80d0606a10ab7a2bfc0b02077442b4215a9171e05c6041b0a768a3a86a1834623479192e0650033a819d009d213ba192e1a3219dc8c970ceb059a42e1017142d24100108f0861a428e014840a3a13f84241a189108a404dc02c302258081284d4420d0494823c218690a48851002888120d0c488453031d0116509a413822964186a1a9c1bea0800859a42e10171410dc043902d2210251a3e86520ca306f00bd505bd16af06f20bd306f242bea1aa8370417805abc18b516ae8df7435506e9844f0aae8200a2cd9094c15512a33044a02298459836121aa80de417aa0bd4952e0aad0409422484838a930401885e862d8200211e10884044308b30479461b21428142c14c208f28c36424721ad51ade8d4e035601b8c0de006fd0597a2c3c0c5a85e642f08ee78587817a90ab093480de30a3e060782efc320c114c08128a7e0238085684cf21339096854520968105a0bd28bbf0c5b0400423c2117008ba08be02b822a3856b41005166c894e03a6a273c266425f820b41d35139e41ce186c86b546b7a35380d5806e3037e82cbd191e18b6080084784a730102514fc04520a80211e8a7ec1669295814df296304004a730102514fc04700228821590ca88655432b232b9192e064d064f019400cb0067c0346853710d10045a42a42163081341869192c864e4a36a325c193c05fe29770c9e033f01a38a38411e10c348fff0657819680cf206a1022d211650c488897432202f980a220c1e4292234dd0d3c849a064b819400d0c068c067f040982a4411e50d8086c246a701aa80d6a06e524c7095709910d370350818910c8851e613ee89f64291013a10bec18320c8641fe08a407fe0337033980d30516208f0859a430d21ff81ffe0b37029f02ffc291c8c9e032d019800cdc0ce6034b01a840d4a13f8022ca120d133e0bb7024901244137e84de42ef014880c488be60c69061a47ff019f81a1e0691034e815210b70860e4306a17780c880566289f040042cd2193819ac068e0204a1321095c169217cc307a0d9827fe0d500d76127d05a4464f068e82cd229f8097c0548429c05a482fa05a4864b24a05192e0643069b860e861b21b010d848d4e035501be80dca145a0c5b06c04361235380d541453437282c3c597c2e3c4c7c4fe0133e04de44dfa14745df430d90df40dff27970d4e0dc7056e4312216350d40864d1a2f0434021e850e9166c8c364878017a5165e86f04587835381b9e06fa06ff818b5147e43120ffc072203b301ec40f8a07ea0a1907d1827b051882bc142c820021025192c8c97065b13db820024f6d196c8c97064b0195008128452053f141186a701be8316c166128201862166c8c3645aba1ba10dd286a80355035f80e000df70316a28fc0c828606098708de10ad06e5435506f98200a1ff827a81339020b21a991a9c06ae036001b8c0de0099e42cc217a408680572039101d180ecc07b103e281fa89f5c11e10cb4066027db089609070478465b21971192e0c9e065f019680906889608b307fe07ff03ffc115e087e42a282a580abc8450027184f6d0cb88c9e032d01a08157c116a080084784477a23b908ca08ce046f102a8200a1b791b7c8d4e035401b001a9e099e421684168320862d823708ee833b04f0859b22df8261c11e5166c8c3643ff04d6d0a14050c038801cd00f6490f0087904de526ee85010281814140a580f2f478b23db90b3088cf02fb015e42712139709d3017a5274286f0499c937c82e9040851b9e8d4e06df857d82f4a1bc10de48d4e035501a980d8406e00266a45b82bec12a4132c04f042f4a14380de086f143be235380d5006b106c7813690aa844360cec864d065b8237c23ac10050bd286f04379235380d5406a6036104664267435380d620dcf26750b2f42960443c9b7429f842b4237c0c0208ee465b2325c937c17e89384431465bc1005166c85e9437821bc91a9c06aa035301ac41b9e06c205aba4d74082c93360267220f82664130022e2133a166c87fe08b301fe80e44072303a303a380ecc07b103e281fa81fac07f5093504ccd2672134109a3933a835406dd823ca1ac524ce1aca08f286a6499f06a9823ca373d0dd28d4e035501b8c1adc498e266c2d5e08028432042f855e859b222bc16fe48c208028479459b230d925c011b2497f21620161e048e435aa1ad91adc8d6f46a701aa00d5406ac036001b641b7e0dee038001aa40dd206fd0316a4c24082c8b57498681339099a85260212019050b7c054d21790401421e820f820f0133222e204ce4280814140a4c06414304a150c0afa8ab642a9854d8200a11e525e2048e435aa35b91a9c06aa036001b8c0d520b2f4296119b8200a1280211e86e3437221b9523468d4e035401aa80a06052803530359c0d7206bc0361118282e0849890ae4128e448f012800b10108f4371a1b910dca8dce46a701aa00d5406ac035301b200d9806d006e781bd80df40dff035c836b80dba06f406ff01b080daa12990200a2cd90ffc0b5745cf816e816ec07d148e5a15790a4a0450094d01059084a1171042f0265d23a284e3051f03cf910ec12a725370cb611df047843ff01120089c045943c32196124f00c970477232f808d8120e0a78156608984916186c85010281814140a4c05280947819040c5a8bf618df120c166d0479424721ad51adc8d4e0355036fc0dd24a1610ec1f46166c8b5745cf82e782bec1869192c864e464b832781a6e06a10306a2f98312432d90cb88c97064f032580cb4104e42250459823484f58673833b809d013ea12cc2fda11be23ba08f286de46df235380d5006e3035b0423c247411e5166c8c364917a490424b611c5091d0b36425001620211e844c081d81b8d0dc886e546e7235380d5006aa035601be81bfe06b9036101b54248a852508d991cb8200a45e8125e841e132f0401423ca14b00a5005984371a1b911a9c06a8035a81ae40dba048e42c401130125e84230ab304550abd0401423ca1ff8238e048e425001620211e903b0371a1b910dca8dce46a701aa00d5406ac035301b200d9806d0037d037fc1bfc06c2036a8105922e211f742808140c0a0a0f3e43c9a482c7fbc16e8304c2cd916ae859a43ff02d98173e07d1443b015e811be06010477232d90cbc8c97032901a301a7c05a442fa860d8200a1669166c87fe04cba2d5d16cc0b9f02dd02dd8173c07d142af23fdd10bc087602bd0472d0a32052508e8a28f81e7c88df0300823b9196c865e464b8194819ce0cee0346034f809f485a44306a17d4274430d90c5a852044ff213a909e231be186c85304320828bc316c2cd9186c86b5435b235b91ade8d4e035401aa80d5806e3038001ba40dfa0b2e42cc22c3c149e062d4320a16e85abc100508f2919708d18423c091c86b5435b235b91a9c06a8035501b001b7c06a9233704014371a1b951a9c06aa035301b780d8404ce4266245c4107c105a080284794281814b00a5005984371a1b910dca8d4e035401aa80d4c06b5036f0359c0d7206bc0361012390b10117d0266a45c4082c844c20e9040148bd045dc20b4100508980422125f04014205025b9089c046a125f0b57166d0401442b810b82af41005087a41ea0d6a8d6e46a701aa80d8006a920fd0401423ca30d9115e10f00847843c820c411080887817a50de086f246a701aa80d6206b506d78373c0dec06fa06ff835780d8406da089d02cb90b30858205878293c0a58048e4316a1905099c8817040f021f92278054c42a98ab6859b216f85abc100508f28b36461b222bc223c0b2f42c102c3c091c862d440b8207808aa055e4892815110b7c11190320a149826742bd80a820a960267214040a4c06090c8304014296013390998883e0200a11e5115e110d454f81239103c0455043f22a582af440852124373e080288af055b215750860115608028479459b230d921d48584055b2157508600b7f087d843dc2f4c21d83e742cd90de08d4e06e78b578457840850dd086a803590455836f242c06df41b8d0dcc8d4e06ab0373c1bcc42b208f290d542e9040851b9e86e84374a35380d5006aa037181ac80db00dbe06b70423c21ae123a0cbc86521a7d0401440f10ca8200a17a50de08d4e0358836bc0dbc0dcf0855a207821840b364457811540abc8b7f0a89064d0ced064145bf0b57859b222bc08aa055e42a08b57851f0530859b22d5d0c0a15f6166c855d455b211500b7c15120b7c2ada0aba8ab6422a054486a701aa00de006e8081085e9823ca1ad41b9e048e4810812800b1005e94597a37991aac1b9a10fc265e0a78155a08028b3642ca017a10de08d4e06e7840850a6a0a6e0aad1090156d06b546a701bc02f441638316c12800b102cbe08028479420901118111e040e0810a1ba10d5006d806df015102ae411d5192e32da0c881892080284cc4267220f80878105a183e15f60a0a15f6196c89f7464b8cee820f092f8200a2cd9115e04a604a701030103e087e099b0401459b21331099c883e05aba10590a861702161e18b60802847942230223c2aec11e51ffe0e2f073b048e823ca1ea80e32073c091d105203b881d34208c1dca166c85d203ac81ee05abc10010ffc076603e2840982f00f76880f840ec204217aa166c85cc16af07fe07ff82738139e0ef7476f226b909a88957176d0dcf4374a35380d5406e306b7037dc80c4100108f08ffe03b001eb01efe07e520550ade42b8231d82c6c120d08128660464f064e82cd215180a70057145ff85a4859b217345abc1bc11bcc8d4e06ab01ad40df406e6023ca30d90b3085994587816200c5a8b1f091d0b3643532355d1a9c06ac0378037580bd485e842dc8b578200211e1192c0cbe0204a1e880f78120e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16630 20725 == neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| pos 114 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| pos 114 ||| pos 118) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16630 20725 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| pos 114 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = false) (b114 : f 114 = false) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 47, 56, 65, 78, 85, 87, 152, 174, 193, 212, 214, 228, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| pos 107 ||| pos 114 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b28 b32 b39 b42 b43 b76 b87 b96 b106 b107 b114 b118

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 10939850883))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 40133852209159) (leaf 40134925950983))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 1155085) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136398098442)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 87420906365063) (leaf 113809185431687))) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 97316511015053)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 1220629))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 26940786663433) (.fork (leaf 31338833174537) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 31338833158153) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 25841409253391) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971407) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 132504104607919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 64325524299827) (leaf 64324987412517)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573461)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460757)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 65424633258023) (leaf 65425170161703)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 135801968418967)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217821735768226848834) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57729796874309))))) (.fork (.fork (.fork (leaf 44535120437257) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 119310502125765) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 51132727140421) (.fork (leaf 59929625501773) (leaf 51132727140365))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 121509793800333))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028331806791)))) (.fork (.fork (leaf 61028331806735) (.fork (leaf 100949364644899552838074382) (leaf 131405532717255))) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 122609439662223) (leaf 131405532684431)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132505178595473) (leaf 132505178579145))) (.fork (leaf 114912724066449) (.fork (leaf 132505178579089) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 64327672045637) (leaf 51132995510293))) (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 121510599237829)))))) (.fork (.fork (.fork (.fork (leaf 121510599237781) (leaf 119311307415701)) (.fork (leaf 134704470204565) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 1761367))) (.fork (leaf 65427317907527) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 122609976631447) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (leaf 66526963769431) (.fork (leaf 53332287332425) (leaf 66526963769429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 67626206978075)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 70925010313297)) (.fork (leaf 53332555735073) (.fork (leaf 70925010280529) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))))) (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442787) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68726792429613) (leaf 59930162339885))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)) (.fork (leaf 110016824881924623630434348) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 110621361578709332567638062)))))) (.fork (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 141303419363565) (leaf 149916247450678124873580752))))) (.fork (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310192311))) (.fork (leaf 135805189939383) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440393817)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8255332459) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816755))) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727731888189))) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 141304358985975) (leaf 141304358985967)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4260103))) (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4227409) (leaf 4292945))) (.fork (leaf 4309329) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292959) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4522389)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4506053) (.fork (leaf 4407751) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061))) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489679) (leaf 4407763)) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4522461) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 11274616843) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13690830859))) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 16107044875) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 11274616851) (.fork (leaf 11543085075) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 548883)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 14227767315))) (.fork (leaf 14362001427) (.fork (leaf 745491) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 16107044883)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 16643981331)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))) (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1335363) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1335387) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 109962437656616))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 116559775957036) (leaf 11543470124)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 112161863598126) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686))) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1531971) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))))) (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 14362828886)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 14227767363) (leaf 14362001475))) (.fork (leaf 745539) (.fork (leaf 876611) (leaf 1925187)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 16643981379) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 116561923440716)) (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 1925211) (leaf 16107044955)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 16643981403)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 37716295688) (.fork (leaf 38387613732) (leaf 38790381618))) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39461732434))))) (.fork (.fork (.fork (leaf 39595999320) (leaf 40401535092)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128809)))) (.fork (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599))) (.fork (leaf 44162933309) (.fork (leaf 5456529) (leaf 5472915)))))) (.fork (.fork (.fork (.fork (leaf 5538459) (leaf 5554845)) (.fork (leaf 46176444995) (.fork (leaf 46310679107) (leaf 5718705)))) (.fork (.fork (leaf 5735091) (.fork (leaf 47653020231) (leaf 47787254343))) (.fork (leaf 5898951) (.fork (leaf 48592659017) (leaf 5980881))))) (.fork (.fork (.fork (leaf 6013653) (leaf 49800766029)) (.fork (leaf 6095583) (.fork (leaf 50606170703) (leaf 6103631)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6595163))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x5c182e2d9721dbcac85a102cf137a4bcf807e003a901d841ddc07b603e001f640fa487c647d5b721d18fe0cdf2f2b2167028504373a1af5e202f3c979c2f3b43ad80f5807b8bcd35e6d1ccc21d181d560eda03bcde60830e03b180f8579a60ea2076007bf81f7af305721dbcac85a12f31a1db00f73761ebcc0874603a8d34caf2f23b9aef5d721dbcac8b462f2c23ed8b9c974a6bbd687d873314de92f27a3b680f580f7f03e021f09ccc57060b8b65c87463f8337cbc4207e003f081d480ec20eee03db01f640fb80fba03e9377a8bc6a8a5a02849435dbc6c07c642d4029faed542aaeecd5721d18fe0cdf2ee3245b91a2e8cf6036c978987f1050d76f14327e68ccc1f190b511efeb8b65c87466f9256892243eaebc3a85f8077501ed2668d78610c38077903dc01f79ccc578511dcc07b203ec5c11ae2d9721dbbdc8e97075b01db01ed407b903d83781d0a12077e44e3db23ae43a337cbb8c852e08b721a210d148d174272033a819de0cf60347034981ab60cee06c581b64bb00dc8124fc924b80efc87b166110f46aef3a3a9c1d8c5ce4ba9d5c87448b0142aee35721d19be5dcc452d01424b6485ddb2eeea1d44ad6c3a6eba9c87608111040145c5b716cb90e8cdf024702478123e049003a303aac1dd6081a03b8374eed7757719bb9087460755dce4a6c49361ee725653cbb7a8e9703a881d49b8b65c87466f813929a7d7544bb72876c2ea70eeeae2d9721d18fe0cdf2eca81ed81f7407d26ed401f190b5050d7453f0161825362b1a25360581158d5c5b2e43a31fc19be0aab2ecd83c29a66adc87466f826dc09c251921e3704b41fc41716cb90e8c7f066fd335864bb76490cb3753abb0c84b42ec4375f008c45ce744db826ec13745115ba535d4e6eaa8f5baebf8fec1138e5c5b2ea721ec1b9143d6ebafa077eba9d09c7baf35c87466f82b2e9b25753908d48c97450d81438143e56c3457d82bfc1ebcdd652eb5153b80f22dd5abacf54ee03c8a13700f12886b7435072a472b236e80dbc07040384143fc63f6078943c8a1370b8b65c87463f8337c13174902b8b60f6a03d821392e454325d0cb007e14200a2e2db8b65c87466f81188ba52848e048f0247c09200eeb03bd020680ee0dd3b076f33d5409c94d8eb90edd31076da1684ba6889c723898ecaae2d9721d19bf4d3eb8b65c87466f81390a696859e03b8b7241d0dc2e2d192edc5b2e88230fc0c4006210311032bc174c0baa0653832ac1f4edcae45658f734b90e8c7f066f94fe41f1e85a1058714eaea5fc2e2d192edc87463f8337c73308bf702fe02fec0ca806561ee794d49b90e8acb2e7583e2d0b425cf803c221608b90e8c7f066fd1f5ae43a12d00a125ce74587026e81376251c03ca23c6910fe16b8429a2b6885859721d18fe0cdfa6a75c87466f816869b2c245814b4052e08b721a210d148d174675033bc19ec068e06930356c19dc0d8b036c9716cb99e0fa703e881dc1ccc42e2db97885d605d70f73cb90e8cdf25c483e2d0b4249f907d522d288b40483b1cbe850a07c4a145691b10b8b6e43a337cb9548baf1ee6972b9161c47bc225983eb90b3c49f929fc8f8fae43a31fc19be4b610f9d5c87466f97281b9023998476da1390161e05c024ad4c569fc4010051716dc87466f8e585091c091e0765346800ee2859e24fc83b6d0b500b0f98790e2f438d236e80dc006f106efcc278583816a09b461006b8b65c7e077701f490fc485a927630aab21c8a2e1ee31d71e01f8e0fbf07bb01390b8b74c3ab8b60ce72e38a1db01dd6077a2e32077085c5a325db8b65c672e33230fc0c40065807d3a16a551c5716d12cd716c8158e6620b533a0e08008b8a5fd790e383e74438c04bd2ea884bdc2c58b894859c059f82ce80b405c4f03f083bb80f6c0fba24790fabae268170273541db01dd6077a9ec3040145c5b706519b60cdf052d8297814be4e052b7f134d0b860848e048f03aac0ed80eda077303ba81dd60eee43bc81de809c852f76d5a897eae0d170b599a01f72b83607e003f081d840f6c07c003ec81f898e0685aa2288b14881e148b4e2e0eb33a5f44533a4b69e3e6aa62139a28e583eeab82c8a16076bcd6dae0823b980f6407d803eca3ed9ccc41005b5c0852c052d01498b67c07e003f081d480ec20776077701ed80f8007dc07dd16c901f34db4603f136d481e148a0e0505814201e7c87a96733364c81556442c07d5b0bb5888c8b0605570156012dc04b8025c8febd109e06744675a33b90cf0867a4675019d819de0679067b034f81a9c0d8f0342034681aee06ca0345036bc0d3c0d8e2daaa29a80a640a6704df0138483c48f2a478db6d88b6e45ba846dd01bf00e540e7a03a216251b1028bca025881039113c5bb00647a1ce90e7886de03710385c0de004f444ff08ca8234a325d18b45b61432d2116111fe0664a4cf0c96464ba37a80e720c8f4623031680c5c5b8c5425a100508d2846a45c5a1cf91cfe8dbf03710395c0de805ae02ec2239d096208fe0207245885d2411da08d2846a45c523259192ed8c945e501741177c8bfe0329219900cb48e7b473fa16b80dbc06e20473a1c380de808fe02812a68508ec89df5d2506dc46dda36f90dc28dba036f036fc0dc40ddb039c83a281bcc073e03960323da1eb6d860c7963b617168c974647031680c5c065a42ec219900c280cda45e5016d9748c42dc58dc316158fb04b42c9902c187f103244085b88cc0a67c526516370bab462c35d520a120a0f028303c291e7c87a95fc402c1ab4dc2e2d192edb3245d7830fc0c400622032c11c110a12078644e3d3abad7f16c68b65c85f87f695b242d9503efc1eecf99e0a123f882d918e5850f988b0e450f0acb9ee3046a464ba286c0a1c0a1e07b501df99fe2956ca089040145c5a1238123c049003b603ba81deedaee4284814181d94876944e3811a9161c04be46fda37f91b740dbf03788386c1b9e0887492f011d9121cf5a608028b8b463f8339c9c0a56fe2072a1238123c0eab03b603b681dd40eeb03bc96bb674553dc476f42aac09c852f7425f237ed1bfc8dba06df839e80e6843942b7ea2c39d08c11a5b2a0848902450293c14ac052e2d65218701d4c076203bc81ee00fbc07e04473a1a2119d40da60b4d83f1919ce8c6208028b8b6d11968b0b55a89170247024780e8c0eab03b603b681dd60eee43bd0f8f409c84e8a61e983b29097c8dfb46ff236e81b7e0e7a039a02d68a1ce3b7a08d2da6003f081d480ec2077603db01f001f7407e24473a1a210d12868a4675019d819de0d26069f0356c0d440cee06c596a5116b4fa22b50e8a6a04df0fe2109c20f2a478db0e380f8c85aa20c10233d114f06ae216e31612d3601f190b54398a20c103ead119e846844538223c818c9e6510230799884140c46079f2192576380f0a44ef231980f5289fb44b51e43855590e441e148b5a07cd2b1b85d5a233023de14cf8648847ffaea95a5c2d2ba3b580ee937960f580f7f03e103e1919ce472a16142e9b2d29a3adaca5c1390b4a08e97a699046942352325d11ceda36450d814380f720f764673829ad0e228e264713a36e81b7e06e00395037f81cd40c37461b2fc40a5780f5b61ef877ead1982d680f9ce58617168c9755b4a30fc0c400fc74673a5e282fc03ba80f6807dc47dd83ef909c80ce70c9f4440863f968790bf00eea03da4cd28234b67d00fc2075203b081dd81ddc07b603e003ee811cecc5f1fc401a210d12868a468ba3c2919d406760677833d81b4c06a2069d8362c0db250d76cb32cd200f8c8586299f1519409828fab6b650251c0f52cde446370e83c4e54100508d28b8a45c5a3259b37089170247024780e8c0eab03b603b681dd6077a0473b317c09c806884344a1a291a2e8eca4675019d819de0cf6025f21a601b4c0db606c581b641bf68dfe6cb3236e81b7e3348073d0373c0e680edb480282c3c98ac90210222230dd186c8ecb4217017f8182e04ca45ad82edc5b94065262a78ccfaca902b9808d2846a464bb663914360a1e074b83b580f580f6a03dc8239d16144c5f027201a210d148d1743bf233a819de0cf606d30362c0db20b5a2cb323d7966904fac28d5813091eb6d4ea02489567c191487b146370e5367624100108d28c976cb28e6611d4e077803e10329c19563dcd0473a2c2898be06884344a1e1919d406761924833f80d3032b905ad01f39a3e20c36461ba46bd09848c170613817f80c0c0947024881e591e3c84ca57f134c7a9bb0b8a8234a2e2d192e8bf702fe01d440ee80f7f032a019587b9e08e7662f82c280f08b249030d22d68a3e21f321d6c0760b297594a475583ad80ec0076147633998aa6c965190ef207b899ab5941448b83b580ee839980eed56d12b7f15c641ddc07b603e001f701f7407e26c97a2becb260d93207d5b111ab8ec2d3899350daa160d4c4eae3e8acb2c3ba26dc14d40532053390da97f1084b42c3e211880b540b4e03e323ead85da855805570156487be3faf44df013840ce88ceb4677219e10cf48f2a478da33a80cec0cef033c833d81a4c0d3e06a70363c0d080d1a0351035dc0d940daf034f03638b17858d103d4b5ff41e7cd8ed2c6ba251c12ec89272c79236e80df962060e720c8f43170316816b6535617148b8b464b2319818ec58e102ec217640ba0894b02f62306886143259192e872a472ba36e81b7e0ddb06f301cf8a1eaffcab1a40c8f439ca36e8b12858d2188d6326171484a4051b825d98058092704e5161f82e842e2d192c8c9744f70272c81360f3e4317031680bb08e5746df81cf9425c11a508d48b8a464b2325d179405d0449395fd812ec8f3e44a3812900f52863c2c4a236e81bd407390647a311818b40bbe45ff019490cc8065a473da39fd0b5c06de03710239d0e1c06f4047f014115342847642322e928200a11a50db818e04b41223b810d4089b0453822ec11ce840e42dc028ec0908ae92421c837ad2c52110a080284b2420640f1851b831bc4fbcfeb80b540b4e03e330a7c7d5d5cb40f8caead17510947058dc233023de042dc62c2436a45a703eadaeb0d33e2bf88130817148b8b4785310b07f5ec446433a233ad19dc8678433d21560155c055912b989c1c4e088cea033b033bc0cf20cf60373237391a4c0d3e06a70363c0d980d1a035101b281b3c068a06d781a781b1c0dba036f01bf00e020e0f0385039bc0e880deb0715039681cdc580c45e5017440ba0d8172c1103c6d098809272bfb025d91e7c8947163e81ea509480f2a443f830a826cc262c10d6581c4515829ad4052266a1e7ca6074314024a8196c948e137409bb079523c6d1854086b1d41a14c42e26099f4304260785c522e2d0bb085d902e835ff1affa0f1b6b922303c0a8842f213812323d18cd5e0613775fde1e7c89ca163e89fbc0c5c528ea6ef00b2137609764314100b12967026e092257590785310b07f5ec446433a233ad0cf48aae02ac895cc4e0e270459b0833a80cec0cf60373237391a4c06ca06cf036381b7406de037601bf00e020e0f071f0393c1cde074406f5838a81c74072607371009c08d48b8b6bbb15e490ba257bb04bb226e813760f2a478da21fc1854086baf470401423535eac094284a0426201030105e2c7d046521ea508c284a4043f0242c135e3caa08d4886b2bcd81ea509480f2a443f830a809b289b644cb826582e260a4602b92d2d5303c325d58fa063c1cd22981d191e85202013032fa06c42e29171685d842ec82f180ba08c8f463315e0412ec894e04a581ea51e548520043f8e690b1e412d8137409bb02f623ca91e368c17060faea0d0cc8052018fd040145c5a251c12ec89ba04dd83ca91e36887f043595d840bb08bc602f0824f8191e85724207297f412be472418fd0b8b45bf017c00bdc3a83457d2291c148c16fa64895d4e85da0f0a592214cf8098484c14200a11a91716a70459b0953b80dcc8dce61b88e8043dd80dba036f01bb00df80e3e073783758ae6a05d844b3a2f18127404240647a232918fc88a6447bc7248200a2e2d0ba205f004af017b8128cc2f16519572b18b0d71a873d21cf91cfe8dba06df81b880dcd43b2192c8c9746078179118aea12e1f34d3642288b338514d405aa86d5040145c5b5c21091c091e03b603b681dd40eeb040d02e9c7c7a5703076f34d901db68b07adc74cd02072938189eac570242c156f387cf34d908a228b07ade7074689f956f8476d03ba81db6cd741dbd4cd02072938188a22cd741f3d56d24200a2e2d091c091e03a303b681dd40eeb040d02e9c7c7a56e36b6fa271ca1d225fa1dbcd364076db5b7809c94bde138e097e437f237f90e0086de06df81b881c540dcf039a038da6da51cb1ccc431fcad9685f8077501ed073301f7208c55b021716d33e19220fd60a67804c15fae856083b603da8a23c1eda0800d6b5420481d181d2e075103a9302f8a1cc8b0e749950d41d1d56b0476d01eb01efe39980f8155b0077701ed81f7456aa4565cb9887cd357281e14d65808be95a54ad44569d19150da6436a233a819de0688a1ed0c4e2b4d0f3ea99f4a8d9fc402c186572257319b0ba0185c5359b8ad068624032013ddd8a9e0cea07d5a1b0475de8b1a06d7a33bc1b1605d042f514df6b3242e29192cd67502e22332c16b616974329233a81b5e8da60677819191b1677a6171486c146c3233a819de06c4036a3b0985c52171818960b5b064b3599973d0863427910fab6b2f81f190b4c14281cbe8160496654eb00be80a760323346911b4c8cea0d590c96464ba2becabba8aab1fc4095cc8f78533e085b89c1c66c227044373237391b9e8dba036f036fc0dd80e3e0727837ac0e4855f907d5b5881ac5a8cea0344035b80d8806d6093e0cd209eee064646d3a19d80d74562e6b04a84b85adb65486a7013050984d4ee21b88e8043dd80f2a478da3cf90f528a37026e292daaf0236991b4e8cea033b01a201adc06c4036b01ae824f80b5b05c523259192e8652433201969ac1205d069b403ca9183469020802846942352312c14ec0b1e42d6016b8111e08e74465223f808bc0476420721465e614325916fc0b2b05ab0233d767608a703d4a31b8925c0b5b2af02369919d4068c06bb01b580ca4d5ce433202dbc182e10c102cd22a3a178c3229189c3a011e7d040145c5a1f197f103f5821b494cf80982d33c02b02150014fe05d844af0cd84207432590ca48b6f29bb98019d1c94618160c55be03e334eb07f5e05f6191c93dd50b888cea2d2f0aab2adc8e7a01f5685a6999d0ae61b28016011ad48d6b4675033bc0d8806d6a2ff04e405ad153dcaafe55862ad483d79ccc4160808d48c975cb0a1438143c077e6a5883d6dab29444a0802d0f042d3044b01c5e871946dd036fc0db80dcf162c840e857314dc06ca0058043d8a35a90b4c4c62249f033a81e8c86c4036b07d05d2442e2d192e8bf702fe019640f988b0ea6a30b8b464bb558117ee05fc05fd019640ca8065603e622c380802d56107c5a18651ccc8e67439a236e80dbc0dbf036e038f81c74072606ff01c64a7f497fd5f9084c1a9d651f382352325da1a68afb1cb0a286c143c0a1f065503d791716d50d07adb4eb02c0c54ee27d601e45098484c144a3954ec0bb08c0705e3955051b7406dc0f7603d19146f544e0dcc071c072583998110ed05c2ffb0b8b45e5012b80bdc0f46451b9544d0db88dba0373037d80e080e6602222221da1fe0619421c81e25a57e84dc04e794de90a28551646351503119d40da60645353a91b1486c6433b019e40d44069e817f0c96432924c9a933c7bd424fe079943c4a144409b94dea17148b8b45558581815cc4fac02c02d94009828d6a467501b100dac54ea0323232290bcc05d042ec93de80bb084ae1e8d040145c5a1238123c076c076f35385161c5239097d5368443f837f96fea221e17148b8b46230312c189c05d043cca2f28a390176208028b8b424702478123e049003b603bae961c2e2d192e8baf030e030fc0c4006210311032bc0cb00ea703bc01f081f760ba605d50329c195607e16382231fca9828acb1ee6d4c085ad07ce82c10bab48f78533e134094c49162c547f03d0352900f0cba39262f94618a9608aaba2930f8f6a3283eb973d0d45a69b82312c0c480b6e29be3153c0b5d1662192c84b40260b4e94128e0f566a4003e3da8ca0fae46371522819148c8b64e501890a8188cea06b501b041b2c39e86a07016010ca48b6ea2d90da65b28233a8a28086880346034e80d4206d604e554068555d3ce8200a273c189c546207d7351941f1ed3ac28a481e194e08d1f10261213050dcc8c37461b236e80c0c0c27037e025190818082f04b3a22f84654fd600b4c4839743f0b2b2a2a81e1974724c5f28c30e7a1a7ee537069fb34df13e828634a6d304c24260a1244a838542a07ab34e6012ae07966a250d942a23d511d1b4c9436a8770c964645218d016b6065246d7a33bc729acfa5028803c790c0cc9560800846946d32369d19d40676033a034e81a7e09cb04ed213b90b5c0a4b044b0239d7e16e73a08d28c6e0645236991b4e8cea033b01a200d4206d6069f9500d0b5c08ae11cf040145bf02aaca758270468f88373d186e8dbf030301c90128c8b560417846885b7828ea8b9c32591a7406a1036b02728815627de0982894729bb89f78234a13090982849104a38511413f689de428e40c29f3504019d0da16a094dc2aae9bac100108d28c9669be3125c16dc064c031a1377d0b5c459f62cc036991b4e8daa4473a33bc19d40676033c828f81a360d9b0348035d80d8806c80695145f495e48ae70306015d0165c967f498b8f30c162e081744ab53748200a11a916fc2ea223de14c49162c3361138229c1c0dcc8dcf46dd036fc1c8e072429dd82d5879429cb208d4c7d169db013d1292c232a0802846a444f0226c08c8040e423b22a9c8e72890f166f0afe9f3b05090507814180f0c87a047ab34e60a70ad395436e236ed14cc053406dd01b781c2c070e027a3030c5034256c11763f0f235f5385436e236ed1b7c8dba036f036fc1bb60e16038881c381bcc347642988148422c4d3b208029243420721bf9113c0937036f0385c4f5445f42ad43259892e430a0a608d4e48b5519e93778469a8750646857f52d38495825d9177c89bb0c0544971b28016019bbe8d6b45f3033be247c60343624e5a910fe15bb0db95160a2830aff9b030b8b464bb4d3d0bac0bae05fb817f00ea2077407dd31cb118fe5353457d82c389bb61f32a6a24b980f9926811b15861aa9a5a1d180ea48ea77331531203f081dd81ddc07d2541f231fca66a8aab299b94ce114fc3f58a6730dfb51970dfe995c8cd8424b6130a0b502b1a99ae3e6a15f60586a1b707c6699922c1a86bd4c990a12451f02fb14ca81f56846205a54ccea22334c74a5143faf64730f0a686ba2b2c648853194507814181e7cd25c0f530afe1d320e9b081a54c166572336121b810dc41e54d26a1e374d251f355309298722e2d175f1c1273308ef743b82f8f40b53122a18fe5306448bcde585735303a7de2cd2293054b08a5ee0b0a297e22b2c9ee252d2961752f903c30e9303c041424a5e14b4a08028b8b424702478123e049003bd52c38200a2e2d192ed2df5d26230fc0c420fa742d40cd8475eac02942a803739081c86de03914bab9d2623e9d1f1eb36123de017d84e0e52d507d722d28a0fd4a28888cbfaf7fc10b8b696522ebc0f9ccd866667a2bfc165726f27330840145c5a1238123c091f02480206a896c12d0a53c0b0aa577040145c5a10589f3446e45c5d4ae06932cb980f9d040145c5a1238123c077a03b823b79a2588aff076da25fd1bf68dfe4380236e81b7e06e2073d0373c0e680e3608028221d186c857902d40562856582c38a534877aa27d529627d0a3e9da34a3eba17168c9745958d8c917540ca7065583e9d98e0362f1d0d94a047c7c19d119dc867a4675033bc19ec0da606d78363a4f849c110dcc8dba03808383c1c5c0e3e0727949d90c0c51f1186f0b7e078f21310a4d2526b4613821fc65dab439052302aa885dc1e5909b94902141e0506a4ab0d3706cf22f186ef314a51b7e087e06e7888782003496d151e041ca28b5239951b0afe1ff702db8151e39e542c451448587149480f0cd29a17168c9767d0a30fc0c440fa743d023d5908a047bc175105ec1119489ea428b022ec08b809376f9305ac28e9148d91dd60eee43bd144f876f411a91bf6b6581bfd523003c201e180f008f0a458710b9a8ff81f841f740f9a43e922c186488040145c5a325d66c232b923de112cc4e088fab4373237391b7406de03850386c0e420dc6071d01c881cbe058a1d0083cf909cc05112901228d8146e07a967f181039150e089f043382ca90ae4841a45e3032f8304c14c1a32e916a1a9d0b8b464bb47c10bac0bf702fe019500cac07cc4587147cd15fd453a6492061a45335198a8f622beca1a68b0e0f9d0b8b464bae585187e062105d301f391f4eb361195c8bab48f78270446e721b780e4404014261246bda3aa040e44a321091a7541005150e082f1655046a43b603da80f6c87b9047581df91ebc87b0458751c7824e39fca7d6146ac098484c168d901e650a2251be1d2a0f4685c5a7bb1095c06dc42ec236e8150c0c070373039989f6cd05c110f3a01436e236ed1b7406de06ed8376a84641ca90e588dba037101b980dc300a61694f1da08008abb42ad220e82a742d28977612fa699c053046a7233a80d89249699ec3eae0a68d8960a60b30706a7233a80d8927c60968050921c730f7c8a3e0cef035401b001b0c0daf1f2d34581fd7c1b051b0c8cea067781b100dac06d42247a7d06639c3259892e0652431a1167d19de0d6b06db816011836333e17148bef68b322f2c0d788ccf46778db7836b236b919d4067606cb035dc17148bef62a782f381914858c165d0c96433a233b90cf4ba390675033bc19ec06d006d3036bc1b1c1f411b23819191916bafd032e0c56864bb45210ca806561ee7b5038284c7b6a8a1214247f10e58686c0156a19de06bc165f04e4a2573faf4a270da65ce186d48200a11a91716848e048f0247c0920081a2896a12f91bf68dfe46dd036fc0de20dcf02c134eea2e50ecaa6ed8ede82352325d72c2850e050f03ad81dac07ac03d91438915960582288e9434c3bf412d0a1fc511207adafebc48f689bb04dd01e250f228c27644f0aab28813317ca1ec8cef22cfb123d18cc0c6b031b01ec51e8cd0f0445f02819287438be0f60b83f4433b810830316b8833a233b90cf48cea0677833d80d820da6a1df0d86452d046a44539383d119488fe207905a6817b0daf06c707d067c3c36f80de87c0698e6e8a61bf6940274230582698b04004234a102008e54372142c0e97076b01eb00f6407b4a1814ddb1d37077603ec81f709b623e6a0eec07dc25cc0f9a84e3cfa182352325d72c28a1b028702878143e0ed603d601ed00f7008ea0475832a8195c4f56463f8337ca17c0f5e67aacddb8565942d10b3805a102cf02cfc1eb687b143d822c2e5db4100517168c7f02c1140a10db88dbb4370a36e80dbc06e203730376c1bec0dfb070b01c501c5e071c0725839980e6c0dda06fd01c201c7e0728039614110a0800f5b426121305a0d08b1628461420d178e0419281e05d885c5b2a340938045025cfa176111948b4a1d2a846185c5a1e65a0f00f46425701761180e06194443a2bbc0b582b7a1716c92e2836017610bdc095a030ca1e450c0c0789426e13e1a7cac301c0c3285ac17a74fb685bf01ec116d4402727d70221d0888b1fb043d9416c9f6c8ada0577861985c5a2df8951a049c07a32259d0c6205f002f705af109e88ada0447815e90b6c05be42e222cac2a66927c053b0312c16b64576141e050603ccb2a347a342e2da05e8a7f281c85d884a3217b80c0c186617168b7e0260a17c00bdc0562430ca16980ad405be0af50b8b42b034000098484c143cca17c099f53f841eb6cff10b03140899f72e80608028799680201039a01a86fe46ff237fd0e0086de06df81b800dc40dd606e78377c1c6c08875d0d81088114c232a08028b8b42612130574aa084602ec2221d6fec7bc20a80086728002dfd82224325974360ac643d821698189c07b160452e7a119de06c1436a033a8191486d69f4d04014507814180f328f464afa0e8051bf686fe46dd01b781c360e1727572256c117614062c0c4fcc2014a1b991b9e8dba06df8383c1bfc31fb1d00813090982927f03c8a1e653dd80789426e03d190a233eea08028a0f028301e651e8cba015cfd837f91b7e0dcf0443a111110ce040e442301088280ce99066913e82925d3ede1bfc8dbf9f4f34ce9f2b040146fb01c7015bc8adf43030301c082c251a1adcc0351adf0dfb46ff236e81b7e06dc06e7c029831a10c286270144419148c6e729b3a4372c13a6420690e9b1d33ce9908f7039dd59a401b050c8c8c8b46754f7782888c549650033484a9981b111b148d8b4675019d819de0d4e06bf836be7bb5122c323436991b4e86d44675019d819de068806bf01b581af606a806c3436b864b3272918d4430a189731ba7c6a14c21ab60da6055da2c68323411889e30859c27b02245c0e8c0eab076b81db01db40ee6077583bb90ef2077a27aa813922e653d4d142c0e97075b03b580f5807b203db21ee09eaa40e51eed0c7f02cf4be6a7a081f800ea4076103bb03dac0f8007d907dd13d080fc4cf444507133111677399a995a8b3a99c50c7f9d414f33463f81424141e050602d082cfc9c464a4543a881d800ee80f6703ec4ea1a66b138149a6844fc238211cb099a640e5076383e189e3e8b2b059d02cec9c8e87c8678f31cb914d43c8925914f1b995b07c8678d31c4899983ebe9c8a8b3a995b04004234b3c0d08140816046f811c01d560eb603b001d850ec40ec6278490394763c31fc0a124ddb43ab22bec138ed2669dde8e9f03b903b980f6407be03ec01f651f6c4cd6463f81424141e0506078323ce91e9c89c7252a934387c5410051716ce82457d82bfc9d328c7f02848283c0a0c3f88275033b15091c091e024801db01dd6077a076da3b290ed28ecf425f237ed0dfc8dfe661e236e80dbc0dbf02d401bc40df00e7a070b839b80e6847cc08028279d2a8c30de9d58840142352325d14360a1e07b501ee40efc879947a332a351bf686fe46ff236e80dbc0dbf036e0385c1b9e0887443d81039126e7a5a9d548f679ad74ea843bc3505a7518e1010c380ea703e14b6183a883dfc0fbd2e620fc0075203bb03bb81ed607b603e04b98a702934d09d1607e003f081d481ddc07b603e003ee80fc4ce6645070fe2266ed39a90ed80eeb03bd03bdd1db6be3d02d501392245410051716ce0d271a938149a684e5a45070282c9cccce6a4247024780920076c077581de810360ef7476daf8f41d9e876942d53edba38211cb081ca0f76733107e003f081d481ddc07b603e003ee80fc487c6479f216a87d3f1c0e9c9e07e003f081d481ddc07b603e003ee80fc487c65fc44ce1a72211c108e5845116072931f41eec47167f154e4507774ce2a71da1db01dd6077a077ba3b6d1d94be3d02d50271e24551c108e5840e52288a3dd8952c1f5218fe05090507814189bd24e1905ad1388c9bb6861c03bc81ee00fbc07e04785a3e391f4cce1a1e7f0eda03d603dfc0f8087c207bba3bf90f348f7a44e3ca95850b03b5c1ece0f6b47b783bed0f3087a247ad2271e52ac10010838116215564e0a4284ce02a702936051db407c060728f86848b81dd981ca3bda18fe0a0f028302d689be64d81448b83b580ee8077643bc01d911dbe8ece66f50768876d01eb01efe07c043e103de91dfc8f4743cd2271e5944245c1dac077403bb21de1ccc4325918dc0c8a44fba1892055c32590c8c8c8b43123a4b8200a2e2d9b024db14247024780e8c0eab03b603bac1ddc877a040d02e9c1db6cd8407652271c9b8a077042d402c3e21542c5812fc8dfb437f237f90e008dba036f036fc0dc40b0f073d038a81b9e0734071b040140a8c08874f818c36a6d701d480ec32ee2192ecd8e44e3936509b4e86580753cb98864bb36790cb207519731383f5c1c84120110eb85b4bb34d9647ada2d680f6085a805878e0fd2090e04276320e9a97310eb603b003b180eb88b5a254b0ebba6c1b36189b104d84475b01d81ccc43a5c0ea2e6621d4e0ec625c44c7b83c201e19fd8411a515564d744238811c80e8c0e9703a881d491d4c0ea7228f90214747534d59a804d414284817d89ad48a1607b383dad1edee66208008b8a464b3350918740c3e064f81d88171e0b960b4da2d6830e20da646d3a36a91b568cea033b019e419ec06740683034781a7e0d5f06878febc2d240abb455d22d7c0a74081742260108045fe84bc4295026ed029c60e2283d34e669ec3b5c1dcc077989dd07e003b083dac0fb313fe99ac4cd3207281eea28fd347a698c3b5c1ed6c0e50f754d2543b603bac1ddc877a077ba3b297c7a09c7224522d680b521dc29a460b5a99c54704207291cb098fa0f7672c30c7f268c23aac1d6c076020448761a689a3b5c1dcc0779267f4c7ba68701f801ed607b603eccb98a67e3342d1ecf341e9a104cfe43ef4cfd83ec4d01a67e9340499fc8a1607b79021477dc1ec81f6c40851e0d4c24970f061c810f4cf5430e01ee00fbc07d651772118a488c325d99e0865907b381f625cc4fe2099d88f6f07db4c77a675060e263dc2859cb0c1f800fc20fba03f131c0d0b520b5a0fa5283e0fa505aa2381ac5850b0842de15f60aff085b9144562c205aa8e070c7f973140e51f6f07de1ccc07e0a0728fc683ee23eedccc503947df4337e63dc1f841f7523ca08c448f242ce016980f90c51f457f8296a4f641f841f56cc9b448b01420995e470345350c5851cf4873e473fa36e81b7e06e20373036f80de84cb01f86c5118215395882ce02d2e28fc11889942876c077583bb90ef40771477baf8f41d9489c705a7448aa64c81f840f6c0fba03f123ead169d23ca8ffcc58608d48c975fc4132311436050e07b501ee41eec87b143bf2339c169cff6299108faa47dfa2d3a469d32181f8ee58619ce0b8b464bae661187e062007d72323d169c4b4281ca09c71e1d0c7f25f3131dc1ddd2ee217168c97427212f7e6394584464b530ed161f31b61c5eba950e3306246ca94c5625cc21ec50b4c12ce4717a1c651b740dbf036e0373caf34377d0dc0071a259d0c9643452345d19de0cf622cfae25d891e86d92c1f040145c5a1238123c091f024801db00ef4081a03b8a169898780eca42849172922dc868a468ba33bc19ec0d8b22cfae25d0db20c662284c532825a442a8200a2e2d984c848e048f01db00ee28edb457f930841d9484be46fda37fd1b7406e003788377c984e0b5a0ee10b4a81c70c9765d64c20857f92fa24a442d2a602c14264f65300c9730846a464ba286c143c0f5b43d8a2bfc81b4153f0b0a82d680efcb34803d822d28980a0f46428311e6c0c8c8799462301140973e9c1109e9493e49f0935782352325d14b4116e434421a2919d40cef06d30362c9730850e050f03d6d0f628aff24f6124b86690077e47a32d2d0191688be03cca319873f6281a122c39ab7fed059c02d082d18167e0b8b464bb2f75175c0659973105c00200a2e2d9772848e048f0247c0920076c077721de81034077143b823b6d977a0eca428482c1c09c845ff25e083b3d8cbc0769445f114c518cd1c0208a0374b65cfa28adb684271c12fcba6f42271252a5db81eda5cc413925d744db426008e2f438d236e80dc006dc06efc0a0864bb2ea90cb12e620a851c627f38b99843d821ec5161e4b9e1d9104c011c5e8dba036e40a08228046886eda377d1b7406e0039501c69d874118896c28fba65c903ea97b9f232e0b3c4b8707c5b2e3115f63dcf450f4b8803c22271c161e8a1e0a13272615fe494864e182d68970239ab96ef0a5a08b721a210d148cea0677836981b1649a819a40c8b9cf2a55692a7e161524f9a33bc0d8286c259a4014181a140d6f035e033a80cec058803588359c960e056424d412cf0643d284114b4050905078141895f48aff02d0925212a7e39ab0b0a8fe2066904b2b03f092cb5938639e54aad2558c19de06c14361234281ade06bc0675019d80d620d6725850159093500c87659e22d682c44100108d28b8a65972107008b08481040ba2cb9103e041202a5015a10bb81742241e16621f568b5a92254b2305ad12c99cb0d2ad916952a021f5c8fa745a5475b9cf2a558c19de0d6f035e0e5851eac87a05d4b82d6808d4858807d3a11401194845c258321b711b7c8dba06df838581bcc2c4d2f61078673310a8f2583b03902ad526a1175c100108028b8a4453822ec081c881e040ba20e80ab48599429c9dbca53c22cac9528bf88257781e181dfe8b0f803f0c964329218d1cd9c100517168c97655ca30fc0c440ba6065383e3d1eac87a0656002c3c2bd84acd46fda1bf91bfc8dff46dd01b781b7e06e0036e01bc41c2e0e5f06e78377c818888874222214d020807c0a663084c2436e21264126e0dba037301c501c5e395b0443a15183e0618660b5004501d378cc610db88dba06ed935e9f8603cd90f488401423522df82be8490a49ab837ed0dfc8dfe46ffa36e80dbc0dbf037001b700de2070a073d0385c1c4c0e4a1d768eced16ac845004652117011760476420721458126eebee0b5050fe0b50fe1a0fc207c6478523cf90f52bf88254381005098284c2653ca256c126e400a1bf68dfe46dd036fc0db806f106e7bf0d9e44929e51bf68dff46dd01b801bbf070a7eb62e2e94d607e107d5a1f191e148f3e43d4a22f80b4c14561cbe85084138ce80694c28fae47c7a1e191eac88be02d30271c28ac142166313f882524329600f888f3645ad123d41f0eb97d74e74a4b03ce21e992be8490a46fda37f91b740dbf036e039e80e683aed244905a60a2b0e5f6454c1e091dfe85a691c7059c02cf02cfc947087e147d721e191eac87a047d3a5158138e145c24874a126513928b994664a310f05136d2518250a247341e7174e64cb21f5687d2478523cf928ac397d0a2e3a018200a14c814ce04e407d5a1f491e7c87a94a140517089668450045f0376d75ca0dba02b0a386c2bd285421d73040e83e33021477fd25489404859c02d08167826588fab47d701f118e0204e408ed84a6c21704c5693d68aab057f927b07f1049ee64e1927cd22dc86884345233a819de0da606c5c9f18a9f8585466900c8b5d81864687d5a3eb9cb0d233206d526f093d047021f570b5a24e39270c939249dd0b0a8e79519de0d6f035e0365e4e9445b90d1086894345233a80cec0cef06cb036981aee0d6f02c4126a017148c8b64e502fbd179c120f165d3b0b1715495a08b7495c857d8e6600f8c9e1f0fa506d6436ca33a819ec06c1068b845b8aad41f851f5c8f8f64c301e19138e499324d3858542ab486c1467501b5816b40b8a64d40322d19148bb605af3b089b5d0c968244845b90d12868a4587819d819de0d7706b782d681f4e858802d404a6c0ac48a8e24caa18d0906c1665114f22aa15f63a97195c813098f28840142d4011a1105e044e1be80df1c58b0f4fe7b9a0b0f24ad045b8752e497f42d4479482342223c16b40fa749af01140113e497247ab21e81700089bb0288c72b89af01140089c089f07ab21e8118dc315262cfb16781b4e8cef033b034b80d3406a8069f8e9e581700dba078f21b99be7489c43e8312820d148d174677833d81b16389762cfa1b65d81c2e2d192e8b2b247592465187e0621031102e98928e1f8615ff241e7b9a491c07c7a2bfc920ec922649fa2d2a3ca524f63ca422f8467c51708140c75b437721b781c5407222497045b88f3607a062c2a24dc08a00a8a0b29068843452345d19d40cef067b036981b1606d919a4019198a12322e0f0cc5104427810a40912048a201d05a60587920ee468523e515560aff2488214b822dcc3df921f07d245a548f2a06d02d687f1048f245a50e5843e942e2d235ebf590985490308b70e9752a7ecd22171486884345233a819de0d5b06770362c2a983348736148f464792169809c81f1a0b4ce94291d885a60a2b050a072fa3e25241d91ffa464ce5843e3416700b420b3f0a2b050a24714139072c292ce1f1f0b078e2f3e25241d8e5f48ffc48d843f0af7341f1e8fa74587c7afa464a3ee97b9e48b1246587cc87dfa2d6827561f46110eba97043d821fa385414ba1f05132816b41f4691848f6b4272122c40f5cc4ca05ad0f5fa45da1f8109c848b107cda2d6889943e9a9172b9980fb348b243ee2139091620f97626502d683e84e662451c1005161c0444641c91ef010ce409c119f3a97119f48a40261213051e5e88be8f0547c63deb075203b081dd80f80483d44db829a80a640a671fc422718137c04e1079523c6d9124398a0fc50cdf028492169139e051102491221d0b420b3f03e331e883e9411a5192cc830243801f49189c3897467781a280d500daf201624cf40a3c0a3b03d4a194911ce88be065b023b8119e90b4759b44b346eda36e80e140e1b02731218065d6485e43d4a36a9117c1454433c8251c1a5425da0bec47a20f8d31520645a1ea518cce5ce17148f3e63e381f190bec05a121c730f7c19de116e035401b001b0c0daf228f8f9697f5e884f033d2e8e46c8e0cf603e9293281b1c045002e826074129625da9036c7c7906506e649083c74836e250851b74045e045d01b981bb71c2a0f8cc2e38ff90489052f8293c14b4116e434421a250d148d174675019d819de0cf606d301a881b1606d9240e0fe2090323c2a741c07e258b0b98a8200a2e29171684b423ff81f896968b3480b57a13050f8c894723c431ee81f34c50b04fda322981c488a70313020d8284205d0420722f289a5cc585cc8439e925f4454619be05a123dc83e698fdec7c623fa1036a3f8429680a5c116e61ef8e80478543cf9141e47e748b721a2969688cef06c5b348905e858548f1cc7b563cd8cd20896692fc088081ea519168ddb4377222f818cc0dba036f01c281c360deb027311c88503411a1119e889b044f01179f1cc11a9192e853105170145976bc161094041b7128428dba022f022e81bb6116208d10586053f0fd605634376d465c377a0b0c4b32160cf1da1b4cba6a0da905f68e2b47ac457d82bfc8f5c87e15d068f8f8a2e3b3e9cb08de503e351d648f308b5a23cd91e84733007c643e9250a023b6058425c107e147d3a3e3d28b812fc1e3a15e682d0882f466911d0a8f0014561cbe91e4d16b43e9e8f10478e45ad01e052bf23d2e0f8c87d242d083138417a1615733d4781078521ea5117c16af4260a5084f7642c3cb06d1d6c8eee9408078521ea523b616af4abd25170f764e5840f8c8f0a478da1ea50b420511045f082f42c2a135e59a40376d0c8c8c8b46dd03198735e870a070d90dbd19d404e604ab83538140c8f2a451b353683f0aecf07ab42d688eaa87e162650fa7a3a911ccc73301f1a73300f1b42c201f4913760511024911d058e5647450795221fc7072221e09480a3709dd09768b0ab15283d4a22f8284208cf46eda37791b740dbf656908ba043f02de8110e8488502a06e6866f817d80b4245105a5a116e8284828383d0d03947dfc32593e82a01d46c5a28e819de0daf6d730c97433439c882352325d0a620a660291014847594065a423b22d9dcce4227c2ca4ed0224d42c3e3864e8e47f5f00fa0b431c2e167407d445838476c25363b40262b2c4c769104e48b9504014235211a10888882b047b37c9a0728fc789d8c36a9c2022c3c3e251a188d6a8c4a031311bdd146c0501470db185438742e298dc886d646d7a33a819de0d2606a70362c0a6085d042880275812ec894b03b324cdc0a40438514d70c96432931b7c0ecc8c278d210b8a6368014c127740d4e467501a581a6c06c402e82252c18340976426a212484c342e290a2409d62363025d91a4c8cea03620ea411834174208d28b8a44a5825280ba08d8a46c5a19d819de0684068d036d80d14045a0473a2dd8377a333e08d28c9662e7a191119de0da646d3a36a90d14069c0354036bc1b6e0cea033b019e40ce80d3a0362034181a7e0d2a04e591a300a608a2602890194911ce95700667a305c8d2007665d43ae4f9287211320a400501426c250cc70f428d81496050144eda386d111e55063e828c8603622362d0d8c8cea0677819e41a7c0d4e0345036bc0d3c09cb204d83b2d8cd207664290014051c36870e46dd01b781ccc0e7b080290ddd181630de192cc66445258147823ea984208d2853042890239d11fc0a9e70754611231aa7d050d888d8a46c5a33a80cec0cef06a7034dc0d440db60345034b81b5e46194234a32598c8e065245131174500ec11a5192e8664051d100b00a608ecb42880144811ce8b760667a305c6c6a0c365d8ea399918165ad28c4cb65b451b812908c54053049dd0353912ec8cea0274c5ea82740275813eea58112ed45cf4322233bc1b4c868a069701a700d500daf067501a84161e365a03b3228dc751cc02c130d0dba036f0376c0de5038e192c86420635018d80c82460a22f0065285c521b591b5e8cea0677819f81a4c0d3e06770362c8bcd17a6192e89bb04dd03b2d0ecc8b0f0818a44041b7e0dde2071a1bc50de48dba036f01c100e1045eb032d2302ca05c291cecac1a844fbc1a501b161f413c4d05d04495025d9094c04f80a1c885685c5228988baa8cef034a01a801b1605d044950ec3109f025da08d2868a0354014c10a3805b011cf0d8b036a07d0432243bdd7c7b122a8b900b0a8b830cdb066f8296c14bc0ef76291115e476dd160514cc05341f1ea40150a120e7a473da36e80dbc0ddb070b01c208b4c36605cc902b2c8a2087665c97a311813ce0ecf462701dc10b5043e708d109bb04dd03b2d0eccb63a4617363585a5110186c5c499836b236bd19d40cef06d30362e24c4312c0b184592467781af07337123e08d28b8a4345036dc73ca88e7451f0333d0c180ae702e822cb9749c362a08a009ea470b30e2870bd14ac1db6b66045658d9680ecc89ba22bc216aa24543bdd0a12392f4623032598a968b5a03b8216a08a5c40dc0767a18981894454f22aca33a81a9c0da60645a7d05186c8c3746c5a184819de43eb06d783b2d0ca4851e80590b8a464b21b100dac3b0542e8219490bd0051e05b7980185c52325918d606343a0f0771454f016988a760770462703b3d7a8234d6064ba4b3928240718432d21b78145c581e81b80c36496730ff90e348dba037001bc41bbf038e0ed288be0503a5118467cdd2d81428450870d0aab228fb66082352376d1bbc8dba06df81bc41b9ed3760a500a5721c5bab9a2882336c19be4519476da2bfe277513f08a228aff206d21d800ec28ec745ad4078a25187c6a283a2bfc0f8c8edb07adbcc4864b231a9b5cc2e298944325a89f644fd2280313b881b4c4ff62790752a25907c6a277113f206d513e03b0d12303a943a5c1d6c40da1eb744b26277113c881ca448c0763c0da8284817d82ab204e489d907460755c0da8200211a589a68857042d82d680e9cc4e322650e9e85c5255a889ac06464645a31ac760685d0436b214e40bb80cea06b30568864b236992ac01b5208008469606d2222c111c0b5a075db13240ebcba9789670b8a4ab5112e918d605d0429c815690b2c05c44360a361919d40cef036b0ec0dc4bc325919168da64675035d80dac155b0b310b4a89490edb074d01d702a7e44a3428487d04894007c4427202d681f0eba501d4b85172050503943e4418d818d4ebfe2c2a383d4aad2322d0d82916a76071e653dd106d40fa08c8b836b236bd19d40cef06d30362c891e9f41650b0b8a46c58e8a5c4bd03943aa4ebbc645c2c28882c040145c5b11c1403c881a05d3811a9192ec3e622039034087408dbf06e58373c0e600734081081111186e8c16421c232f811ecff428882840145c5a325d273089170247024780e8c0eab076b83b681dcc0eea03bc82eac1db6c3e14595911301d94897e46fda37f91bfe8dba06df81b801cde0e7a039a039dc766a0c364324a335863f50f4c88928a5e88894444622322bfdb2f4fe99879f022a8884408c853f0aff885b443e733107d05028191c8200a2e2d122e048e048f01d181d560ed7076d03b981dd40779076da1dc18854c3d3220c9034076f42bf87f5d105e08d48eca44bf2e9bd1bf68dfe46ffa36e81b7e06e003788373c1bbe088742222233d11ec418e80628aff80bf3faf412b4411100f1104873210f5a871f0f5e08028b8b440d02e9c87ca0edb61f301dc516740770606e030d9186e861221f590ff91b740e7a1a62c3fb8373038bc77c0221e192e8721073d016280cb4862c0331019840c94873a5cc5a1b787a9207221e9fa1138593c325d18163941432d21139a6b50dfe1e6c2cec167c077161bf8770a1c7877188b721a210d148cea0677834981ab60cee06c5c3918f9c8f2fd16760b3e1f3f0a5a08b730f390d1497f87f5f052e622b0c97458790ec4158cc3bd02a330380873a0c374324a30280adc063a022221969225a1b9a08d48714471521c591b7406de0370039e81b9c06ee039d0375e1d1c11a91c5e8718438ca1c691b7406de06df81b801cf40dd606e78377c1cee142e022230624234438ac0e320546158d0e76473ba36fc0dc00dcf039a01c680888bce8186f0afb057f8d31476f4febc808286160b490dfe19dc3faf546b3faf729713ec7f5f0dba036f01bc40ddd038e382211a20e228e2646dd036fc0de20dde81c711011cfaa1ce50e788dba037101bc40de1038e192e865a5d8c23098ed0429f80b02e92a09c10db209bce5aa0e140e1b02730a07893f04c19f1ab99da1af87d283952395d0e588dba06df81b880dcc0de60370bb3a82090817a0f110b9473200fab6170229380a54052c218c03c2986a008cf612610754868e1ea61bb68ddf4378236e80dc006e20395037fc0e790336080084684467a223c114e424c2127236e80db806ec03788383c1cde0e7a212a879580c92864a4a71043ec1e7c8c660623103350dfc8dfe436f036fc1bac0e0a06e78ece87f5c408a46778347c0d2406a006a31091913bc89fb426e0124409500f1b499c42f684dd826e81e368f2a617f01f1985dabfaf4427833ad19dcbfae433b033bc15f60afe0340834680d140daf0818a10f01b7e0dde0467a229d2914161020628dbf038c8395c1cec06494f34864a82352229911ee08f6133f3fd91717046a4230a121812142bea8062402e07cd22c1864723fae1fd32297a14fc2ce873143eae15f60aff1e3b0f9a9cc803ead167442c046eda37791bbe86f05e5d036e81b7e06e0037103cf90db806f10395039e81b9e0dff039e0ec700f528a0a20f7212d085888584830507c660178febc807ef00e08d088cf44478229c84063fae2045233bc19f40d1f034901a501a7606a006a30362c8554c24c078530a7c0f8c85843ccb429e46dd038bc0e72424e0324a19291e14c29f03e321610f34cfebe14741b700dd806f103808383c0e200e6f073d107080f52c279078530a29851a428b03e328b71fd34febc0f8c85843ccd064943252f3041e7cc2805fd781f190b081e695d6c87199cb5903000f8c8f1b42c2079a56fececda08008b8a425a109540c92864a5e60843ec29c40c66062303cf9141442464268028dc844641c004c5027ed1e3689470254012a40982881742e821bf914f4092e036f0277910548e0a0288010b84cf410051ceeb9cb4370020bc1bfe4247081d0dfb039cc0cd8200a1ca9238c8dba021239b4821204c18200a11a9192e8f2a5cb521bf91bfc86de06df839b81c4c422d020721185103c13f74523024280a2006600b2a227790c64898b02ec892f8200a20d80844042404db228d8148e09fb463f22f282554100108028b8a45c5a1340146e09fb44a3812a4095004c142e82205d1bfc85d9040f010441b7e05d8420724f191c4c0639045b814408b1c7998818c86494f34a38d90dc40700819b0afb0200a42dc832a07c6457f02bfc1f34a573195c89c1c466033611d9d819253cac07a9463303cf9141441ed20668f0a825a0ae957f5e8aae0675a33b90cec0cef06bb81a281b5eff8a136e0a671cc803ead167441a01fd70ffc081148cef06a30362c836afe22839c8ddb4378236e80dc40e7a039e3b1c85c5a233d83848dba06fd81ce40c92864a431e014000bb08bc6098106dc0378bb3b8324a192918cc0c46027e227ed139484a902540144469b84f1a836207c65fd787ce9cecc1610830408cf4453826f81e54a0460f3305bd43cca3b1c0324a1ea572dc0c66051b812904fdc2bec83363f8860600138478dd05000f8cc18202342233d0802c178420601088116e046a60c4236e80dcc06ea0f2921109791208f6114d046a4378811d911ec11825bfa844286eda377d0de08dba037001b880e54071a039e0fd720634100508d4c16146dd01b981bb604684467a79491cac8e57439621b781b7e06e206ed037980dc2040e5d9d820ac08c2890a08850401423521b700dd80e37071f01ca81cf4040e60632ee34209014e2087d8ec700c929e69438c21c690dbc06e0071d01c981bbe04684467a1060113404614bbb812181214057242110401423522bfc1f34bf884270826f87f5e8f1b4795219d119d68cee433c233a80cec0cef033c81a601a7c0d4e068d01a880d140d2e06d781a7824aa410420892376d0ddc8dde46dd01b781b7e06dc0378837ac1b9e040e44338110910fc0476444d14d782342233d111e08a72084a2838816e051102491627879f2272822c4845c207907a98200a103010f640f146dd01b980dd40ddb0221211a1119e886a04532229c117609cf03d4a272814164cda08d2846a43789039808ec88ee0473a9b5080580f3e42d62a018c8b84698673c0cf829c05888a2f846a834201a888f9c1cd169c88dbf045d3f9b8735ad8b4873ce6ac7f5f015e192e8702073d826280cb4851875ad06745d310cee9b17b4e99dfc9032e05dc13097f7a130617168c976060a30fc160e05aa1dc6864a9ee6bb27822e1162822508e79f883ca084c5bf0e84e509f7857db8408966a4005d0fd012c812c859c815b09bb064b2144480588492099e82779147409870329232dd090d02a9450c1ec21474194a17168c97604d230fc0c400f8f432422cec25a03eba14565b12080284684467a227c08bc103a141cecfe731e8b3b0f9c8e6287cfd01f009c80b8b464bb0235187e0620032c1010da36d0211cb0c33b919de0daf7fe70ec62042875683dc03c2d138ee58608d48c97450d814380f7207b043bf216a5fec481603e7840784f9c8edfa029901a91d2e0eb603d601ec80f700f5b60369015c1614bca67f5e8b0a1cd5af299cc6213901614405e4859a18701d4e0ec603e103ed88098b9ab7f5f23e80859a18701d4e07c207db096b16e14a0bd052f07ce9d2ec2bec809e8f5b457faf299cc622bfc2360bdcd4b590b8b464bb00b5187e0620032c0f734191e87395d4a8e76857d82bfdd24c2979d5cd00b880620b0a191c8feb87fe039d943622362d19d40cef036081a2914b42bfc0a70ffd67674feba15fc825609c900ae141ca4b67fd8859c805125cb080340217f3931c708030b8b464ba329819ae3fa7191f401e457dbfe483bf349982352325d73308a16050d814381d2e0eb6076b01eb00f6407b403dc0feb8801cc00a7f630b4e03d8affe40efc8a6b4388a1c491c4c8e2746dd01b781b7e06e0036e01ca81bee0dfe0735049fc74020b0a7fc304b411cd22979fd34e6f82004ffc0417a7cf624aae7960cb4a2540b350d5b49fe917d86b72e9886b7c60e07fbc8afb1ff203d6c3dca10b70af615fa857f8bca5a4cc82e82cd4e51061bcc8e40efceb627fb887b846313fda475b39989feabfbc82f10a8b89b6829ad265cff0626da3fc146df8373c0e68ff3a0c94bacf08d1040145c5a2c283c3a0887461b230dd10f6061102072176112740bbf73c70dfe073b046bd0984b96417173fa85fd60fee07f48fede1d2ee6627f403f9c5fd9a1ed1ccc4feb87f323faf03bf39989b2f84008677282edcedc2cf816740f5b1cc507c49fd23fa385e306329cf2a9825cf9c1eb08e54fe851d2ee57a7f3e8a1673313f9a43da08bd8c8e43d6dccc43778467cfe611dace6627330846a464ba286c0a1c0a1f03bf229ad7d0c871144dd036e80f228e0f63f70aab02c23f858272027187854476dd39cfdf41dee0f0e43f123dd81f7e0fc704e3bb1a9fab01f841ddc07b607dd03c297ee8b16142d516f584e301005171685aa102307994771a064a4324a79a50e30871a471b21b780dc006e206fb8377c0e0004684261220bc178c251a14fee7423cd21926098484c1424e39d08717a8cb838cc100517168ce71f9d21238123c076c077581de8174e0eca44e3825f90dfc8dfe46ffa1b781b7e06e0072f81cd01cee0c375d088325d182c8cbe02d5064a85c5a325d7e3a8bf702fe017480f088c2f44e3839991cce873446dd01b781b7e06dc06fb837f80e3204c242d5010050ac48ac64f4632b282af01500081c884615ef0b8b464bafc49187e0620032c02e98194e078644e38ecc9a36c1390403c85aa7d03143b140f04b47e1505843e150b0f70810456102f040145c5af1e87dae848e048f012400ed80eeb077721de810360ecf477baf8f47dc80edb5f78216700b520b4e1b8501dc10ee28ede45873e6e9f31a296c141607695f6f8fb700ee28770459d0e8096e140afb7cc90aab02d50f66914163edb0ed33cc64298814c8f9bc1141c994139079ce3d551eb8bd8985c5a325d7c4cbeb5461f818800cb007e143d02339c7d9685aa795f0f8f5f610dc287b9a07ce45870f9904b58be6d7587059c059f02cec7cc6864847d3a3eb91416073c422803d590dc408be3e4d3e8703db03ee81e7cbe9e45350c5851cf4873e473fa36e81b7e06e206ed836f80de83e9f03e3242dd7d12b991059d8fab82d53c969f4e22aade4fc1f197d2c3e951b850f99045b8e81a7d12859c059f02cec7cc687d247d5a282c08a00c5e03d4a31e875a011a26e140b061f350ce77cf90f5b514301ec1167c0b0a7cd9046a464ba286c0a1c0f6a798f0b0a02352325d7cde8a1b028703da87ce00f5b51430f9b1167c1ec20b54f16e5d36e6627cc822dc740523255b853e6482b122b190aa049c21f3c84e405872524857f2f319d5c8a8d519de068a035401af80d800d8606d7be4f8234a32596e143e3802982289c0a2808e7432922dd87c6c17127c50be3d1f2301f840f6c0fba03f12f8bc275a1f4a19ce0f7607df83f1c7c543e3b43ea22cec266e3ebe1ddc8ce71def370a1f1c399d845d37c99b850f8d515f6f7e208d28c965135881e00b888cce49870b3e1b8503e69160c3df8452b0b3e1d9ca2959f0f83bdc79a81f8a1c2c8e1746dd01b780db806f131ef3d9d1f0c83cf90f3c0ecf03d039988234a2e2d192c8c975efba28d80a62053202982f77c144e05140473a194916ec3e0345d7818880fc2bc5f497b82cf87d3c10051716bddb424803bb925ee0770459f0dc28161405c4457f2b878234a2e2d192ebdd21ee6223f811ce8a2702982f77c7bb88baf061f81f8578be864a459d82cf80e788fae47d3a1b88117404503e4d0b8b464ba2eb9edbcf76872c2f00e08028b8b464b2247809203d7103b4a28e88facf7347b9e3a077b9d04e41f7504e4780704e40fc3046a45c5a325d7b848c3f032521ce573168dba028b31548200a2e2d7b74848e024803bac10363d557b130b8b464baf6c117ee05fc07dd2f17d0c308b3e1e5907349ed1029ad0a2c046a423b21bc51bcc86f446dd036fc0dc40739072b839fcf2b41c451c4c8dba06df839d9e60c1db00f6c934878c3040145c5af27d79aa848e048f0247c0920076c077581de810340ecf477ba3b6d19ce05aa7aa10c975eba21bc50de486f446dd01b780dc40ddb038881ce41bb40e7f0535a19250c94942e032d213c418ec046108cd046a423b21459eb4411707ad28e1b46dd0376c0e2207391ea90466822e050182352325d08ec889b04f3238591c2e8dba036f01bb01cf406ee039d050b808cc864943252118518b44f2a145c0c5a1cc5864a8535a13c432541390161e3d0a1ea08f50d7a923d0e7a7f046a44870242c110e88cf49b00dcf9e9b8f4e1e9fc226c0a2cdb4608d484764378a36e80dc806e6021c04449e8ebd0e847f0f47c0ed2bd2e451b81d99087c08874b1709af9e8da289c277405304ecf235391a9e8cea033b01a581a7406a1036201a641394f36e08b81447119f125e428b16478234a325d11ce86884675035380a60851009782e62c696c0664177e064a82352d39008ecbced186f046942940295c24aa93ba036b236b91b5e86d8436ca33a80cec0cef033c833d80d3006a2069d8362c3b4a8d2f068b8272879b607695e6f0239d11fc3ce779c906f146dd01b981c5e044442b70ac682988bc251136db4608d4aee91776a29ad11361df10e233cdc05af8ede9e6bbcd68f9c077c0305689873e4304502dd505ae0ee13cd107bb03efc1f8ee66219ce046a464baf3151436050e07b501ee41eb685aa0587bc5b863d3bb79e5e83e2dd4c41158242410d823f41ca81cf4795a1f0e8b3a0f8905aa1e598f2bde504376d0de08dba037101ca81cf4073c3cad0b07768f0dbf03e8a39d9d86c100508d48b8b464ba30fc0f40864a439ca1cf11b7406e2036e01bc40de0f1fa78f8233e161eee320fc20eee03db03ee81e7c87e243e3216a87914840142352c5851cf4873e473fa36e81b7e06e206ed836f80de8f1fa0b08811a0802846a43952395d0e588dba06df81b881bb60de603708233d08d0889b044f11cc84e7828380a22049278df2707138221b991b9e8dba06df81b71cccc11a9192ebc56450d814380ed80f6a03db21ee41eec8ce71e2f2eae4450c07b0459f0ece523dc3d6d0b540b0702720799814d69ec44a0207119dfe01f841ddc0fba03f12f0680f8cba281dbe816a8785a3c360b7a879983cca064943252ec703ca49e6943d4a36e80e3293bf1db581b700de20dbf079523e691b9e09be3e030afb0f9c816180fa4b99007cd2ee2d1f568b3a73773161473d21cf91cfe96f546dd036fc0dc40afb06ed836f80de8141f09d883ead0fa48b3a1dc5a4f25cf2ceae4546a8cef0345036181b5e3c0345350c5851cf4873e473fa42dd1b740dbf037102bec1bb60dbe037a0e6441f568b3b44d71f3903e922cf816b43a06457d82bf952a42e2d77f08bae05852e9b9dd0a1de81dee8ce71de28e8a076fa0edb42d502c1c09c83bdf1de5a31180c948e76473ba36fc0dc00dcf039a01c68110e8c3642bc85628234a3259277e3b6b076f252300ee0bb8b46932349d27748cea033b0147014740688036b034fc11cea6ee0ca5394d49eb833bc2c62097b5dc0982b85558eae4546a8cef0345034b80d3406a806c3036bc09c83ba642ff02c29ddb4eccdcba430dd1cce8e6a436f01b801c3e0e271dd4a167016760b3e03b8a445c3b84dc2855183b340b8921214819a261d09a039454c8f0b0a05c5a325d73308c3f031002e98194e0fc746738323d0e748e76436f036fc1cbe0734027208cc0182c30de0b54799a09c8807a080084ba4b18825ed305686281dc0a33bc0d401e34729b0d2e034d01aa074fa14c20a50125549dd01b591b5e86d84b18825ed19d40cef033c860ad0d300d3e069d834bc29649e3113970c9649df8ed751a4c8d2749dd233a80cec0a3a034b01b580d3209871cd68652820022e29732e84ba4b18812983056881742ed0217809948698434ca1a6919d406760677834e81a9e06a00a5b0530885b96cc85c5a325d17ee05fc07dfa339c2de230be2dea40160a2248ea25f83ada283f3a9726bd160908d50afb3e150afb057f02bfd360c1385d8ac4f3464bc2bf9896c5430324c1ce50e748e7646dd01b781b7e06dc03788397c1b9e0734061bae744110e84445d898c16839521cb11b7406e203709e098b590c378324a791c32541f21161ed266192e8e0f073d396c82222221d0802846a4433010d020a2103a161e4c0218bc192a0c4c276a19148bb619171de90c8d0b8a43620e6f01adc0588218f0b8a464b218d018d60652462385d085c52d29c64b429ad192e84f644f32317c2fd8273a14fc0abf4717a1c651b740dbf46570c9648f285c48802a39e90e7c8dba06df837ec1cae7bd60c7cba3a28b811db02342704408028b8b42a8815480bb0840e4318132d86ef236fd959cc8e40f08d3be08028df70705026791336841609450648437821b8839e4325d1cf4140a4c45046a4227011d90a420a6b4713236fcb59c2e2d192e8c3f031001f391f8e8fae467388cc0169c192208008b8a42940295c24aa93ba09f601b591b5e86d84675033bc0cf2068e06ad8362c546a394b0f9d025ed12f4ab3745c30ea790828092b10c00ab7820022e29102e849842100177855bc3e3dccc4376d1bbc8dba06df81b700de20dcf73fb15701b2a180e8234a28dc205484a40298214482d4451161714897b44bd224a97b5c11a914d68a2f023b21100635e26da17148bb70f90ae66825d411a508d486f1023b223f816be239e08a03a6f0f7aa765036e437fd0dc00ddf08d10d5b46af233a819de0d86749b1626055d21525d0641b111b168cea067781b040d140daf40f10b8a505e8e6ac41aa05c44ab9a33a81ab6833a12bc46be146e32eb4298280699a443e1d16941f120cec35de15fce7fe09c8e9120c68194a168e4a3215fcc8e6192c86464645a1890a20ce57d14cc05340802a591c0e7c8e7f46df81b881b7c06f473a30b8a464b219d119dc867a4675033bc19ec0da606d7836383e8206464645a312c0c48d152189617420ce8867849f6233a80cf20d26069f053190d3c52da08028562456321548938416a096041818133c87044705236e80dbc06dc039501bf893fc37ed738e37fa189c322a3e82d2d20b4c4b7208008b8a440ba1741669081e609c83bba3e7207d25d010e6407d5c45f5147c13093bea13060d1006d640f10b0a3e1516a713cf0e1b4387236e80dbc0dfb06dd9243864ba169087a410011714b9e21cf2a2aed15748cef02a502a5819dc0d8b40b705c445ad816b96e541a281b0c89b27396192a1ab68d5e4675033bc0d1089da0b8885b9739f0cee4803229b820022e2915768aba453b829d8102e8a970ba10b0e3e0304ae0bb105ba250d046943440428c9f9439dd0dc00dff09850cd714d70dba06df839e80e68d31619d40cef034401b581b0c81e20850084e102f0bce0ba10d26434a233a819de0688036b03619060437ec260c32590ca485b9300316490ba10626062536548300014504c7c19d119dc8cea067781b040d140daf4181046a4535a28bc14560476422e145499a406469a4d8530821a047e863595f68268898786ef141f8585384085c5225ed12f49e2644953972861384d885a7141f85a7398a9cc501f1116741f391f0f147b1ced398246eda1bc11b7406e20395039e80e78454e25a008cf422f044f422a2454e0e548e574396236e81b7e06e206ed837980dc2507e18f408be140d067a44a7033d81b1c174214160a0e1e5f1d950cb50a0e7297040145c5a13050984895a0256125783252192517be4a1e1614d266161c32446989395c45ad2b389143074e85c5a37ec1cbc4fba0b440b8a457f8dc29417a0a5e0f9d059dc41aa05d0429c96a0869d81a809e8c100117149f3a0a71825ed34c825ea10be985a171684c248f813e68587811a126c0408608008b8a464b2289809dc86524495012500ba0881744a583069174c31780c9492f313d5383d457d82bfc0afc383405ad0e25d19de068a069701a680d380d9f06d78e2713e828be605f501b111b1486c646c7261c419d40676033c833d81b4c0d5a034f01ae00cf40c8a42c4010051716b904424702478123e049007758dc307774e3d11ed407b643dc83d6d0f6084e402002e041707e881e04330205d0f12894a1c6584ba9c502139071de3840592495f08200211a517168c97461f818840c440f8f47d3a1fa51f9e8fff07ff01ff81ff60ffa03fe0e305103c0542040ba25280974b8cb04c303c7970248866021d0111111ce8dce42d40227c11dc06de25130469464b22d7816be06524473a98411994043a026309aa864b21f910fd48fd647eba1fb11fb48fdb47ef21fc171420f1e45af02b3c159c06524819818d013940fae454d03f2d168e0a9e03f921fa10fcc8fe747fb03fa90ff20fef0fed098b6fd707e107dd01f19712a1f4a0c8cb6901265025ed6d0025ea1b1606d4707738830200ae2280b5038391c2d810393e1485500378a4ff82b1415080b5038390563238bd1b7406dc569d046942352325914d40a67027083c6d6c6e8cef034501a681b5e05ac05af02d7c16b40acf05670194911ce87d248198199011fc0f3e42d40e1790a8404520563238bd0e308dba036f01bc41bd6120529ed04015c2a810390db886e146dd01b881c5e072c25870b8b464ba154010f605624717a1c611b7406de071b838f80e620e7a072f81d041594065a457ba4bad0c2c85d10c1504e4693305a81c1c84448b0a854fc3e82191a28d0158a0dcc8dcf46dd036fc0db877ea08008c965bb3a1008103c0429020881048103e37be1bfa27d0517cc096f0362236291b168cea033b033bc1b4c0681069b836781a5c0daf06452261870248877451d82d7809a88cca0ca509a75b9f09aa8200a3da80f6c87b907ada1ec109c805a81bea238bd0e328dba06df81b701b9e104f081d37eb03f083ee81e3687d24270895cc0b5012c35be721c651b7e373e0c8c8da646d3a585519d40676036201b206e5edcae6fba0fa703e883c5909c837ce437321ba51b7406e2036e039e81cd610054b8f05a80272095cc6fa00f1e078d078046fa8912e2bf5040142b124b110aa0400a0b5037c702222221d0868087b043f01005220a11aa080286e646e7a36e81b7e06dc038c815890aa0103a131637b60fa08dcad0c8c8bff06d3a53bc5df432590d888d8a46c5a54fd19d40676067782bec0d300da6069b836bc0c8c8c8a44b782d6816bc12ea05670194920660c6a0665018d009ac84391bb48de480f6c07c647d5a1f490b500a9e0a1405629bc423d6d0f328f4643d8a1ec10b5012ce42280410ca3c4ddf81f160f8f07c3a1f1109c8257305a5057b0220257ea09c80b8b464ba221d0dcc8dce4374a36e80dbc06e20395039e81bee0e6b0af8057e90c440ba603d023e9d0942dd2e0ed8373d1ddd04005bae87d040c8c8da64b0aa33a80ce80688034637528200236291b168d8e4a9fa19d819de0cf6068d01a280cf40817420e020dc08d28b7f05af84ba9628c16a008a004684377237790dbc0dbf06e50385c1b9e09e642222145821c4147830741001080404290208810481db6b72e0fa08dcad0c8c8da74b0aa19d80d900ace177d0b5a03b8216a1b9242e293e8205d043232252c1b5496bd12ed0c964362236291b168cea033b033bc1b4c0daf03232322912de36b9464b2147818d40634066501da50ee2b4c7445f04b3911fc51a26ce23709457fa14d876dada7d3e828be605f501b111b148d8b4363236392a7e98710675019d819de0679067b033dc1a9c06d006d3034dc1ab40d2e0359036bc0d3c067a02b2013906cb4076643f221fa91fac8fd743f623f696d9e896b1b6d22d78192c8652428f014c113acdaa2192c8c8a45af019490a3c0cca029821351098c261a08d09c1113cd0400464b23f29097487ee44a5012901fbe8817454d8272c0fe28fcb47f321fd16d540c8a45ad01dc16d700771431a02d7832942a78168e12ce43f321fa11c5e8feb47fb836e80ff40e3703fc02b281fdc3f3a6d4e0b5e05ad0c56864b231280ca4851e02982275c159e056610551d8d03b82da1909c8365a03b3216a06d2006464623018981d9e84500234270444f5410011b4c8daa4675019e40ce80d2a04bda25e912567c2e4994097b44bd2da000ecc89bf6cb5040045c52252c129405d043622363919d40cf60368036980cf40646440ba1250ac242e2922dc868843452139019d40cef0693036981b16365a0a5627d040ecc864644bd22eed7b5cd8ec76f4213cb69c26dc137609ba64390766443f89504bf6c36e81b7e06f106e7b4ee85c5232590d8806d668a90da6436a233a819de0688036b035ac1b0c0580452b06744677233a819de0d4e06bd036981b5e06464645a311c1896945609c8d8ca0a6810054b5b899b86c587d04ed2c2998200a949209b134e81b1784015a62c39ad69c886e2043f10849a7409c11200a86e94371039acaf84100517168c975a81a2ebc0c380c3f031001888195e077803e103eec174c0baa07e3ac9244e08b361195c81b991b9c8dcf46dd01b781b7e06f1037c01bf00e020e1b071f0393c1bd60df707050385c1c540e3a0393037780e3207241ac30d67d098284c2598c0251c092235d60a4a0186524f2879644c50305c083216b80207225191e3c883604ad85ec109b80f56451b811a911360476447f0b22d698e8cea033b035380d12116e66390401423522e2916fc05fe0617018181e3cb2ed03cb213706b42040e44b3a207810ce0937041781064140c87a0456fa15810a220a9e07d72d69008ec85be04770ceb516cc057c596883e9d08720c4e0645217980c6835aa4675033f80d308a7208d28688069b01b3811ce860e3055046a443f012182be4100510f6c54e1f1e84c25ac82181866300f1e59e7acd210d888d8b4675033bc1a9c068a08b733e68200ad3e9083220f942072477d163e05910b5d05ec04a34100508d48b7e1aaca122814ac0a5a0297045b90d10868a4675033bc19fc069806c58d5981f1eb3481a5a01e812f6089e7449b8226c08a0040e423b221ec116e330805ab08cf8200a13050984b5474248817f80c0c056a078f21581099485500f4684308200a11a96a7084c142612d51d15b4060602b502b5c65da056042a80103912ce882f0503211f8826410052928061944c502bac15de05760b77015810ad204190207225190848048831dd0f8f5a8d3535826e053082352130509849494030ca2bbc0aec350e1a94011d9091088b7022e09678200a11a916fc086a192d052356516847c05b3010301194846844b3a22f85ab418180984b318078f2cf3d669086c446c5a33a819de0d4e034533e58200a11a915ac0419192d0ca2c081c847642120488848b81dd1a4cc325d6a0034e80cb50b8b464ba2eb817ee05fc192486198200a11a915bc85704bfea21a810ce0476420725ad50b20477e64fed2e6110e925e2c9508ca427f04f4822808ca9a62a39e969ac8dba0373125e8235239991cd68dba037101bc40dd2125e08ed040045c5233b81b160817424b05d08235239e91cfe8dba037101b980de8164a110f0c9646d32cc1d65a28cea028f01b588fac1a041a6eb2263dce325e3df634bd46dd01b981ccc1f014a3512638378839e83e0296ce24c7349d03c30ae743c04552073d416d023b42e29192c868843452345d19d40cef067b036981b1606d90645a19191894d1564c9e2c6e085b83c39200a0a0f028301df158fa3bea66c0b49469330514051385b192b98c9242bf48e7a4b16b26a85c5a325d0c380c3f0310018840c440ea7076301de01ede07c207db03eec174c0baa0653832ac0f9c8f1e592488cc068e4346f5a3683f1d0a0c0a0f07ab2cff03d0411a914d68a06428b104c866d8337c191e3f1e68d80fc746738c8f99fd228d80a620a661a0d0cae466c227044373237390dd08dba036f01b800de20701070781c401c8e0e170713813100b84d14a0c4c0652463385d08200a11a9685e0f565a1c01e8113ce89370207220d810f6343903cb22929650804dc047f011d027ee32b144a38212c186c8b37060bb2c0825617ed82888c5490da88cef0354014c109b8079646138c36823522e290a420520023b21e5911dc04dc092181e810a2233071308014c11916864646a7231280c4c0cea195d85d08234a325966908c364362236291b168c170613833a80cec0cef03cb235381b6c068a06d78137022dc0530428a0289c0a2206524473a1e8116ec0ccf463503d596572336124870c9659e9acd210d888d8b4675033bc1a9c068a06d7845b867cc8510029a030d9184e0796426e09841581a14c24e08846a4373237391b7406de03788386c65da0e1703cb21370663804764477098410a2207a0444d97b099b12ce68657233610200a11a94e0886e646e721ba11b7406de037001bc40df006fc070d838b81c7c32ed06f5837dc1c4e07964535a1370185c11af59d381e81128c851102060219c105e33ad023b221f9972c23b808fcb2d105b301919189c3e9e08028937092187a30081c8f56443d828dc15ee8ad7147ea11a511fccc420a20053419c421458126e04f00200a11a966c22704420721b991b9e8dba06df81bc41bbc16b508ed07a059b089c110dcc8dce4374236e80dbc06e0070d8cbb41c3e0722071381e590a3484dc04770cdc865a2050218a90f568200a11a90f40851a447704fd411ee32d118a9019191eac8c4e04ad83e9d081c8a87165532b9098527060db90b8b464bac9bd0c380620031103a9c1d8c077807b781f081f6c0fbb05d302ea80f9c8f1e5924830dd19b60a66029a0339c668a3f1e171485f402f905d0823522e29657227044373237391b7406de036e01bc40df006fc070d837dc1c2e0e2a071d0130965da0796426e0cc450be805f202e821b111b168cea0677835380d14116e198c0cc7008ec88ee04350ca2d4c208937028887a08234a23f866288a2711cf0506050783d5924861e820a608a370b5b0f56998184c1998403eb918dc0c8b46d32cc1d19d40a2727e708bf224d06d45968a33bc09144a36128e0619460b8cbe910d4328b597ba24dc141e1e8208d48476443f32f284350ca2d126e07a04288b2e08235211d911fc32c90b5b09678613821fcb2a428dc62a4b14a036a245b819de4a3608d48967450321180090cba4e080288ee0435059640f2cb2d103232c548189c0f5647d3a256c16cc040e454385728234a36990da88cea067781a200d50116e221d0401441b0256c08480f564244228dc0a0c0b7a1645a3eb919d40c6e06d30c8b863381b5891f437ed1bfc8dba06df81b700de20dcf3e150419128d04014234a11a9146c088743732373d0dd08dba06df81b800db80dc70378837781c4e0476447f04fdc0a420f5642830ca34081c8426455383eb918dc0c8b46d321b5119d40cef034401aa022dc73560802882f1195046a44a325ec108f80451107c948d86358c8b82352325d0cd8090f149505f462a50b8b5939218180c0807ce1924895cc0bb096c84533014d0200a964764d53263443581f386492326446dd01b982694873e473fa36fc0dc40dbe037a1f0a873d134a99248c97c0f9c323b186f0c37429a052502ca218e2036e01c0413141f014b15099e9926a1b711b7c8dba06df81b980e080e062d8704014207212682d5c130a1ccc8e6b46dd01b880db87c360e548e574396236e81b7e06e20373037980dc27c0614cc053431bb04b41896a26dc14bc052c04dd826e86276321c1915ac8b164520789641907b66419079403c8b1fa86138c83108d48c97450d81438143e0f5e4435821fc0c0c04da5906899e8200a2e2d091c091e048f83bb91dbc8ecb43b3221ac10fe060606138133909b294400e090b8b464bac7e90bf80bfb07dd21f310f288f1a4435821fc56d08886453301b991b740e0f09b5087f2fd7040142352325d62c007e003f081dd81ed607c003ec83e691e368f2a4435821fc110c86e646e721ba11b7406de037001b700de206f8037e0383c1c7c072a073d01d101bd60e0a0715038e80e820e2718ca8c7190a620a460523811d90cb485b403040331d0ae4847e44cfa1648083283e60802846a45c5a325d63608c2b0615019690bb0851803040267d127c0bc605e381039198e857042da015d808ec88b7091131a4136d040142352325d145e0518023b219694bee8b7b130181090a73429ad08d48b8b464ba28bc0a300476432d297dd16f62d3a045b8336915f48bde12cd0b8b464ba29980a68316103f1217d862e409b644a38c5a00f52b17f025e21244133e86080607819690bb0866a02f80afa864b234991a548cea033c81b581b5406464645a31a80c6c06524623987185c5a325d0cd20c2a032d217610c10065e04cfa2f1c2b9410051716895f0258010390bb08c0f2eaf2880192f314343e723c790f2c886b0303021fc184e08864374a1b881cd618660de211da10962bde17148c9643232322d0c4c0c4a0635018d8e83c2e290d10868a4675033bc1b4c0d8b5f1f3141189f8f0f961a83c992bd810b706138401461b417e01dd407b403ee23eec1f2e878c4793a21ac5730887f0533014d02c8e221a5e62848a052f8293c14ac0a5a188a8c394624487b4188f87dc988f23a5c0ea484e46217311a1885a13900fc2c34e142c0eb6076b01ec860a6bca608008b8a448b81d181d560ed7076d03b981dd407795e850b8a58728c34d0c380ea7076301de01ede07c207db03eec0fc287ce48b7294700d10868a4675033bc1a4c0d5b06770362c546a1f3a078f225ed12f4886b0303012445662094704cfa17410a68094e04a5a58082fc01d440ec0077407b383dfc0fb007de174da45b90bec06884345233a819de0d2606c58c134a564c2e5618c84e4027081f800ea4076103bb03dac0f8007d903ee0bd1078dc10011714b0bb174e01f800ea4076103bb03dac0f8007d95e8507dc53278f97982d2139060ba85f618530c2bd60bc2f96184eab0d47cbcc2a9615015ec085b840158264c27560e6be5a1f2eb0765f050e9b52b9857b0216e2c6e08028be6157302c7d60990b8a464b2c1fd1a4c8d274695233a80cec0679034401a641b340daa18318191960e6300458430c1b022dc8c9b0bfba1770300c3e594ae615ec085b8b1b8200a2c7d5f31097b44bd2bf2460c6307318022c1b11f2c942a485b8b1b8200ab1f61d74af8b4af6042dc58dc1005163eb0329802245b90f5c8788485b8b1b809241005163e8798982f0c17c22dcac350f5d2c351f2d2c351d750f9e52178ae617a6c1d480ec2077607b581f640fb807e248b7217d80d108cea0693025ed5f9225ea08008b8a464b2bd350bec2fb8181922e68173605f905fb019400ca20ebf03c623d3d22dc86884345233a819de0d26034c033b812f4a028298f04004234a2e296008840a040b0222c088c08df023801d850ec40807075721d656020097b44bd2249c0948094e0757a1741184e06c446c5a186919d40cef02ff033f80d300d2e021812e686932349d19d40676034b01a8419fe04fc499b010c018d409873b77040045c52be585fae8d264693a34a91a568cea033b019e419ec06880356033fc0d320daa03580bf2c0c8c8c8b57f0845b91e9c8f17431b031b830e289271276017700ab884ca42a721008218411a517148c96450d01e210f4486360c38a249c0bb8263e12f6897a57e48bf2c5f9c116e47b701e213b3c1e8a0fb40f4e4ecf0f1787ab81ef88b741001171486884345233a819de0d5b06d30362c2d3606464645a2eec17ac05d0429b029b82ae4100108d28b8a42040102410ae085a0238811c80ea00752475303a3d0e94af9c04bda25e9124e04a404a7017410e9086c44613833a80c34869802ff1de88695276ed0cf20c6a49772f6a09182f7d820022e291234076a03b905279297045ba0c8c8c8b4313018d82e84100108d2888a022303ab90eb0849204bda4ecc27642e29192c85f905fb0ae703c641f800ea4076103bb03dac0f8007d903ee01f891e7c87a948b7217d82a0a8688424a033a81a4c25ee129617421714a5730af6042dc58dc2c7d091801f800ea4076103bb03dac0f8007d903ee01f891e7c916e42fb01a210d148cea0677834981b4c0d8b04bd2538d265c2bbc443c3c7d1f8c0ef607db81d501f0c07ba07df03b1c546a900622dd116e434421a291a2c8cea0677819e41a4c0d5b06770362c3e74097b44bd2acc40ba0a5a430972c4b4293014a4141605090284028385e48876c03db23dd919ce04e44bb1040145c5abb51091c091e024803bac1ddc877a076f23bdd1d9e87694673813905df6889b17848bba414d687114389236e80dbc2e8d470b831684f3c11a9192e853102908148808ec86f1437a236e80dc40e16073f8279d18b4196a08d48c975776a14c40a42052204f3238590e188dba06df81bc41cf4074255232ee90535a279925e41c4a08d48c974517014585dc005024280a31d808b8529208d48c974387238790dbc0dbf0379039ec0df40476432d221f969d42e2d192eae9b1750230fc0c40062205d302ea80fc287ce47e3a1e811eac8ce7027208cc00c90aea217568bae5113c08670bd8214c4145625755d57046a57582226c08c825e14373236e80de20e1b2c2717b044f5228ac250c37d94a3437de0802840c0433811110dcc8dba037e0386c0964140a1c2ca51a1c2f2e9707cf23e6909c80ce721670fba47dfa339c09c896ca590a8a6a02990299d74142aa857d410d8a6bc35dc0da406380b3504b10a09046a464ba1bc41cf42e8752f98476864ba39e80e88065a463b1916864ba1390137c04e103f001d480ec2077607b581f000fb207dc03f123cf90f528f2a478dab64d194c0cb6062d0b7fd085c08670435011045caeae5a422e0b964119486ee436f037dc1c2e0741027b21285181c05ac198f2e064228016b83e9411a916fc2e17422801f495c72116256f5811d9117608cf4378a1bc9169c0dba036f01d001c7e07280399016f85c7a856c057b215f10aa8185a198ea9aa456d0155057b411a517148b8b447f0117011ce86884345233a819de0cf7034c033b81b162e1c46dd01b981bb60740169ca1b850dc4072c02d60331d0bfc0c0e02652b4ec2ec410050db80dc70207220d96d24100508d2ae06447f0117011ce88ca43442376d19d40dba06bd01b701b8e040e441b0b6902d8c100508d4adeb023b223291bcc88bb222d0b8b56dea10e410f6087e08b10b7205bd608ca4453822f81f56adca02d60b7b054028dba14d521744ec8420796f4411a91bb6adcf0ddd046a56ae233a80b580cfe034c010c05bb42c78023b21bc51b740e16038e2dd4837b237b91b7e06e00386038ec09ec943102b9212440bfc132a1b7406de0378837ac58f011da08d2ac50192d046a4477011d90de28dba06ed838580e7208ca427a227fc647c100508d484424373237391b9e8dba036f036fc0db80dc70378837ac1bbc2c78023b223f808b808ca444f01140081c87d2441b016b808d288e74809a1a210d148926053b833a819de0d2606ad8362c3e74055c44bba2a38128e109a08d48c9756ada36e80db806f1037c01ca81cb60e7a03a2019690cc80c7616bf0b4e808ec886a044d811095ac6373a0802846a45c5a10e410f6087e02208b25022c4040e423b223b85acc88a716b2a37391b9e86de06df8385c1c740e5f073b0b22164e4b5904654b5850ddc86de06f594d7864b24c95598c05a9162b87d2962984698234a11a90dcc0ddb06f5038580e380e5e039c8b2d85a1c8cea068381a200d180d7603620b4f90872087b043f0458808ec88ca44770229c117c08e74f0f0fab969e2219c2214b4ad674c2f28970c11712fc410010802840e4221220d81176042e040ba2329124c088f0228020a914ee1f4a08028b8a45c5a325d18cc0c76031e031e80cb48fab473da1cf9534286de06df823f808b806f906df0395c0910840e42ec216d8106c05d9022c017410a94166a08028b8b464ba1a600d982ce9463b018f00cb4873e46df836f81cae05d842ec818b859dc044242170219c5342840e447f01170106c08ca422801f490b5c0b5b0809a18049764100510f6087e020724588996c11a9192eacd8032d239ed0dbc070e166e221ec10fc0441023b24588a6bc110910ce29a1422e2c8e82352b32910d40441023b2117016f60488437ca1be90dbc0dbf06dd83879649411a9598e298a08ed089b29af0469440f01109119484390453822f81f5685b80473a404d0d12894a054b019d819f6108608028b8b464ba1bc91bcc86f4436f036fc0dc4070e039703a281b7c0e57073f8196918ec2c8816490110910f6087e0207245881194ac9402b8215103d3085d844ff018500be2857819b50aef05770cda8200a219c081c88bb05032232913be323e0d000d36043b84d685c5a1825177e323e192eac4e03f123cf90f5290b716370a20058d28a2e0535a14844e0cb1da10d4089b2e17046a43788976d08ec8dce44350226c0b6849860e228e2746dd01b800dd0976e08d48c97432d214884e0a8dba03788976d0dd086e00713829ad0a2c0476443f011712fbc219c222421f8443c4a1916b6048449938652834401a300908239e16de05b824132c4c45ed051608ed0ce7485f040045c52ae950a6c0a6e05cf81d301d6e0eda07ab81eb00f7c0f7e07bf81f010f8207c202e401ef109c82bfe161a242e15cc41e2957882bf51616217d81f0c8ce709179f0a82ae2356d1abc86b04675033bc19ec0688069b01b580d500d2b092a825ed12f48947085c011a508d48c9656060221910d40476447f0239d144e0530451b059040f24851e23eb04694235210e410fe087e03c9211d911dc08e7451d814c1098c09ab460ba5ad82ff018180f14abc7421c821fc10fc079255f721bc50de88dba0371039981cfe10053dd5046a423b223b857882be742fb0993c7c3411a5192c855c46ada35791abe86b04675033bc0cf20cf60344034d80dac06a806d5034ac11ce925504bda28ec0a6085140263019491356866406650992d19160f864673ab5395d30af00110c86e646dd039e8200a96fe08d4842e0435011d911fc0469532783e1919be05f60e74815711ab686ae46afa33a80cec0679034401a640da20daa0473a40cc0c8c85b018ad15bb0de32b8742fc03ba80f6807dc47dd83e5d09c810b856e90f3b49fc88485320e25ee0c0c086b107e221fc10fc1eea4235239991cce8dba036f01bc40e020e0a023b22628145e267a08d28c9655b8a2398142c0a170286028681d2c075a03b503b5c1ece0f6b47b703dbc11b40c9b102207ae92df848bc4b787c2a56ca8eab075b01d800ec28ec6075d2139021708bda0c0c086b0b67861a95962336c0a500a5715ad23b980f6407d803eca3ed845ec3e5a3dc42b4d430e01de40f7007de118187e08308830d9245e0e6646dd01bc4f8544955277413ec036b236bd0db08cea0677819e40d1c0d5b06c587ce812f6897a559ba1d181d2e075103a923a9c45ec3a6e17149da515978acc40ba0a5a4093104004cf58b8a8200253b90928612e0802846a45c5aa951122e048e048f812400e8c076c077303bac1ddc877903bd0206810360ba705d583b7909c82a7f46738abf81d9686060435813390e088e0a4707236e80dbc06e20378839e81b9c0e67038f05885110c861a443f02bbc08ec85b40ae30469551aa33bc0d140d1b069701a680d5006be06d78aafd162c2aef0767a14453784ab611b740e160234a11a9192c8c9742d702d6c11ce8652447f09b500cc8053042880279d13cc8c5a032d239fd0dc406f4207904694378839e80b5c2ad04473a14404da814c208d2846a464b2325d0b5c0b5b15332239d0ca48a8b447f019901c568476432d236fc0e8498060ee085ac155403b3d18bc05a90228027a91c2c8e17470d236e80dbc06e2037881c841cf406ee07230aa9508cc8b27459b058a82888124854e614c208d48c97462f016a408a009ea470ba1c310dbc0dbf037701c480e74074202332192155200a6b49fb8335c4c0411da0a620a2e028b0526953f411a5192c8ecf4288814c1146c0cce0483829ad0ca488e7465b023b828d4944c77bc11a9192e86f10717038f81cf4047645550196910fc061215f50c965536816c54c2c0cba04c3a1218234a32590b6004790329226390a3c261e08d2846a464b2325d0b5805ae05ad8239d0ca488fe0332011d90cb4886a0605098050ae494791d0d26c103f001f840ea4077603db01f641f740f9a54c4a29a80a640a6704df013841e548f1b532383cf9546a8cef03450a8dc0fa4a83f0ed72a0f94a0293a6263e192253188c7f54670d8b0f9d1da594f3076b93b4a9ddf06932349d1a568cef0675019d819ec0d1b034e019d00d88067c03580a7dd0bb20a7604938157108008469464b216b00b5c0b5b0473a194911fc066415078205d0874083f4a450c97440f0a6840cb48c5a1500a36e80dcc1d904447845891054887b021704428200a11a90db806f10207211d910f6086a044d8639c2214100108d28b8a464b2174116fe05ae05ad8252c11ce8652536a0306809ac9801421d017a93ecc100508d28c96464ba2fac155e1f3a4362236291b1686c646c7233a80cec0cef033c833d80d040d0b0693035380d7206d0068d036bc0d70067a0a70016b00b5c0b5b0473a19490c5408fe03320a649103c0926025d2251c094807a954d08196918b429b1431e0323d0e728dba036e04c84b4142e2d53548dba037881ca84dce8c0e0bb1046a45c5a1d00198e8c0e02ec276411cae889b294504014235239e90e7c8e7f46dd036fc0dc406e606df01bd0081c8476443d821a822141001102e9873421d0162508ac948a0fc485f650fd087e08850400544822f285130a92c45f5817d8155e05560f9d21f890d888d8a46c5a363919d406760677833d819ee0cfe069301a601a8e0d4e0366034681aee068a06d7819e846602573128e042dc50fa20f107d5aa4e8102ea94e4234a3259192e8b7f02d702d6c11ce843003292180408ac10330332016691e7c865a463303168647c100108d28c96464ba3c6d10d605ae05ad8239d0ca4a6d4022b019900a60a522432d2144010760608138a04ba840f0a4b808d285ae05ad8239d086226d40298228a9092808961055290708d305110a6104004234aa1f951848a7614488a3184a3810b71473a34991a4e86944695a33a80cec0cef067b019d00d10068c06b701b580cf80cff068301ae80d900d9a035401ac00ab8a8ef147d0205d51ee881e02d6016b811ce88fe136a014c10a200511079f29c18080286dc12ec98ed8200220fc083c948a0800881745ad818080b5c0bbe421881638415410011714892a049582eec30e68817454b058982002325d12f4897b4a718251c0922092b049383cf91e368a2b04358267d0c10065a433201850519408174253025280f528f2a4291021fc14d689b64a200711864b233b919de0daf2185185504bda967012569662171485d043622362d1b1ca51c0675033bc19ec10b70693036bc0cf4097a44bda251c092227ca020023c6d10d628a044e787898092807a9440ba18f012940f2a443f81480110c962d2c690f3e464b2325d1e36886b05158267d0c10a12e0fa4a83f144a093a541f4a0f90800a50e1715287a192f0c97543baa21050f80b8b464ba95cc216e05d842ec893a451001f8a192ea87d085b8a1f90ce406700cb528290fc50c9742fb01f890ce40670085b865a85c5aa0f55092a84145c5a3259192e898b142aa17d83e7487e246c5a33bc1b5e233012b981761216e0bbf06070323d0cb48cd6066b8199018ec065243d4a14504be40f2a443f85955382c2e2d192c8c974ed2a33bc1b5e2573085b81761181c065a433210c285c5a1f494ae605d842ec87ce4507e24e90fc50f1b4607a57482fb07ce43f142e2d504607e242fb0a0a449d285d9128089a600bb0897b4a7183c6d0e548491079f221ac14560dba0382099f8d812262c30d227750d9e26184cb0411a917168c7f138988cc0216e257302ec217644ed6a7bc079f218b84a3827be078da769519de068a068d81a980d500daf13e529c151b7406dc037881c284bb68dce437421b780dc00e17071389f5d1a4c8d2b4675033d80ce80d3a035081ac0139427e113f7829ad09ec89e7444d96d48235214c40a2c0a2e023b221f84bee88a7022e022e80f528fab44a7031bc4fd410010802893f1078810391f56883602a50205d14ee1572192e9dae0ecf03ca90f5285200535a1440145c0530432d29b500cc828fe171485d043622362919d40676069301a4412f49dae0ecf094d84ab421ac14569c5608008b8a44e789dd41e36886b13cc0174129dc06c446c52362d1b1c8cea033b033bc19ec0d2606a7034680d14067a04bd225ed09220494040ba25281e54887f0443237390dbc0e0a1378a14404cfc638808d486f112eda37390dbc0e0a071d09e0c12f4897b44a38252c129c0491079521ea5133e85200a2a228bc82642e2d1a4c86944675033bc0d10068c036b01aa04de2851004cfa2f1c0b5815ca08d285110ed2a124819de097b43450346c1b5e26ef277507d242d48316c0c908c66139703cf94eac0f1b4ed2a9c8d4e568cef067501b001b3e0daf06b7035d80d9205884e8f086b13a8a227c0888962d4e59040153a4236e80db806f112eda10391b9e936023bf06e64bc30c974288876950924163146778349d277486a8033b01b444e648cb6032d231d80c7407a947d5a25380a942540165d0c964329218a414744f5e08a01d940af5a5db85c5234981aac0d5b04bd225ed17ae09262c490b8a42e821b111b148cea033b034981aac0d5b0348825e93b5c1d9e12460956824f099f8248899f8f9d21b111b148d8b4675019d819de0d4e068d01a281b5e27024378a36e80dcc04444433a5e185c5a3259192e9f39137601f49216e05d85378a14400b580b5b0329219900cb48c5713290cc78234a14c14da8489a08940c4f13bd072a4396236e80dc406e64ad70469423522e2d11ce88fe023b221a84da805304288014444da20f3e42ec2226c0e5485ac06dd037a823f411a5090004824a450c96464ba14400a220514079f219491136062e0332019690b580cc7423f23a1d0dc437be0800846953282102010ae085a023903a5c0ea20ea60753820181d3684e4132781d510bec1d8d03a7242e01714a69542ff01818180e0e8f534ba2f284d3005d04c3881b1112f68cea024901a600da00da60264a19190a28315a4a02773e17169ef30bb1268703a42309c10fe061a4733239ad1b7406e203748221910ce086b043516648268099f00e92a6694308818691ccc8e6b46dd01b880dd2976e4cf4a50129c70b8a464b2932812f4897b44a58174129dc06c446c5233a80cec0da603232275818941de40ca50b8a464b2273c4ca825fe42ec8932812f4897b44a5817410d888cea034701b401b4c04984323231590c9805143b9d0a2e0b5821d014a341d063070993a19ce8bda4ad48ce7027225eb85c5a325d180e0c0a29210469464b212480a2213bf130b223584c668beb0f9d21b110d8c8cea033c834f80d98261c434f01805196e4f4608d28c964ed2a76b94b768cef06932349d27ae869a0675019d8196e04ca469d034fc11de589e08d486f103850386c08ec84e62d6d0d26034c035380974a121426885308234a98403e741da54ed7233bd2e0c11a50d888d8b4675033bc1a9c068a221d0cef06c59f3a864ba19690c640639191f0b7b262d065a4605031680b68331e2dd0607a08d48c9745bf023ec198c2daa16f61222192e86f8073d0122116f6196a146e04a4029824ee812f48d4e4b141f3a92d9097604bce07ce21670b8b464ba42cd187e062011980c8f8200a11a924bc0887443d821f8882c1b700de27c0610f6103a0802846a464ba286c0a1c0f5e4535a1c451c4e8dba037001b700dd008874222221ec10ce103a209c8c364395243381b7406e63e15068a088693ba8374a1b881cd67baa3de41bc608d28c964ed2a777c19de0652434501aa00a3c735617168c9745fb817f00cb215ec0c350b8b464ba30fc0c4007ce47d3a8cc00b52192208008b8a46950357c12f4897b45eb810502ae42e2912f4897b42ef1f5a8200211a517148817433a233ad19dc8cea033b033bc1a160d2606ad835680d1408c74463225ed08f005de0473a15711156153a3dbe349a17168c974310018880f2c8f56443f814802c8285024303163a8290165982ec21ca91cae872c46dd036fc0dc406e606f301b84f854100117148c9652a4224681dde04040407017240b98149e477b234991a4e8d2a4695a17d83b1a0cea033b019e419ec06ac036b0355c1b5406b0029f019191916855c42a7218d00cb8194a495a251307cf23dd81f7e0fc7027225248add8e0f864b21930144c0530428e028dc16ee8c1f02a5031bc2f64100117148d2606ab0356c12f4894f041f020ec491885d046c52362d0cec0cef068d01a281b5e948a485e81420c042efa08d28c9645bf816b816b613fb11cf07044705236e80dbc06dc037883738f80c11a549e0325a08008b8a42fb0763449d2a4ec1280825ed12f48bbb0495819191b4c8daa4675019e40ce80d5f33d30469464b234991a4e86944695233a80cec0cef033c81b581af606a806d50191919168c470329219980a60847a0b630b8a42ef02ee8c33c2e294994097a526909381129e248c42e8258a06ab410011714a4c2040ba19d10cf48cea067b035581b4c0d8e029f0322d3094174217148d5b46afa33a80cf206c406d5060e42e8432591a549871433c865451b54065c0c8d090716ef0b8a525d025ed1a549871433c82f581b54322e08008b8a424a010500ab88bd702e821b1119d406d006d3019193b7a315a17148c96430e01ee00fbc0b8f05cb019381f8c8f9b4c38817d82d369d8d0272025ed12f48da646d3a36a909220cea033b019e40ce80696069b01b381aae0d5f03070923021709226080084020210162482002205d30168926024a026181e7e8a2b0c8aa5999146c0439043f826ac795c2e29192ca40a466d8339c14d4246b42e702e7818740c9e03b102e3c172c0fc64284a31b9233a17e00f680fbb485124271216091790f580f7f03e101ef1200a8b0e216f1838020022e2948ae8eaa0202017251ad4100108d28b8a51090913d100e08d711e98ec78234a325942bc0b0a02e2290bd0bec1d8d121ea7d554752a3b44675033bc08f405b0036b01aa0911c1001171485f60ec6888584780881746ada1ac119d40cf60362034ac286a17421eec0fbf07e390b8828483dd81f7e0fc7058510b89210a14241f6e0f86076383bd9070c10011714a418429b029b80f7c0f86455b217d8aacc90551d7c0772429b04005207090411d54040446b520e151f38ec785c5217242a940ec741c304004234a8e6908140816023803ad81d7e076003b103b1845b823d445ad03aed47ee23f54aa507ce4763c1424473c3b1e47ce0ec751f827ce92ad48fba47d4956303af22d3816b413ab1d770abb429c07ce475dc2e29192c85f60e760556409c805c445af08eb40ebc95e102e821b111b168cea0677836981b5e11e4191722f61d7505f60ec688ed039d805c451e02356d1abe86b050e4033a80cf20cf6036201b581b540d2b02e828ed48f542e2915768aba429f235591aae8cea033b01b101a4e05d045eb897a85c528e980c8c8daa433c834a81abe7d4a17148c964f9202dbce83c2e290d280d5e3ea50b8a464b22ee80cb80abb42d8a1ab90cec35ee14160a0e03aca8de43ac410011714a385429b029b80f5807be07bf03dfc0f8207c2055b2356d1abc8cea067781a200dac0d86106008bd83de410011714a345476b01dc81dce0774077781de0080805c911af235a8200a11a90b520c5e0228048840c948739439d21cf11b7406de037101bc40e420e17039101bc008cc845c045f022ec08ec858a0207214582862165245ec1f3903b722d6876fc3bd919be050902fb0763429428d264693a1a511a568cea033b033bc19ec0688036b0355c1b0c06b01060014f855dc2e2d192ea325430e030fc0c40065807db03eec429a0b0a03e72139046600c8f07e3a337c0a12215e110908ca42e241ce51cec8dba06df81b700de20dcf3e03040047e3a17d83b1a886217148c965174230e8193c07b803ef02e3c172c22f4463522ff462323174284a30585ad2303918308c0d16b40fa6518887ce47e3410010bec06464c38836991b548cea033c819d01abe20e6102f22ff07e328c0845ec3e6e16b40fa642d4935f8200217d80c8c987104bd236a90840067906af8aba827202c390284337c1f8c84e445e1060e09ad22ed4f9c82d687d343e6d0b048142151e0b6e165d043a09ad046a464ba2c284298214d10a808a911436050e07b50139045b68a5b455d0400516003dd90a1205f60ec688578442416e1110b01e25102ea2c746ada1ac119d40cf60362034ac3b4252b208008aba455da108043c2897a4b1106c49143029ad0f60871147132389d22fa228f06dd036fc0dc007b14395039d81cd40b4e032527b78324c14a014ae125549dd01b591b5e8cea06778356c1b16861643fca26a452d8282c09c8225a48be88a3d14a410c0265419d119dc8cea067781b041b5e20ba0b892287102801f291e948b4e26890b8a514287c90414a22710f9d0174114ec2aee2bd857c20b524e6244fa86884345233a819de0d5b06c587ce913a489c43e74227446ada357919d40cef036b03619135c2e293e48206a157706c446c5a33a819de06c106d7889602e2485784424225250bc233a81a4c0d5b10c2a362d19de068a06d7849540b88a0ba0272088693e721f4608d28c9645b7816e08fb42dbc196c194a0800a0a5040ba88fd17d61f3a43622362d19d40cef06ab0356c1b5e125502e2216d84174053e11118ab685c5283d919de0daf092a817110b6c20ba11122356d0d608cea067b01b101a56097a44bda253c129405d0449381390443487cc478d21e5110fe83f215748a8e02720886917168c9742fe02fe82be0928b0af520500f9c87c9910b0882c40bc85e119d40d2606ada0e6833a219e919d40cf606930356c1b1c86160800a0f64677836bc4402a1c810f0a2ae90d8884202c470abb50e0258a06adc87e90a120f9e47df9f9082002857842fe20a510d5a33a80ce806c4036b0205d3e74125502e225a5c09c821d850f082aed1abe86b0433c833d81b540d2b0a6c11ea820022e2943900aba454b810800ba0897a45dd16d187df810011714a1c050e402ae9152e042002e8225e917740d2a433c836a80c8c20501f3d0b8a435721ac10cec0cf606ab834ac297214fa08008b8a455da357d0d608679067b036a81a56097a44bda1080129e094a08f5017411e5c8f9e4493821fc41f83c7e080084014693035581ab6218546c5a363919de0cf606d7819e824aa081742e2220d84170a0ba05f5817d80a7c07d447cf23efc156c84e40210080080974840e42488219c150e089f0222210691b9c86de1b8d0b8a4f9d07d5412f48aba45eb85d090bc233a81a4c0d5b107303e791f7e83de08008469464b21a200d8806d60f9d049540b88a1690473a16c008f40652466721628200211a5192c88d60483855c11976053049dd01aa140ae25ee080086c146c3233a819de0674036201a501abc1f3a055da83d812f68414102f07b203ec07e407cb460e1070c2e29192c85f802fd02fd80ca007b405c70326841fa84e41083884e90d828cea0917884e416be84824270843942050469502c83ef919be050902fb0171116b420f005af8239d120e122f1090233a81a4c0d4e03680369812f6853043232275862b41248a5f4100108028469433a01a201a6c08174473a20d811fc040e4c8ca11a9184e087f061b239991cd68dba037101bc40dd20476421908868565057c8200a2078245e040e443d8221d2bd810b7037325010827483dc7cbc181810d616cf186f0b8b45e38a8b82722050820021a501abc097a42100aba85a71153820021a210d148cea0677834981ab60cee04bd267a055d410010a1205f6055da10504bdc82f43e7420d5106da1a2141b082964180a0cb436b214e819d40d5b15770b8a4360a361919d40cef033a035782c920abb429c85d08200283010dac8daf4675033bc1a4c0d5606ad833b84170205e08d28c96492a953686c5a54fd19de504e08d29172192d04004234a2e29192c8abb455d22a5c0840097a44bba296c0bbc05c442e82362d2a7e0cef029f236bc8b941001171486884345233a819de0d2606ad833b81b1608174f9d02aed15748a97021020528200281a4307020831046881e10d10a08a0d150400436b236bd19d40cef06ad833b81b1608174f9d193f903a081e10dac8daf4675033bc1ab60d8b0f9d081d90a782aee24aa12340b890b8a4f9d1f3b85c521a210d148cea06778356c1b161f3a055da58980a78174208008b8a4360a361919d40cef033a01b101abc1f3a055da2ae92c4c054902e8214f040bc2d683e721f4208280cef06af0abb86dd06f884ed849882e8217784bbc8008216e15ec0931a1ca91cae8dba06df81b981bcc7c060b541e653cc52019500e81ee919ce04e4101027ce917d606c446c7233a819ec0cfe034c01b300cf4060102c10100540042027440f010394050078843030422461bc5c4c4c5424984c7c1001102e88360e7681e210c0c1081186f0f5a4585816a8f43c337c3e82853049e806c485c527d403f9607ba467387f041eb48b0b0ff4880010ce8867a4675033d81a4c0d4e06c7025e90a6085d044a581e41137e7f620dc2900a3df704e40fee025ed12f49ff84362233a81a9c7f6608008b8a45c5a17413b240bca04a781e21102e86060b52212503e3a8e66453f950b827207f790ce88cea069301a603e4207884f158560c3e383d7e3fac097b434a233bc0d5005304f15816a8f6ec10011254092b049381e61102e87884515820d80c0c17ac2d490cdf0298235390d508cea067781b100d2806d40fa014ac820022e290f748ce70f9e27df03f1c1f91027207eb51a4c8d2b4675033d80d8806b002e822ae915768a973f25040045c5225ed12f49f9646ada33a80d8805d04ec90252c129e094e03c421e41102e87a2424a014800f308a2b0587021acc6ec100115748abb4210029dc40bc2bec09c815ec3dd50b8a433a219e919d40cf606930356c1b1c097a42e82252c17ae0790455d226fc15f60c270af60c3682ec829d83ee08d2b467b01ac015768afb0272048bc3e221ee4186f040044bda25e929c60927049581e610f108a2b0271018183eba8cea033a0205d106c094a0bd6052503c8435383eaa85c10a6104004210020f80ab89695118d0b8a46930356c12f685de1577059c0fa5a1684167c1f250f750f5a458587d140f748ce702721e87866f877800f1084e22e07133217150b8a4c24a2eec32347ce855dc7ce47afc58982e847c8c5c5416a49d5c78a05c5411a918f408be05a7019250e728e76439e236e81b7e06e20378838980de004664535a226cb6941bc023344eac7afc2f9cab5c2fac17ce17421714892704bda17684c7c5f9c3cc42d680f5c99060f80a1b990dd28dba037101ca81cf40e6b24c70e664735a36e80dc406f103749f0a84a508178200a11a908888887443d821f8240a103a0af215822fd4103a0802846a492f01111110e992908ed06dc46df236e81b7e0e66039f126388d7a77d426141ca91b740e663dd50401453f824e83d1015820802934d17170c364efb8c378a141308861b240d461bc7a1464bc30282dd030da1dce0eef09dd14a1867506a18f5e8b8b823522e2d192e9e87450b0286c0a1c0a1e074b83ad81dac07b403dc032a8195c125549f6036b91b5e8676067781a881a761eba0f3a02e2d0c9486494f34a1c651b7e0734061b230dd17b4536608028b8b4395239590e588dba036f01b881bf60e16071781cd80e72070e039c01b84158c85624325219250bc40bde0633018c9139e09ca0f4601df93d2a0f464f4c010391096084a0a030401420c822784f341001080289ee04fba31f9094c0552040ba207820741005235e84c2449b8212c2074325d3cf2872a472ba36e81b7e0e66039c81cf8186c8c37432521925197c437a17169e5246dd039e83cdc8e76473ba36fc0dc00734038d11ab83252192521f61e6949f28c3685c5a2b193c96158a3cba10060802872a48d7119d8200a79491b740e7a0f2b239dd0e78918c437001b880e3406f022ff0b8b464ba19293c92192617168e2f039c82b190ac4864a4324a178817bc17620c5c0c5a22310b8b464ba31d80c78448608008b8a4f13278e40ba094c644a70125013f688af102f040045c521718176e150a44ef21298112c205e1714849209df85319130e05da297d1e2103f122d3c9d8c1798179e27de0800897a44bda12980928205e3c300f7602d4143e82dc0484836e21b851b7406e2039611c985a787804186c9e0d46dd0376c1c5e07390563219290b2411a20db8072a088aa4a3cefc410050dcc0e2f0443a2b190ac485420423840e8733236e80db80e66439a236e81b7e072a038c849b4200c3028180e5ba208028b8b449b81270922c484023b42e29094813bf025d22728176e09f742f305d08200211a510ae085a09930c9646a78369c39ac14c23ba63bee171486d646d7a33a819de0d2606c58769512f4897b43a42252c970c3a5825ca9da5467786a88493897b8200211a517148c96442b821680e909dbb04bd225ed1296092702e821b1119d4069806d31db0832e0c96863585d0864b234991a4e8d2a4675019d80cf206d6034c836a80ca484c9465b864684bda249c08008b8a44bda25e9124c094b04a51d96867701a501b16097b44939d9286dd0399861b410011714897b44bd22498124e094e0253061902e84309826c436e81bb611a2171498650ba10df6070b0128427b4100117148c964d882262c30d21b1a0eb42123012360e8b0202052851a4c8d27434a234a919d406760677819e40dac0cff034c836680d500daa0645a19190c4806524333014c1144e0b5a0300810c02644100108d28b8a4e74a205811bc0eab075b01d801d8c080702030235c11b61cec0e8a074f919d406c402e82656812f4894705eb0253812960c8b43aca3abd0da889bf0290033bc0d50053042880309c31a48dba058501c44217029ae17148c964693035381ab60da604bda25e90a608c8b4323212440924094702880145018cc0bd6062301d610ba08d8a46c5a2d6816340676067783ae91ab40daf0329218d018d40ccb03af21d650b8888be057d8745432361d7238d011aa17148c9645258740d19d40d2606d3025e91916864645eb019980c4805d043292362d19de36be17148c96434b0352c0d8805d04cad025e917ac094e04a58322d130e0a3f46d3a19300cec0cff034c8366816b40601021804c985c521b053086361a08008b8a4dc7214d814dc0a6f03a603b680f580f7f03e102028101e0b970dde231180c480c4e0e6a079a83330c8b897408e7864b216b00b5c0b5a02c701ef139120652494321b591b5c88fe0675019d81a4c0d4e06ad835a80d820da6068d01a441a6e0d9e04bda25e90ab80c8b42488251c1eee8b0b0e58a13e41476255a08d28530428801318394a890602dd01838135604e40c77221fc3c9411a90b889c964252013e818dc0792424223ded137e043902d30309c295418fe08ed0c9747a3a2559378209ab460b81390216e18e50af6064550c348522206904694235232590cc81bea0645a319819960666031a0332818d40f7b47a3a718c11ce86884675034981a9c0d5b0360825ed12f4853042ae0171109220947028803ddd15f608be0c6e216980a640a6602909c16847f070f412f48d26434a234a91a568cea0677819e419ec0d07034601aa01ad60d86068701ac00a6085c44463815700a200afb022d03ddd117c048442d306f040f2489bf02900637131ec895f0802a4588aa14251c3850097b469321a511a548d2b4675033bc0cf20cf6068381a300d200d36036d035ac1b0c0d0e035806ff84ab411a909221c104675035381ab606c10298215700b88851007bba2bec117c05a60c6e214c814cc1906023b2226c09ec846649988e17868381a300d200d36036d0255937f00530435421aa50d548cef033c833d80d0c0d5e035b0361c118e055c02e221168378c84d2090905100263026ad087204e405870325d31da98e5085b836e80cb4874006050cc78234a36990da88daa46d5a33a819de0679067b0341c0d10068c0348034d80db416970354035ac1b0c0d2a06af8343c11ce85c444bda25e90ab808c7051f02bec0a6084c60de3212900f2489bf21730c9644ab26f01199409ab443b05808bf98333d08b409a609090469464b219191b4c8da7436a236a91b568cea033b033bc0cf20cf6034401a401a6c06d6068301ae80d500d6b06c3034a81abe0d0f04bda25e90ab805ae05ad82d682d2e04920473a19490b889873451f023190a6088aa047f8131812ac89ab460d85808200211a517148c964d9e265682c62097b44bd265550922092605eb82f58129c05e904a58253c10ae085a03a303a5c0ea20ea7023701d290e928c8b43a4236991b4e86d446d5236ad137e05200675019d819de0679067b0341c1a960d6e036b01b681a0c069906ab81ae81b3406a806af8343c368a1b49432602d680c0204c945258333d16de0b7f093e022d8157408c6053d9873864b21949147e05140a610c46031202d680c020e9b4264a2c380a2018e531ed04004234a2e29192c987102e8225ed12f486c446c52362d09240cea033b033bc1a160da60348834dc1b5e0c8b4323218900b1c065244638199819940c6a0c62a10b010b4080b04d5895685c521738173c0ea603b102e5830e2183604bda1248c62c2e2934c01b0242e703a980ec40b9603c72679c09c40f8e45ad03e6d161669360800846945c52325935ac8816044501118111c08070d45a36991b4e8daa4675019d80cf206c4036b01b681a3c0d3f06ab81ae81a540d5f04bda25e935180b1e42ef02d6c16b405d0424c2194914f68bd705eb017a413b68aba452582dfc667c100108d28b8a464b26a250812042c042d820181016046c0d45a36991b4e86d446d5233a80cec0cef033c81a401a7406b406b701b100dac06da068f034fc0d480d57035d01aa01ad60d8606950357c12f6897a4d4602d6c16b406524d49a171817ae0bd604a7017a4093089cb0d4d22dfc199c0b6f055d014c124f80a7b02750b1e82e22333d15d40a4b02c02276d16361572171485d04495028a80a60851e051d0956862594da83232312cd0d42e2934721a804675034981b4c097a4645a2f58cce419d00d1006c4036b0100108d28b8a464b216b816b608e74329228f834c48da7436a236a90cec0cef033c81a900d500d2a0298225ed12f48a2a4495012503096174219168c6733390c964777852851a4c8d27434a234a919d406760677819e40dac06a40354036a819168646431203138cffc2e29347219fb45cb0656812f48bd602f48322d1b4c8cea034401b5808d285ae05ad85a5c11ce923e451f18018200211a517148c96429b029bc0f82080a02e4068691b4c8da7436a236a919d406760677819e40d1006d6068f01ae80d500d2a04bda1261189c0b1e423c013a816b6662e192c8c8b432321890189c1a09024c025ed1a4c8d27434a233a80cec0cef036b01a900d5067fe192c868e468f2347d19d40676067781b581a9e0d4a0329219980a6085ae1455040045c5266e933ce199c46d3236a919d40679033a01b101a540d5f02e8225ed12f485de0495815710840205e0800846945c5232591874061e061f02e3c2d36987106d32369d1b54897b44bd233a80cec0679033a01a200d180d1e069f81ae81abe05ae0473a671c102e99c4421002dfc55d41001104c0414163d0400424c2205d10760420041f0157109088b1b052589db8cd4a18700ef207b803ef01e3933640b5a1f37086b022221b990dd28dba037101ca81cf40e6b292b0b5a0cce236990da88daa4675033bc0cf20d860695025ed12f499892d39046945c5232590c8c8c4b0312031380b5c05d043622362d19d40cef06a3835380d140daf297b08e74a5d0652820022e29192c8da646d3a1b511b568cea033b033bc19ec0674034401ac40d680d6e06bb01b100d9c0d06035d035ac1a1e14e00563817410b00892a06258177812561873440ba16251076094a0210020f816dc0aea4ab8859a85c52262c329085ca05cb065551a549951433c818901b54191a1714897a4c32a2f58aa9c32591a4c8d2a4675019e40dac0daa03292319c645c63150bf00eea03da01f711f760f3b4272064f8c9ec152455d42c38c8e442dc200a15ec0c93864710802846a4c83063d924c68516039521cb108ec8dba037101b980dc204444443a219c10f4103a08d48b5a07cba641824c6872a46dd01b98110e925e0487047685ad0f97857f015382ae43c9d147626ae11fc489a0c24336a0802846a4c6ea591c14d6886a043381c451b7406dc03788103908ec887a110f12e71a4f06f148c6837990de88dbf03710395c1cfe498e113604f6470b2385d1b7406de036e01bb8a0fc552414d687114713a36e80dc00e7a073512638add811a90de204764443a226c10d4047e49900dce8802a6341216a39ea1b7406e60889046a437884130b414591c222422f80b4c16824282236e80e1c8ddb036f036ec0de4507e0e020e0f28db0401429a040151cf4873e46dd036fc1c2c0dbe027b222782074100108d28b8a464b261c412f6897a44930251c31408cea06a7036982d360c8b4323217410c480d8a46c5a36390cec0cef067b034680d140daf033d01949102e86660665820f8107605304242011e8473c100108028b8a464b219d00d88081742e8220d80840094a0253030e80c3c077903dc01f780fc0969b4795a1ea91b4e8daa44df814800cec067906830355c0d740d5f0c39a2d681f368a7b455d22bec184e087f04db259650e108867036f036ec20742c790b5c225e17148d264695233a80cf206c406d505a6c2e84312c124e06464b68097b8c27040086c72205d19ec19ea1714983c4675019d00d1014e046872343d0cf20cf60695036acc1ec34991a548cea033c819d00d100d0e29c1097b44bd22498129e205e0bd4157217148f6607b704b951a9c86a84675033bc0d880694036a01741307225ea17148da60b0fa2f58645c11a516ae325a1714982746750342c1b4c169b02e82362d1b1c8cef067b18298a610b8a851d84d68345019e8a7042e290ce806880362053810ba08d0f4b4da33d86d5c5a4c5c5c10011714849104938249809ec88174623019d10cf48cea067b036981b1c12f10c8d180308d30cea06d30c8a820022e290b9c0ea603c725a6d124c13cf1b4d06880886832590dac06da06678652823522df815bc8570447d0b6a86778cee8234a32591434098f0f11040045c5229b814de0f5703df10c7861384d98291065a861384da8200a20ac082c27ae08028b8b4271028ac2fba848e048f83bac0ef41764133717650bba05e9008028b8b464ba5f09187e0622065385eb00c3297890be705ed027a4100516fc089e020721b711b740e2f038e0392c16d40ade457585608200a5eb02d489005473d21cf91cfc8dba06df81b800e080dbe070385d58bac438592ef48dba0437130985c5a325d187e062209e9040147332399d1b7406de036e038282d02103a2ebc16a4467305e70200a8e7a46dd038bc85d42e2d192e8c3f031105e2410d60b7e0bc6015c916d48e4b4727236e80dc0070103831758871d21b780e3042ea08d4886f0bbd013d108f80572438e238e90e3c8dba036f01b880e020dce070716c3870b25d6d1b741c06192e8b7e065f8b6a85c5a325d16fc0bfa05fd819502be08e67436f038281c74072604cf22b7910de2daa162c5d560e088e0a46dd01b781cf40e672e09073446df81c6485d41c312eb08dbf1c1716c6133d093e133f086e081d17510ba721f450b5051de1f4e87a042d417028b8505c0d0b500f374b9ea40151cf4873e473f236e81b7e06e00382039981cae0e070b7206198200a11a917168c974b522560c1ccc8e67439a239a91b7406de06df81b800de207010395039e81bd60e0a03a081c641c4e0a6b4b8982628133c899b4437021bc093c040e423b21761116e05240553023290cb48560427902b6c663c11a9192e8a460523811d90cb4889b0437816d023f4376d1bbc8dba06df839e80e6810052d4916f52ded0b8b464ba30fc0c42062207d3a29f808a00594427a239190dc4386a200a5bca0e7c8dbf08c111958b5221cd11b7e1182234b086b04cf238290dbc5b162580904308d10b8b464ba18480c22524217168611061396d782352325d14360a1f07af2181810d60b0e04cf25a8461bc26280bb0849e133716d2139d0429102f052108ed064648b20d2a8443239ad0dc41ba6204295ec06df8395c814c2bec0c2230da2928262a1b9c111208a013d2161c086b044321865133c89ae131506791a550582030886198587021ac2b8c21ac4cf444b438241170503422dc465444b432d437789454399d2508266e0b644bae28ac130a1bf686fe46dd01b780e020e0a04c5099b870ba1b780dfc130a0c0c0b0b186f08ff11cf12841ccf05c44aad055cd19d454a62d2e171217148c96461d030ec645416b816b655c21abe86791a1d16890bb1168f055d259f055dc356d1abc8cea067781a201b0c585a0e548e5746dd036fc1ccc073e0802861a870d8504849d821b84cfc2e290c380fbb0ba104004463a2319104e083f102f0aff0b35859251ab68d5e46afa33a819de06790344036181a1c585a0ce88cee4675033bc0d14598610d606062c59046a4378851b0b2fc342c0d82585a080286dc03808383c081c84c427c90c27043f822190dcc8dba03808383c0988136a0de28de746dd01b800e080e0704c5099e843f0476820022bfcaa841b990dd08dba0370039e81c4e58be1614087f06138186929c226da0e020e0f282f070e470f21b781b7e07020384941783850386c09cc140a13760492282d100514d70e0f46dd06e684cfa22191c1486de1b9d0cea0d8909cb09d90afe02a40aba829f055c84bd233a86934325d200a500608008d0b034703498118e897a425e2209813761262247217121b4c95770da9047642908a068645a191918ce06240ca5112c0995050a0227a57de119e932520990e1713cf0401439521cb11b7406e20373037ec0dc204444443a130524be130a200a413a117c1357119f100526110b6e02a60b2e839521cb11b7406e226770b8b464ba2fdc0bf81866211242061b9e936008d107c643e9216a0a28c1005161e112c0222241202074100108d28b8a4adc8556415748abb454702f5c0bd4053a029c0322d2ab08da6436a236a91116044603b0a33a819de0679058501a841b0c0d2a04fd017110b6c15a744bd226e81d5e8c27043f82be91c7c8dba0373088785c5214180a120a0f0ac88171116b40b5f05af05674157485ea0ad3855c119d406d006d303158643c3ad80ec00761476301d650eac8ebb45a504f8426ae4d7a192c8d5b43572357d19d40676033c81b580da20daa032923158abc42e290d848d86433b033bc0da20d5e036a02ae9157685ea029c0321d16bc315a0db88dbe4370a36e81b7e06e2073301cf80e5840a61694145609830ccb190f0cea0677836180b888b5f05af157086650c1e8234a32590d1006d622e1143c0db9054a15750c9643622362d19d40cef0360836bcaae432591ab68d5e4675033bc0dac0d8602e222d78861c483c2e24546064b4100117148a9702f50205d1916867446750da6855d22aed152e053a102f053902fa0abb829c951c8395236e80e2229ae17168c9745df832f8318c39e91b740ddb08cd0469464b21b111b168cea067781b040d140daf02e222d7c16bc45c2171486c146c3233a819de06c4036a017410be406361917040046858356c0d8208c6455b24cd00b88883f091ca15390d1286761ab50c96466f817d015768d5b46af2357d19d40cef033c81b581b0c0daa02e22322d16bc479229ac386e280817621a4c0d96025d225e912542fba08008b8a4297045b90d10868a4675033bc1a4c0cee06c58538c102e85d0425314e48234a11a90b580b5f023f0239d11fc11da0cec1b22171486d646d7a33a819de0d2606c58538c2e8433690a00259a17ce25ea17d652de21b0325e2880399a080084694463a231908900449295d0c4e09310bbf0bb1042012f505ac08fd0dba0e730b8a45c5a3259192e8cee433d233bc19ec0daf06c7019490ba0866405e5149082530817869303658282c0bee12f705d045f721b1119d4365a0a22263e11ce86524515028f8298417784bdc50d8693424a84bdc24a8296484ba44f789cb85c5224a813b48bb612f70817422a08e785c5250d04bdc1bc91bce86de037001c201c0e43c228d6196a139c279e22bc11da08008b8a448d010011714848c025d076482352114014d68466428b116b8802926386138160830cc1c210dbc39ee0cb485d849a4873e82c10572864ba1d991dd6077a076da4b0116160e2f438ca36e81b7e0e7a039a04014186c8c374613103486df83898535c1b8071dc22f846742e2d192e8bf702fe01f450f9892c0458581c652660186609881362148c11da08ec8e7f437106f48235238bd0e348dba037001bc41bbe0476422708cb82342233d089c45ae0db88dbe46dd036fc1bb60de625150dfb4a130dff83850386c09cc1406171687e1077701ed81f7407d247d5a2a7823b6142823e905014a1d0ddb864b2292c144c09fb4635065286dd0e0f858384a6c23b64b0e1b7437ee1bf68dba1c370400420881040277433a83444253c4bd45058a19436fc384c2fa82e8410050830041909ed0c9743252192518b443c61e7484921e2f0e2f438d236e80dc006dc03788377ca0fc1b711b7443f60802846a4467a11a11174045e023b22268207413104d7c2e2912f68bcf09750daf24ab0612061b239991b740e37071f02b28a04c14604cdc31ec32d416f02bd44b39280612ce49ff928286dd072a8717a44b4802c19690c24186a0e548dba1c5f0cea036b12558242228f832943c1d09243cee08d4890b14d7046a447d8a6b834408e78234a1a200d18133911cf0c1642f084c2833a233b919d40cef06a7036bc9da417844a34499039a4100509b4884609b10401439521cb11b7406e206ed81b84119e8468445d921186932349d19d40676069d034fc1396276a19d4353a102e8cea0ce9064a4324a18b018ec196a19de1a520ca4916a0d8309de469f234fd19d40676036b0353c9da41290146e05110249012e91a4c86944675033bc0dac06a8092a8530869fa19d8693c1f840f6c0fba09afa10052748325e08028c9749cc01f840f6c0fba09afa19c00ce4065a473d21cf91cfe8dba06df81b881bb60dbe037a1293867384e0d08d48c97450d814381ed407b90272029ad0e228e264713a36e81b7e06e00395039d81cd4111505850c3689a104c7c0c928b8b464ba4d7d17ee05fc02ea0195809c8136a430c227b81ccc873446dd036fc0de20e6f06ef04a2863f41ca9238c8dba236b0b8b464ba4d0826be8bf702fe01ea10c30873449af236fc6ef4476c949411a9119e8468445d81170089c121908ed040145c5a376d1bbe8dba037001b701bfe11af42612256c095c495e12741762200a30de1b7e395e08d48c97450d8287897c431e825a0192617168c97461f84c7c325412702ec4282c146e14c21bf606e1248705ba0909081e102f1101200b04a4051b89f682e2216e8997c2fa8978c1b78377436fc39a448942e2436fc713424fc27b43ebd167e3e7e0e7c907546df9182868d219d86d74100508d088cf444d022ec20741b786f5c10050e72873c46dd01b880db806f10378129384570484831c8cda8200a2e2d23c60ac642b1215040a8405d845ed830d91ccc8dba036e040e85c5a2b190ac4855202a8846940bb085e0186f0b8b4563215890a8249f60de2921946dd0117887ec1e6518bc04500325213d10e7486de1c2f0be60ba10469464b2289c0a284826124c132a18be331e1476051e241b0a270a6106760d33098709930469464b2285c0a1814c2124e1742225812744886242d036e4100508d48b070967244b01c5e871a46dd01b800db806f106ef9132839e244a08a342c1c94042c2c17168ac642b1229fc93ec4b090b3c0b3f09510f9f858384a7c5c5c4af8257e3ebe161649762574325e192e8b3a095101f51160e12b208d2846542318064a487d8435c617c15402304856246df81c690e400729039a01cf80dc00ddf073b8233d21f610c1486a8c2f85c5a2c1c25360ac642b121504153e176208028e2f438d236e80dc006dc03788377c23be484a243e11fc0947040188210e778902121283540530854f0abe89418e6688ef910c839101c988f942f182ec411a524de325a0dbc382a1b7438fa160e126a054f056288d7a4924261415442ec4100117148a6f0b13040142b0215c110960416081d0b47056321005168e49b20a80103a16b605ae24130ac648f181508207438bd0e328dba06df839e80e68413a1b7e1c66186e90a2186d06de06f5847e820b125c84350444853f0ac68423040e8200a2e2d153e055002ec224e8207432590cdc0cde0ca5046a46fda37fd1b7406e003788377c08ec88ba119f040145c5a24d8093405d844af040e8200a46bd0984895b049b840e85c5232590b940b960ca5049213b504694463a231908f0048111cf0469464b216e80b7247da1614413a0db88dbe4370a36e81b7e06e2073301cf80e58413a0b5c239e0b724836160e413a0ca48cce0a6106e1480501b711b7c8dba06df81ce40e7c447a080286f146f3236e81b7e0ddb06df011a1113e103a1b741bc60b700b6f0234a325916be0b5e0473a19491a2e8cf60db3043208ed11fc0467a477d116e06f14877836e80e72447a1bb686f046dd01b881cf4073c223d08e742d80652888f8561822c89fb864ba2df8888c2e2d138e11af4261230d9127446da192c850908b4a17d81916865c0665865285c5a1589158c8aa6223f046a4467a11a1116e43a20802846a43952395d0e588dba06df81b881bb60de603708233d08d0844e044f811d9116e103a161446c217168dfb073311bb8200a1ca90e588dba03710376c1bf606e1023421309105e103a186e8c3648d7a13090bc205ee0bb1040146ed837ec119e8424235f04e4216709c709830dba06ed838bc8bfc1589158c8c36461ba2f6c0bc0176208028e66439a236e81b7e06dc06ef01c64825c10050e54872c46dd01b881bb60e2f0370904b8200a39e90e7c8dba06df8376c1c5e0dbe20970dba1ccd0401439ca39dd0e788dba037001b880db8071a0378104b8200a37780e3208cf442505628234a32591ab68d5e4675033bc0d1006d606c3045b80b8885ae05ad8239d16ec194a08d28489024508e7845d0476867506d68284817d80ab4864646afa19e46d542928535c100508d4889e044d910586df8de6864b22c790d7286ba4675019d80dac0da70329231a864542e2d224a325e0802846a473d21cf91cfe8dba06df81b881bb60dbe037a11328200a11a90e72873c46dd01b880db806f1037811328200a11a90e548e574396236e81b7e06e206ed837980dc208cf423421039117443f21c5e8dba1cf5045e02a90233d2086158a0dc4045e20830b7a0911064a4324a18e818ee065a462b85d882a085d885c5a325d0c94864943160316c21a2196a21f4325e2204103a1716864a4324a316c86cc2c990b288cbf16d70530451d88e78200a11a9119e8468445d01138113e04764207237991b7e36fa1cf490ef46dd022e81bb6233e113411da21c0325e1ccc873446dd036fc1cf40e760325219250c58063a0cb504c409b3046a473d239fd1b7406e206ed81bd08684113823b411a91ccc873446dd036fc0de20dde21a10649486e8335832d42e2d0c948649462b82f682ec4192921aa0cbe0cb50b8b432521925177e06390bb10476422704688378a37991b740dbf07330395c207630de192c8d76036b02cb916de194a16b6194a08028b7e021101178116e084a02df0afa82a805608859a40151cf49075484f236e86edc100508d4909c43952395d0e588dba06df81b880dcc0ddb06f301b84110e844448281067843b08e785c5a325d180e0c0a204704014849046a8200a11a921069089061ba30d920a08dbf06ef040ed1cf48e7f46dd01b880dcc06f40443a11110844418a08028e6b482fa1b88084406e9110f107508272100508d48e66439a239ad1b740dbf037101b700de20dde037490698200a11a91cf4873e473fa36e81b7e06e203730376c1b7c06f40443a1111081c882b021902329121411da10f408ca447b04768235239990e688e6b46dd036fc0dc406f106ef01ba4119488874222223d810f411da1b9e087b110f0c37481d8c36822e04768207211a108302b1a0802882b0417011a1158c8ddf4370071a837808cf8235222ec10f408ca444d8476830882e2d192e85d846030184832d418481814196a0a2204920995046a46e783798110e8444421f010d023b426e880ac2e2d192e8c37461b21810181605d84308065a82352373c1bcc0e26039a0221d08888c37421a0133008ec890e14d70a37025209a78200211a51ed607c003ec90098200211a50f840fb6201306e20e5908174473a33b919de1a2a192e86710673065a820721cb10dc41b86

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20118 24213 == pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20118 24213 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 8 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 14 (by decide)), (sz.holeEC 20 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩, ⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 7 1 (by decide))⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 12 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 4 (by decide)), (sz.scIncC 13 3 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scCapC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b56 : f 56 = false) (b68 : f 68 = false) (b69 : f 69 = false) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = true) (b80 : f 80 = false) (b92 : f 92 = false) (b96 : f 96 = true) (b97 : f 97 = false) (b103 : f 103 = true) (b109 : f 109 = false) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 93, 97, 112, 136, 138, 145, 146, 153, 160, 184, 193, 194, 207, 218, 232] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 138/2=69 by decide, show 138%2=0 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 146/2=73 by decide, show 146%2=0 by decide] at ek; simp [b73] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 194/2=97 by decide, show 194%2=0 by decide] at ek; simp [b97] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 218/2=109 by decide, show 218%2=0 by decide] at ek; simp [b109] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b69 : CertH5.Sinz.extAssign p w 69 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (4, false, false) (by decide)).mp ⟨i, (coord (q i) 4 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (8, false, false) (by decide)).mp ⟨i, (coord (q i) 8 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b97 : CertH5.Sinz.extAssign p w 97 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (97 : Nat) = CertH5.slot 32 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (32, false, false) (by decide)).mp ⟨i, (coord (q i) 32 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b109 : CertH5.Sinz.extAssign p w 109 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (109 : Nat) = CertH5.slot 44 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, false, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b56 b68 b69 b72 b73 b76 b80 b92 b96 b97 b103 b109 b116

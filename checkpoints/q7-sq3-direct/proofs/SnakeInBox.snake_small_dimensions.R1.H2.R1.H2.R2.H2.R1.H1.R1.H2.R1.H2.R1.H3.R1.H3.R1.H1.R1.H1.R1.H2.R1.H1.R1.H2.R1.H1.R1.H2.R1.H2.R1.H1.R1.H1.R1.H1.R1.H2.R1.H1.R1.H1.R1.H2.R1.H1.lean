import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 18143619768329) (.fork (leaf 18143619751945) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943)))) (.fork (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65424633258007)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926090784102505085681668)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 44535120437257)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644899552838074382) (leaf 122609439694991)))) (.fork (.fork (leaf 122609439662223) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 62127843434569)))))) (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426780905495) (leaf 103366625961301253300994070)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 66526426882121) (leaf 48934106505241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426767385)) (.fork (leaf 1794139) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 1826911))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))))) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 141302345490653))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 1974385)) (.fork (leaf 62129856946257) (.fork (leaf 70926084186193) (leaf 62129722499121))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599027) (leaf 17114816755))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768221) (leaf 139105067245805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223))) (.fork (leaf 4424077) (.fork (leaf 4424081) (leaf 4456849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4489727)))))) (.fork (.fork (.fork (.fork (leaf 4522497) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 9664421904)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 11677687854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x4006e2fa206812af62b20800847e47ff9712d081808a602430389c0e90075103aa03adc1d768ebf07631643509ec09ee03a6370eebb7c3ffcb8748a4e03a901de80f740f7603e083e190f8a0f8f03e415dec1ef4d3ae2bba0f96a9d7538f85bb218b11ffe5b6b2e0d21730173405f2031c018e41cbc076107d581ff00ff0db43076fa12a81d0cdc1c03f02292809f851612bc7227b813de0f4647972fe6182b54eb897dd40821ffe5c09472b03ae81e0e07d107d303f7d1fd40feb2ca036d0c09ec0edb6958157f014956a62aef2040147ff96fed08280916075501d791d8e07642da1960f1a75c59101d970fff2de981fe40ff4072c07c383e9c0fa85b4303b721d05095257384577150e50a4c04fc2a2096f810aa00aa72a239485d11f688fa435c0f55ab26c10057b4ebdb41ecb01ae011f688fa436014d48a6d0893b023514d81f9ed6f080e24073c03a21643509ec09ee04f7815281d0e0e7a073b96f0d09545bb02b978e7badad8e6b8200a2558b7568826021d021d81c8c0731039916ec508e8593869d70399da8be4bee03283f3dadad8e2aa9d716db91556054e2d99cbee8200a2dd909f85b9e42ac82ae8157607bc03eb01f640fb455ff69d757d3abbd96e491eee0faf03ec1643513dc079c6da2936eca7a28c4ea943062c6dc42295814ae07c603e481f281ef6d5da29d75887adbc228dc1556054e05250292cb6f4590d44f7027bcb6f687e169d707fead99d296860b96ccc3b8d6dd1182e503f2dad8771ac86a27b813de5b6e2d26b36eea1254eb8a9f28650a8490fff021b038980e2c0e3e039101ca41cae8e5b03981643509ec09ee038d35deca7af4e3e1ffe5b4342ac839181d54077c07bb81f441f4e8fab03ec1636109ec09ee04f781e710e7889562da2936eca7a28c4ea9470aab25cb8f9b87ff96bc9146e0554055502aac0a9c549b2d99a2458122e075e43b08292c1d96d3aea1e5575f2d9383a18a6e4874003a2039e81cee0a4b2af035d69a75d57ba1ffe0a4b029116c711f4c0fdf47f303facabf80fee69d707de8200a2dd91ffe5b10455d02aec0f7807d447d701f68a7708aeeabff5aff6d8523e380f940f9769d75638ad7ea17c81ff68f6f464d14eb8b6000f4644f7158d6c05c13a2ab1d5ce115dd50e6b5f4d3ae07fd570fab9783efc0fc458c244f7027bc1e76bf9f1e4d040145bb23ffcb47c84f604f7027bc152c054a2d6fa257812be0e2f03a503bd81e0e078543c403c5ea4042dd90c588fff2d512173017d40beb05f7018e00c720e5e03b081fe11d0c8f4647972fd0d12ac06b806b781b58a0c0bb80182b235f91afe8d6b06b701b240db80db62d5da1540154e09e6426909cbad5b0ee1909e88a6b081e914c854d8150092a05aa846b5835f80db4565104e5a123909a406ca5e32235b86dd41b240db8048e5e322110809a54eb61ffe5a96472b03ae81f4c0fdf47f581d0112ac55fc03ef34ebab9e43ffcb4925a8c03fd01cb00ebc0f8703ea01e85a75f5ce20802da77420a01158115e091603b203a5d1cd489562c1e34eb81d9686502c4334ec4167e4ba669c182f2cb26e1d3a0802da704413010e810ec048c039957518200a2dd9b4c68aba055d81ef00fb40e7a6affa2bb8a75c53b843285487831636955a75c588743281696514ac0a5703e5158dc73bd695c0e895d7612ac4802a947572f03f103dec1cf6da4d44ab031380ca150620fc40e7b44ab136ee9e8c3ffc0e5c076003e301f581fee0fef43d121d09a11c53af1f7f0fff2a4d968d4b46e85f2039701d82cd4d62c1179768d21fcd650208028fff2d14a105008ac08ae0457824580ebc876103b2597d85bb218b11ffe53b12cf0a17300c720e5e03fc357a4b3c40ffb69d70148076e487e06ae9034ed0d3c8d3e469fa3dbd194c06540655819580cf2068203440359c19f40669067781ac40d02123f2cff966681d0c84fc2cfaa669882141540155c0aaf0743367d51ad48d6b06d5026ad12fd67b60802d44b436021ae00dac06ec04d5b3cac80dd4ec4aac6d7325c9995e641ad484d647ada35ac09742e531e5d0650b355062c47ff94ec4b36cd9aa464b02ab80ca00c9e064d81fe80e580f8703ea018e90e128e16470ba35ac0d7006ba06d5035bc1bfe57385738a17a41a76869e469f232980ca80cab29be81a2019f40669067781e85247e505247ff828ea9b8c3ffcb362072c07fb34ebabd4566bc1ccf621e0802d3ae2bd123929104d5cbe189d669a0f8c0ff72c690fef85bb218b11ffe599742e6018e00c720e5e03b081fe11d0c8956afdd040142ab152daaedc18b11ffe59402cc4a31bc0e64076403fd314fd0e0a8d6b03648422490061d1208028fff2cbe2105008ac08ae0457824580ebc87602c5822f2cb26760f21ffe53b12ca183fbc0e580f8703ea162c1179659445738a17a41a76869e469f21a81194c06540655832bc0cc80688067d019a419de06b10657048fc5ca8120303a0a3ffca76204fc29be81e85b294541907ebafb15a17a86b80382a383d1c2c0d6b035d142140dfc0daea0a50fff028f028e80f5887b669114d0287ffd9398200b6435104d64ee1ffe0e56075d03f7d1fd76436b1c0848cae41572f1f7d572f1c953d4f461701b8188c6315ea76253ae1738a3b2d1a768d3e43502194014960ca60655832bc0cc806690657164412406123f07352255809f85913428f028e80e9c8e9f6c7b9213d0d700dce070b15162a34550640eb4bfddadcf0e8e42551428ea2e563bd0e520eb703c101f441f4c07f207f515925a75c0fee43280292cabbc8df6437e235ac0d7006fe036b03838a16a1d0216ec8df6437e235ac0d7006fe0707145e6614c1001b1d8881ab04158e045c381f240fb2577b03f0b4eb80ffc8650052583a1d12ad50be0800d8d8440b038f80e44577169d715c80733563350b8407c603eb16344ae5e3efeaf6ad3ae07fd21940a9421d0a0c58d8c2452b0295c0ea20f7703de15a09a75c0f976bf08e77ac5ba2bb8b17258bd42acd8b2a9d7162e9ae7c3edeae415c3e0ea853d4b0f558b543aa576fab0a15cbc0f995e72ae4057c81f6d57612c41839a8b1548ef703c15808874303ffcb14607fa07c381f501fbf5f2a0e80047e6c4b212140ea207540763162601d94d3ae2b97d3d4862701942b88c2dd90c5887112bdcb4eb8b10e86502c45a306818360c6faee70e77073d15ab9155552821f2f56ba0eb4bf24435c56e787ff961d90ea20754075b83aed1d7e0ec62c3cd76fab900ecaa9d703b290ca1513e08028fff2c1da105008ac08ae045781160122c091703a481d790ec2076404ab160f115dc53ae2493a3b2d0ca058460747351710a4c06c54363236390d908d6b06b701ae01aee06e2037f01c101bdc06fc0384161240b7485b94847018b19a38f12e16ecbdb828118b9f859f81d6916ecd6e7435c037bc0df40dff07070292e85cd5cbc757418b1b0708638b017062c47ff960850b480b4a03c103e981fbe8feb04ab15ed9a75c0fee432802dbd1bec86fc46b581ae00dfc06d607070292e85ad607d1def5ddab01c89562c0db1f20725d603caed8d3ae2ba2018b1b0248a56052b81f2aafed56b90ca04fee88c50aeeaecb0fff03fd03e1ebe5d601cb0028ef707875776871f01c881cb657e069d715cbe9ebd5ff10ea807bc07d715f22bf055fdd1d7e57d269d715cbebe4c18b11ffe57c82bf6218e40ff08ffb44ab0194009f854ae1f9d57ea44abd779831623ffcafc08a56052b81ef01f0e87ca07cba255aaed43ffcafba07faaf9b09562beca1f68ae7a3ede9fdc57d66b9e8e66abea35cf47db54d7cae7b56ba1ffe0751075da3b18ae7a3b2a0f080fa703ea15deea1ed4f501ffe57bc42ac83aa81eee07d107d3a3eac0fb0073c44ab013f287054eb8af6e577a2bc183ababdac3ebabbf43faebc343ffcaf5c872903c103e981fbe87f2ae670fff2bd422e181fee0fef6af78fbfabd323bdebbac3ffcaf4407d42bcb0fbeabce238f80e44073003923453c725c2dd9aec48b9bae7553b1282d950da9efc18b1aedc0fff2b97a1ca41d6e07c103e8d76dabc4218b10c6c0730076301f22bc1d486cae5e8729075b81f06bbc55df8aefe572f43e8d77c848d572f872383aaebb843faebbc42bbab97c1d86a60c1df2a4dc3ffc1d755db6a760572f1df50650ae2107e84525d06fab97872483ed5614ab9787568637572fab248fdf87ff83ef91f3407e003ef03ab80fc558e616ecd76245cdd72fab0a56398200a104412340e5eaeb304f604f714e3c8e5550e873dc10051ffe04120413012300e5887310399574983892255888c2574b69d715c647254399d14971f4aae8c0e4a68830726a9d715c80733c391c1d5607bc07d301f68a7708e7a432854a187f721941fa755925ae5e1f8a1ffe07f803fd03f7cae4c3efa1fd759260802b93328fcce8a831623ffcae4c8c6f039901d900ff4874444ab4fec87ff95c7d149c0e3f03a915c4c7c34292eb5743ffcae328731076381f24ae261fe61ffe570e439701d800f8c0fef5f7614246b42d5c3d1497519e1ccf56ba1ffe56802b5da27b813de56fc039601d781f0e07414795a1e85ad0a86b80360036589398492b7afd04016b6d15bc1087408760246038d90e328712444fb372c12ad5ad2adc656ec44ab039aaaf2d37211d348e9747353372e22ec18b10df80e1625de910483162295814ae0a5a0753039dd1e6e879044ab3f6fab6b21c801d4c0779a37356d244ab01c481cd557a2ad9a51bb474d23a5da24839aa0802843a043b021dc1c6c871943892bd751afc8d7f4360235ac1adc06b8036e01bf81b6c06d68eb904016b56a1044086c0e2707170391ab2dc35f90d828d6b035d01c241bf52416189d57c21ffe56812b5481d7ab2941005ad108456022c024580e920eaa03ac35a7d155510baad369006470b21ae2b4c55a45a29c8bcbad2b06d60376037fe8eac16a0158c0594603f0aff8765b00690d7006fc070b017c0a8de05a82007d15bab42157d4abe9417a1adf59b20ea2077907bbd64987ffd674827b01558155c0fff2b3b159c9114c0e2703a89544475dc3ffc086c0e2629d90e5787ff959a91c5c074903bc954443c241bb01bff58fe1ffe5664472303aa81eee50ef1f4f0fff2b3022458a1e21d7a16ec8fff2b2a21230a1581cb208028fff2b2a210e80878072c6880872687ff959241f0f47ee08028a6b02210fdd5fa2435bc0da806d606ffd045ab1ca1f79abbc8df6437e235ac0d700d6a037f01bb0977e54e6457fa155099ba85667c975636690d0f7b84ab4531aaf4d63485e5d5d2ab10357bcac448c4e029001f711cf68956027e149c09ba0466326dc24018179655d22a29a14887b3556b9149757c6ac388aaa0255157cc76b537201dac8a4a073db514d09f851611706c0ca8200a2dd91ffe0aba055d81ef01f4c07d447cd21f39ac020fb768aca2f2c15f685a8037633fd90d71576e0ca0508f805f0e7a44ab4bf0aaed0f978316216901694074044ab15765abd82dba155557ce155754460aac3fdfabb755ae43285467a8a614868abd542361becbcfa977f51b71f950c9aa9c904f604f793721155409560844b4ed1a1e639be0e8a8a4ba831062c42d202d2a8adc2abe062c1942298c13f0a2b68df6437e235ac0d700d6aa9cd55d04627d5ae8200211f9a76255a744a302aa80aac09560844a36590d700d6f2ad5a14e4ab5cbb726aa8034ed1a7c8ca60655819800cc80688033481ac41534d51c429901225119604794477a20b822e43ff81f6e0ffbaa270e8603a201ce11cf52776ab2ad3b12a8b2edc91a768d3e4653032ac0d1006690358848fc7cac8539054d354710a6204fc7cdb047e69d895550aa8c8bd71db9217a01a768d3e43502329819560caf0332033780cf20688033481ac4195c123f2abd2232c09128a2a054d214caa8e4100108fc8b7669d8811e511de882e040da1090aaaa8538053b014e80c688489445b0247c0970101e030f1558caaba8b9b9fdd0b76431622fac17dc0f46605f8e86aaadaed2073d5556180e046f21cf7073e66dd8e50c865d5541747414e4aa3655476aa334ec476e48d3b469f23298195606880358840cd811d550aa9fc3ff81f6e0ffb26e40fc68358a32ac1a7d545e0800847e69d89545976e48d3b434f234f91a7e86a0465301950195606560657819900d100cfa0342019a419de0681065702a6913f4551c4298814c8135c04895767a232c130e08ef5efa0479a9d8b023a9d88152009483eb11db903ff81f6e0ffbaa25522426e4550b9fd88ff4d0d7006ec06ff92efe60fc3f19a9f2543a427e154109b70ce1382d50bcb1738a34ed0d3c8d3e46530195019560679067d01ac6a7b413d813dc538f1e95543a427e041250d700d6f036b037fca778d3b1055584019a3d23bb40384a3d29a2c61e620802d4ce16ed040145bb34ec4192c2e544358a32ac1a7c54c507fd83ff81f6e074544ab1532d17962e7107e3213f0209286b806b781b580dd80dff97a74db86a63013f0a7a2d22397dd04fc97d90b766a562173014975302a4361f821d0c8956027e152e40fc0ae712a593c238200a17c0208486b806b781b580dd93a2a15dc5012459f8f34c7ed416a089ee16ea16ecd49e45cd81d1112ac0a4b027e114fd83341c1612ac2e96a8530a4ba90f0e7a0525d46285259521c1cf5519e08028b7647ff8257812be0e2f03a503bd81e0e078543c403c5ca90c8bcb2a402155015540e6e4824a43a426a4255aa28552081e34d3ae2a3b0efb83280292ea39551c9155c0650080323c690e12d3ae06b583bed1b5551d6a29c3bfa1dfcd14e45e589a787372255809f935ae0e0a8e0f46b581ae80dfc0dae06ed51d5974b9104aa31a1c49a8be0956a8bd3fab2a2f213f0a0f01cfa09f81c4aa852c7d20e250401422b022b88ef23a3a90b807066435a35b80dc111961d5c0e7b427e5433827e542984530389c0e68895688c504524228ae3f1832b390a0d8a8d8e46b581ae00e120dce93af06cc5f2f235dc0e1900121ffe0fbe690cd439a9d7074587ff83ef9a75c3fdaa7620a5f0308ba3ea9e8a3138a8528e8747e7b01c57c5a06b8036b0383a85ad4d7ca830855903be0fac839e550697d64840145bb2257812be04b0077f23ba98e6c3b9e1cdd4dce167f4f7a08028b7669ed94f8115740abb055f02e780e44075403eb0207c0b9053ff26dc350019a2ed404035c100c07cd5345d0d700def037d539ca9f3076a85e59345d5d7006b806d301bb01bde06fa070702bec18ae8f9a5738a34ed1a7c86a04653032ac195e06640334832b8185c07a869f2d3e19fbd0e7aa9d894e702406123fa6d553a21cf54d6ba7b909ae5f0953b120ef44249fa2cd1783bd03dd81cecbfaa82a50400440b14eb839241001081853ae0ead4d6b29da94ee0a77887ba07d503ebc0e788fb643e62326817ac53bd42d094ef913dc09ef03ce2fe7c3c8d4ec6877540a03b4d4ee5a75c416a1cf7416a0e8b055907cd34eb87dbc2bba9d9d42388e55419a82f546ec725c1e0685054eba9afd4e2115dd4d3a7aeed0b4435c036d90dac0d6e04d3235fc0dcc044e4278855883b52b839785c84d6426d0286825f418b1167e0f9f5f9094e4c0b748b2746fb21851724c18b10b5205aa2859863a87ff94e2115540aab052583fd99bb61d161ffe537d07fb21d1512ad4dfe974cae7143502fa6a013c1fa5842d08821ffe537645578feac0e82d040581149cca9b814dc90ca050770e7d0fff0e8348f80f6d5040435c01b001b2c0e1620025369828f3f3f9eda2fdf8247210057b2c5033047da23e97a8689277b2f083b7b770fff04ab838b80e920779077b81e080f088f0e03c501e310ca00a4ba69f04015f28211b180fd41dc3bf43ffc189c0c9a05eb14ce912ae0e2e03a481de41dee078203c223c380f14533e44ab0736839b21df98f80303389910fff285014c99182e0e5f039883b1c1e2c07c903ec83fa80ff807f9699481dc1095450ad1d0f05a126dc22558743c3ffca62c85f2039701d801e1e07c603eb01fc81fee0fef698c03b79a0f41d0a095450ad0e850fff297914bd5a62089172959075e831623ffca60885a405a5039581e0e0fa607efa12a80e8084fc831d0fff295901cb00f0a0f8703ea01d05974c84a9059f03f5d09f80a4a1e8894811ee4c3ffc0edc8edba5650474029001684a0f40fff039a01c440e828740073b81d100e240e760743039a8a5bc4db8439f242256bcf48021ffe04f604f7027bc152c507a287681d050e8011ca4737a39dc0e880e6a0389039d81d0c0e6e295981cf90e728a470533812e80c5885a8295b12e58200c38a75e6d214f80a8204440231018e9125e8618036721ae1f3e442250d92cb941b2d4bb8916b522f695722558095439aea4f48720075303bd80f7807686950a2ab80aa85011459f01f01a054423a1ceec927459f01f01a5308aab07bf22d7c0b50fe2a1494502e7ea3040145bb34a0108740876043b838a90e248e36438ca2928089c8d7e46bfa1b011ad60d6e035c01b700dfc0db6036b3f92a93eb42b49b7737721cd68a4a26de3e4ca93501c500ee20e2a076f83b381d1c076a26dc349b9dc5413f08d19375a1cd68ed742d410d8e6f4c1005a4ba5249422b022b80ec20764292f22cf80eb48b5f05252deda4938e6a8200a10e810ec0e5e039914958924e1c4a167c0e4f43893118409f804504316235f90d828d6b035d01c241bf52efaa4685242438b01c881cb6071166dccde7a91d23eb80f9cc0ce2038b40410d700a4aa461523743c4105a47375407c9b70cdb99c110b7645cd81738149540fe1b1cf42e1dac87e0075703bec1f3407e207bd8392809544db926f34d6684ab07459e69cdd08382a383d1ad606ba037f036b87c1cf0dea2de3f3aa36e3dfa1ffe52130e830d9606e703858a0bb275e1ffe4ba647e5a292ca41a04fc93bf0fff0557812a49398876e46cb22cfc0d703f241faf51f36058835f920caf5169c1450c1073f216a016bf456e1ffe51ea1f970dd64376235ac0d7006c9036038c28200a114508a4b8c2444b81b2510548d6b041dc19da8e651e8827cc92da8e783ffca3c4bfde435c0365a8e6c3ffc0e82bfde435c01b00a37cc48546bb235ac1aee0daa06eb01c0016eccbbf057fa2bf913568ac797810fff027e0741a4e6074182aa02aa8a3848d6a46bb235ac1aee0dd6038012efe03bc3ffc80e486b803a0a1b001b2c40aa080351b828bf23dde8dbc1de68bf545f9123651a3455582ab8155e065007cbb4539179640a6435c01b001cee8451422921104a2608d6b06eb4077a8c683e5da29c8bcb05631006515fe8aaa02ab037590dd88ddb46b581ae01aee0d6a037f01bf01b5e4dbd03d82187a838417c014964e2028c42155a00cd45e11bac8dda46eda35ac0d740d77037f0383c1b5ef636a2f885568131517a20284075855740989ff20c568200b449915fe8afe46b5815901b54082a442f09ab85bb218b11ffe0bea02fb018e00c7207f8605a14589155c44401d0d0d6b5ca705a89feb0d6a5e74823e911f6ce2945574e5985b722abc2db545510ab20eaa03be03dde8a7d453912ae074903bc83bdc807501d6a28e8eab03de1419998488aaf171d40c5a89123a981dec514244ab0e77873ba13f088a08aab1fef21ae00d8006fc0229211450882513046b5837580b500ac605b7216302bf410051ad406fe2893220a9977e0ddb4216035dc1b5e26ae1ad406fe7fdb088726e5c76d8200a2dd9a214895e04af81c580e940ac6288aa2abc155405561e28c0c5a038b36e180ce86b8036b039b909f809a6452503b390b41106ea20e8e6a44ab442ea01d4dc88200a1048104c043a021e016a0158c058546efa1bc10de28d6b06b701ae01bd406fe06eb837bc7fec2bfea1e0365a1d5cc42e0eb106b87bd740751f370aeea1d94ba61cf50fff2873a3c381f5650120ff10fff286fa15640ef807d107d3a1cf176bc3e6e08008fff2863a255c09580ef703c101e110e6c877e633194334200c0eee451d8fedd14943fd20ecd46630803143200ecc85207fa50a46720d0fff25d301d05974c07400388cdb88735a14808950120383bb0c56462ba18880c41007a7d8ad02305cfa188a820c13f1ec6c27dc4e7c1c250e188d6b06bb837d80d98abea9b7340a20e4cc07a435c01bb01bfe4bbf057f22bfd0ae1417e1b1c86b8203d075887ff816880e50072a03ae03c180f8407d003e903f790fe20fe703fa14228a11a3eee0d7040c57fa72e3aa0e3095697514dc845550155a03042bb8a0fc0eda42551420473fc35a91aec8d6b06bbbf01a814219409b75409a1cfe8956283d141e43fb42f5a7f6c19422314292ca0e286b806ff838387f541089801740c580e33ed90f810650031521c151c1c8d6b035c01b240df840c5211b040145bb22ae815760fa607d74d6a9dc8840185638b9f9f75cd1884a502538247414b81534853c029c818d1715405fa030885ddc507c3ffc135684d666de825f87c1c07b643d6214e4153490330297088ac833c1005a0803d4a4832457182f08b3b827cc206831623ffc18dc07fa43f4340d47faa05a805b722d7e803419409c4ef13ea062bdc420fb3dce1ee20fa21f69c37397b8e86b8045fb00086fb2fd8037e4292809f8f9320fec909205eb4db885bb230ac7ba22cae09f8f08e1f9c85a8280a22d7c16dc8df6437e235ac0d7006c905253f9387ed22cf8924e3a1a924e39de0ab20722077b81ef01f4c0fae07cfa3edd17ac0b3e9b710b76431622e6c0b9c0c17060d018380f1407d807fb83f6d1ffccff8204487e2857702f5a7f84b98057dc2dd90c588bea02fb111483f042cf8924e1d129fd81d120b432e4616ec862c460b830681836060e060f01cc01d8c078a03e401f600fe80ff705c793eb80fc4cfbd27e9813f09f600ffe45eb12e99167cfdce08028aab0557019401ffc8bd625d321684167c077147eda23e97ab4bf980362a16c408a2845246b581be05c14885a167704fc272893ec01ffc8bd625d321684167c077147edaf34d15563d117beb06500525c8028577139800ee2cee2679513e4d1bac86ec46b581ae01b0c06c9037c01b000df84f9b2761a1239155cbc220802848a27a6a215c8f96889e4557012582dd53da89f1884fc08212eeec0d700def9cc94f85449d824f80b728dfa435d01b05701c1005091c86c94365236591ad60d6e035c01af81afc0df606c3835bc0b7285ba67b721038085c085723e5a15f9113c89f79dc304014238a20a90b34b4c2192c0550055382aac155c065007ff214809ea68d6b06bf01bd808a2845263e5824ec9ea8048e4365235b81b0e06f99e9b09279cc90d6a06c301b880df04f4827a6101ec238c100510b60518203d8472849d824f808a28d7f4360235b80d7006e0036b13ce911bc046e07eda18783dc410051054899f2795af73c1fb688e642d0111ac0a3087a44269027b881d4050e0f5d4eaa0803040145e593c39154e0aab055713c750914093b2761811459d624ecf84194f1a46eb33914376410059d624ecf0415235a99cb22ee306b581b441b540dbf276804d68200b3be109144ef9057f210b89e048d6b06bf037d80b7484969df50d861705011c50b3405b946fd21ae80d8204fc08a54e2f0dd94ef6427e4ec38200a2bfd15fc842e2774a35ac1bec05b9449f01668091c8471506906ca8200a35a80d92082a42472f0d0107c465209f93b82160e11169dae8d6a46b5835f80dec045256f921258124e2caa0802cea842a813ad89d94082a5e1aae05850f04be8200a2f2c15fe883e02103b8c9e1a8100508a4883e041d82cad6a4e1bda08028dd646eba1bb11ad60d6e035c037b80d800451422931205107d39b25e848d7f46b7037b8800c1fa208028bcb057f2216810bc04514ed509ab857fa108026b441090d7006d606e381bb01bde06fa274213a79777739920802c00620cd8114508a4ce974565ce6c8200a20a98902842c0225022581ad6051a04d3212395de286be02720445857fa2bf9135684d6442f01080415428dc0a9c4e684364a35ac1afc045142293390917960a4b07ff23268133e0a4703d7339ad080285a007eda2ced0ae40afa0415220ec595d2ee40f48b0de0fd14e6246b59398c313a85aa78c13bbb313b0d7e06fb103f8525138f9155c4e486728823ed81648d6a46b7a35ac0d700d7e06cb011459b24114a0d8a8d8e46b581ae00d800451422931f2c1276b82a11f486c546c7235ac0d700d6a91e70401457fa2bf9107d02669c7804fc78d14e292718023ed9c5a08fb427e0bf3d777606c1424721ae8127ce1de1b1c86b8027e10428364a35ac1afc04fc5f9f0d6a4860407d870721c21789a86b806bb81bf00d90f0da16ec8d6a46bb2f4e51ad60d7706eb01c007c2c0aff457f22b1c178e2e7e0ca04db92706a16849ba090cd0fd307725dc52433476bc39ad0b421d169c0085540525137710b420b3f2692313226f2d37cc9bf08c4e26f0a2a780aa44de422988e6ba5db039ad0e8abcf8059f40d182d082cfc9bde4bb60e8b3f0f5fe9a1ae01bfe0e0e26f4213f1e69d002c7e3d05a90aa9376679a63f1e7ca80745629f07e9a6ee2f9310a4c0745626407e9a0b50e6b87a53132222ecf8dd0d700d8e976b062c5dbe913dc847e85b945ab2e1aa6e6a1684167e1fba1f8c85a01f750aab08032b979ef5d000408028b7646b781bb01bfe4bbf057f22bfd15940acb7fcb3e9b09ad4db91cd70aae7dbb0aab7d030aab7cef4d6d464b02a9c15560aae0803219400c9c0c9f0384a38590e188d6b035c035dc0d8a0daa06ff81b309ae64da243a43d02a6c9a27b813de0a9602a5135d09aeecba6073b039b80e8a8742073f847291d0f35f680a93646124eeef29afe4d8a66bf0e32c0e844d78423a4d89a10b074582900fbac71960e762254039ed0e7c920320ee8433473f4e32c743ce32c73fc39bd7f8c073965dc122d47cdc39ae1e768efb1db80e7b9737beeb8200a2dd915740abb073d32e9a5f8530749ad3358a78a3345e80f03e6a7fa686b806c74d6585253e4c873d039b814952ed69a3e8a3702aa03a1c0800cd42427c02a58152e0545073b01cd01cd68e7f03a10148814960a47039d21d150e72cd2325dc0e279916a41cb65e42211c084808ef65ff014143144ff4d0d700d6f0376037fc1cd68742039a039d81cf40e6e073f934949a560a4b052381d150e72c4a8223712cd40e7cbfed1cf70a4b03a2b12a02406073e603a8e7b864d0292c3a2c3339195e0d5e264f86288737039d81cff346e0c80ff6a0e684cfe66878e6b9fef837380df8110442dca18b17fac915c4324b0268290028e80a3c0e7a03a2a1ce90e72873e5f16901c520fa06b807070315d18ac861606152e68874381d081cd6ccd4473d130bc0e8a8c9a2674213d813de11ca4737aff640dac0dff1fef039ed2406cbb8039ca299dfe3512a024060e7b5fe9a1ae00dd80dff266eaf92d977e056615ff040146b781b580dd80dff1f71820a9977e445e13554c9d427b027bc152c0a9708e532ec81cde8e7a2664930a83a2d072c0e7284ba0533932a4994a047a423ca1164996c8ca60356018a1183e05104370aa4210d7005417fad0400423f21948199e081b5f8f82328119c0e7e4244a1ce9123c053e981d04014415820a90995327a199c8caf06af018a1993e3c650e750c3b6f3d10ea7c6f040166181315910560e7a03a2a326888dc44a8261c01ce17c6e86b806b78371c1054cc7b491fa333d0cd28cd64653032ac195e0d4b035401ab01a7c0d6603142d77c0c68bb73032238a5a0e5811e908f28739422d0119098c88ccf4334a3359194c0cab06578352c0d5006ac069f035980c50b5df031a2772d0c8911b208fcbf1f0244a39f9093008cb039d214f813360a3643120f9585c4a3ea9091d040043a2a326888dc44a8039c2206d98704c42491fa333d0cd28cd64653032ac195e0d4b0356034f81accd79608f28464046701ce90a7c04c91f1ba1ae01b8e061a146d066446672e2a0194c0caf06af018a17148dc1a1cf43fd3435c037fc1c1c49047dbf4c270e7d0dff070710879f16901c50d710ca208028b76455d02aec0afc3e6a15fecbca15fd040145bb32e9897ea895f025801d200ef40f06078783c58981ec169222147f384cfcc0d98850558a22103c6909f80c9a0824a1ae00dac2e6f42a702928148e0ece43bb32ee497ee3baa0d588d5e4653032bc1a0e0cce25dd3cde877f300b9f6d4100516eccbb6455d02aec1f3484fc5c790a4a052587728824aedf40d700d6f037612f580802862c5e6daf35116cc05b2031d216b0091c86c946b581af81afc04524228aeede05d410058a56cbad847f0aff457f32f3908400bb77fcb040165e30135110bc20aa0802cbbb16ed04004417aea885bb32efc15fe8afe426a2159817942e7e7acc2dda0b7485b942d4ae1a82b83e20828108ef84f740ea865524316367413f20b552410920ab5e77cdd0d6f435c0ff5922b8854160590b570583811042372409a0afd04fc1fef904987ff82bb897228c17039883b1c1e2c07c903ec83fa80ff807f944ab013f07dbb05aa7ffd02fa0e128e1646b581ae01b5507aa1ffe4b8242f901cb80ec00f0f03e301f580fe40ff707f7a255809f83edd226407e687ff9249c0ff007fa072b81cb01d76075e03c283e181f0e07d407ef03f7c93ac04fc0200a3ffc93cc0ff6464d127f0969e8a9f0254927310edc86c94365236591b2e852006b5835b80d7006ba2254035f81b740d6f036c8480c88dc0fcb43d0a226c113e84410443820a909b0c29a0c588fff2551a296c154e0a9b259681db90a4044a80901911b81f9687a16331907bd1afc8d6b036c12cd40f588a6a0533818e909b00604817f41ad245aa18a1247ec46d03088565974f448f21ffe4ab903d6228f81f96c1ef46bf235fd0d808d6b06b701ae01ad406c9036801b780dc40dea038201b900de00dee0703836380dac04fe0200b2bf59604048e4535824b814dc0494047b211b011b6082a42c902b3c93b485965ef311bb844d0235809448b6a02da2f2687ff81ed96bf4062c47ff83f2d8cc641ef46bf235fd0d808d6b06b701ae00d9206d006d381ba41bcc06fe070f01b480dc80d8e036b12b55123c0a6b053703cad0c748c87031a218440bf4062854bb235690ca80d37169f0b7643162123911344ac604d3226ad0bb00b9f45df8178494d48b1e429b02da831d52b1118ecc08e08028b764316218e914de8b6a1dd02bc69094485e202072e0c87ff829a80a680fcb43163198c83de863a46bf235fd1ad60d6e036481af0091c889a05b50bc6909780441045f02b3c210d28ad0aa04a5247ff83f2d83de8d7e46bfa1b010d828d6b06b701ae00d740d6a03648369c0db006dc06f301bf80da40db60378036380dac071025340136416ecca7e42e312a048ae8269a16ec85d822ba09ab85bb22e7d23a4ca791ffbca6a8200a2dd90c5886051fb10221c7740882a44e722efc0bc2089702fe02c79191e19460802bd12097d0b76444d9277594c20b9f4603817884f542dd90c58860502eb01760175e3fb504d321360099440bf5c7481810161c8c7e0ca30b7647ff81db90a4044a80901911b81f9687a1444d8e9f583de86b806bf235bc0dac0dbe0370837fc1ad649dd651d311ed099240da1ffe07b644ff128bc0f58b5fa20d6922d50c50923f5e83b6f085bb2fef8904a2f2788d30fff2505a11d00a4044a80901911b81f9687a158290eee9770cc1ef45ad031d80a7c0d7e46bfa1ed91ad60d6e03648366c091c88862244024bd0f5884591afd106b488491aca1ffe076e47ff83f2d83de8d7e436021b051ad606b8035d01b241b1c0dcf24f2855887ff828dc155444a824fb029283b743ffc24064939452381488247e87ac43db2333d0cd2c1ad1afd0329819560d4b069f43248525c9e3847d2f78e221d2781155e3e5e93993dc96331900124edc1b581bff24b67e7907be14debb4404970b0ea002055887ff813d813dc09ef054b02a5c0a9407a14795b24e64e54253c1296123a16ecc9af454f82a98129e094b024721b250d948d965f7f835ac1adc06b806d501b681b740d6f06ff8fed5925a85d61c77a1788177e11d244e389e69ee4a221c932885500553924ac0c0a089b02272f9e41afc8d7f43602ee811ad60d6e035c01b700dfc0db6036b01c088eb8bfb55ef3017c5138e474a92984969044d8100516ec8fff02272f9e41afc8d7f436021b0577408ff646b5835b80d7006ba036c01b700dfc06bc06db01b581b9e475c42ac2299c138c11d543d624748099204ca05cfa1ed910548baf1afd010858d9c48b5045f876e87ff82a6c0a80053e02a081ed9926086b8036b037fc7f8c492d43d6241f41fecb5fa2367122d40edcc9500227235f91ad606c91ec3848e8200a225809e230011055062c46b5235bd1ad606b806bf01b681b960d96070b011390898048e4535815610a8204f0031d217f04e743ffc14960a4a0523814881fec876e43d6324283db41b001b2c0e167de509ab5fb904d686b7abb8d0d70048a5ffd0956245181d600fc80e4b03e701fa01d5e0efe07bf03f381f9407be0393123f1146e055405558292c0fd28c9a2484a2a5814940a47029103b5d0f548f676367c8b5a2540e50c91a80a4a1daf39d60c5907094386235ac1aee0df60366016e582a016ea133e04fc2478a1941f59c35bc0dac0dff1ea52f84de1bc1b001b2ce30a0fd28c9a246f03d9d91ce89ff051f0e32c200c48b4835d07aa64688fb74728648e1429048dfa254123505c2c3b5e147638cb08031232d13fe48d122540e50c91a83e4c1daf0474090190774865c27b813de079e4793b22e1771107b20f54b5fa20d7227b813de0a9603cf23c9d8d9c48b5076bb22e10d700d6f06c70c1591afc8d6b0364be6e83600bff9229c114a2407072e0c5889ee04f781e791e4e853e02648ee190a6c0a6b1837018e95ffc848e435c02d9c0dace3e208028b7663e4a28dc90948827020a01158115c08af048b0245c0ec20764027e121f01d968520051f028ec1d1c874e474fb1de90d8a86c646c7a35ac1adc06ba037101bf80dc00dae243f8bb985cfc2dd912f42dfd09ad06501f9103a391474051e074fa1d39909e86b806e70385890b8486b45ef025e888cabfa009ad0b7645cfa1bf91bfc8d6b06b7036fc1b8c485f028ca156114d4b9a20c588a9b053fbdae831621330188c0bda028d21b891ad60daa03828269d0c528c2a02862e0285bb21b841b8e0dff2232c46783163207d14ac0a57029601c801dec07bc07c701f2890480f974290028f81476076847a721ec109f8483422e4a44d4818c2dd91ad486b646bb235ac1adc0d7706d5036fc1b8c0700241282e7d09983f70135745cc16ed0650027e0fd451b96c6231b9f0b764316320310b980b9a05f582fb80c700e5e05c7017289024865089010ffb429003b7d09f844c842a8458c85bb218b18ff48b9b02e7031b80e6448014328013f07ea6f13e1ffc852003b8a13f08cc644c842a84653a3f5219400802c7f123e0210e810ed11861d9c85201e350e56078383fb90a400a3e051d8b7f076dd1f991cac0f0707d344a78200b1f7d8fc2843a043b47649ddf91f59f1e51f6c1d9c076a071544808290013f08fa440ce2124c2418200a2dd91576055e8a470401420902098087408760733b1de02284100510ae11468f7c8436071301c581c7c072203948396c0e611a2e155c459d200d040163b611d4d104e0414045301158115c0458048b0245c0ea4075c03b081d90103c4797464b02aac155c065003270327c200c8ecb4384a35ac1afc06c523cc912a08f389203047b0e8ea3cd11de8747411d21d3427bc5eba3a5e86580ecb464d013f08f04405c074731dfc16ecc1dd03ad301e90b500b5f035c037bc0df40dff02ca2473c159c2e7e80ba92036254227b813de0e9a474ba221e3b6c292847b4149823e435f90d8086c146b581ae00d7406fe0384838381bf4107d5d31089b8ec70401421d021d80918091a072f01cc888c204fc0228235f90d828d6b035d01c241bf4c11e16ecc75505cfa265809e4c03942a73f8e85fb825dc2734100516ecc69b427b027b813de0a96054b91d0115740abb02af01ef01f4c0fae03ed03ce922bc089b84c3040145bb31ccd12bc095f077b03c1c0b920b97239a0eeaa107a11321e451521d3ec2dd90c58c6b12393a2fa80bec11500229235fd1adc06f002d40586a38282dd90c58c70620f991bc918340c1b076301f200fe80b8f05cb031a818d607a44797ae9f50d700d6f036b01c081c1c470d43280292c315410050c0a420002f8918dd14943b8e7d2140d70c594701237aa29380f911bca16ec862c432811bdd18340c1b063781e9174fa8a4b784b423460f80790831631bc081ae41f3080342208200a2dd90c588605063783b180fe80b8f05cb031a818d60ffe43d223cbd83e639331d3ea1ae01ade070202f891b19099204ca03dc220a912ec04d645250291c8c6e87ae4901ad7e80ca48cae4653032bc0d5806a003142edccda0413517d2084b1025d029280a4407ae631ba1ee16bf412034329232b9194c0caf034101ab06ae606a017da8edcc31a418b10b480b4a05a583f981fd607a047952221c16ec889b0228235f91afe8d6b06b7037980dfc06f002c721619180eee8e0c58c69242d202d281e0e0fa62253a2ab88c4a2dba8d148a4e03bd03dd80f8a07c88d174663200d04fc76bd456c464b0154015560aae032801938193e4632632e21d441dec07bc03e103e5d8950120303b4317291ad48d6b0362823ed11f4846402d40fe2908c03cd245ad82d7c1e9c857803e02f7cd0d588ca6069781a65eaec1c250e18ab9946b5835dc1afc06cc846f459d230f840288c68463862540480c8c6ec59605bb218b1726641ef46bf21b011ad606b806b5036380e04464345f582fb8171c05ca8b19040145bb21814200c8b8f05cb017c47d2084d6447db12bc47d43fee10b418b10ee20edf0c750ebf076310068316315c08c4c874803a881d501d7e0ec6031d21c251ad60d7e83df099f8c050df646fd235ac0d740d6a0360c5c98200a2dd90c588aba055d815780f780fae03ed017200c748709438521c311ad60d6e06bb8377c1c0c0de703661181516ae0b6b02472226858d418140b0ac2620b09062c62d1229681dec07bc07c701f281f2ec5ef03b430ee583ba089b03e02114516be05a80360ab2c85b7516f01e6ec5ca46b5235ac1afc06c50229221e8110e0790447da16a008c03f8a47a722d7c0f80bdf34356235691ab68ca6032a032ac0ce00676033e0357c7230867a06a383538892e896b203d097a183e04d6a2e41126c200c10050d8086b806c7023e911f688bf04152411c11b407b0430f07c08200a2dd9113640bf4228a301c1afc8d7f4360235ac1adc06b806b501b700dfc06bc036b013c9173ebf7202650135910548baf0220822fc210c18b18b2e8fae03ed018e90e12870c46b5835dc1afc06cc4169459543c4405485bb218b18afe8beb05f702e380b940ffb62c1307bd817e0d7e4360235ac0d7006c906d3836388ae8fa421dbec46e205f8f469c658401983de8d7e4360235ac0d7006c906c70f9b886dc1dc6080288fa5eae0216c4cf43c180f8407d21c65900aa2b423c180f8407d2899f062c62a03155914ac0a5703a883bd80f780f8e03e5013f08a620f97464d112a024060768452544da8200a2dd98a4e0b7662680100516ecc4cf44af0257c1e2e05c905cb901c50d7006d603810181409f82e6f426a2292c2f8d147629d4f13c7ff50338236888861f36048e8316314c114ac0a57077b01ef01f1c07ca07cba13f2228d14a409f80b76612722e6a2644114958bb08fe08028b76455d815781f5c07da2220903388080048e444d02d9858d4100516ec8c4e064d112a089ba44f2228622aec0abc075407d701f680820076a5713213ea138c100516ecc4cf44af812c00e900788078b83b39883cc02e20ee813e80f00908e444d837e909e486ba02a701b06123437d91bf48d6b035d01b06242c100108028751077b01ef00ed0c1dd223f90ee50f80881b427d0226c211c842206fb237e91ad606ba06b501b06256d134d1dec07bc89ad3f5146e5a37397f0c373e080284fc052544ab85bb313390b980b9a027e44c8827e113090fb4444108dc8c13480c4f36d83debcd445ab835f916cc45a2895c040145bb21814208486b806b7836380dac07021e6ea2e3c172c05f105251022d135684d6447da216df4e43c5e0b4c20a9088211427ea28dcb624f8dcfa24944998200a18b10b480b4a02dc213f01bec8dfa46b581ae81ad406c10228ac15c229432b92de0b9f60c68853c05ff818210bf303720ca48cae4653032bc1a9606ac0350018a16bbe05d12bff0886029a01188db14114508a4844104430ee88200c16a223e410010804082b883504fc88e10b7660f7ae9f51afc86b806b5837fc0db80b9f42670301c4f54e50c85d107be09d0adc216ee584a0ba218220992053e0a3106d8036e41a285cfa1331f4ec25e80c2c287e1adc1c1a09f8fe86155c10065fae8450842f0afe844d811451afc86c146b581ae80ddc0de60384837e80b02fe2e8854ec961496f6960b5005ba46fb237dd0df88d6b06b701ae01ad40dea037f037b80dd8ffe2093c123a1496bafe110c44ce16ec862c45cd02fa80bec076103f02ec95158c05a806efa1bc11ad60d6e06b5035fc1bae409c0afd0401422b011600ec910a20de090a60b7505a8056301651413a44121a768d3e4653032ac0cc8066944270f1a4775232695b842b7c3c04100108fc8aee21dd2325819340a8e02a4815305ca88d5f435821ac50d648d66465301950195606560657819900cf20d1f067d01a3819540d3e033c0335808f48479445b820d808b40419041b8fc7c0912857c457b21260093408cb058f830380ad20ade5b34813887e180bbe027e040507e2a43c061ed0399c1ff60fb707f703c681ffc07985f9d8f4a8200a2dd97e3842da21e8215781c8e0fae0208109c479d4100587908412072f01c651c6c871c5fee0e3b82d4016e91bec8dfa46b581ae80d9206c127a50efe03f401f381f94072607e7416a827e43b787cbaadc079bc100586aa865003270327c86bac3a6439003a981dec07bc07cbb07740f8085a805af90a345b7410050c58c39b21caa10e810ec091a072f01cc808a0bf5d0c750fa607d701f681f6ec1dd08668f9f8200a18b18702436e42d202d2816960eba078383fb983ba0fd645b7237d91ad60d6a06f3020a9112e05741635040145bb218b117340beb02fb01d841ff6c1dd07ed216a016be0b6e46fb235ac1ad40de604152225c2c750da50ec80ecb60ee843343ad508590b5041dd21b123c5c0f008b5f2189435e47eda2d7c72862dba842018b21efc0758077f01fa00f9c0fca039303f39f6ec2dd90c58c34b42e602e680c700639072f01d8484403f3a0802c342421d021d808a086c1435d037e820d81c9a85a6923f4667a19a519ac8ca60655832bc1a9606ac069f0359885b2c3242193b0a1c0802c31e441381050122e07640525901e90d700dff0707400b87cb83edc1d970c0e0c50ab231aef818d1186c16120b8b040145bb30c0d15740abb02af02af8173c0fa603ed010400b9005a82139a292c21febfe36120a30b80d700df74361037bc1adc059443780b8f4463c100516ecc2e12178a257c1e0e0f1702e482e5c1e34c1bc20e98ac8c0eecbb4a45238e9f50d70fa4285dc8fee5591bf5a82d410b8c85d48897420b04515ca1835f90b708d6b05b301b2610c43ff983a6fdce16ecc2da216ea173a1105088114963c517fc70a4b7e9d0f7e03ac03bf80fd007ce07e5416a8200b0a7d104e0414022b022b808b00916048b81d900eb0c2b145bb218b10b50106c4882237d90d700d6b06f7837fc1c1c070905952fb2c1856061405cfa18e90b6406021abb2153a005c2dd91d96c1cb211481d390eb485a805af842391bec8df746b5835b80df006fe06f70473c7eb62caa0802862c614ba169016940f0707d310a342dc4100585048ef603de03df9850e0f97611481f01211c8df646fd235ac0d740d6a03609ff58836237ed1aee06e80525bf51a13f03bf80fd007ce82d5040145bb3093915740abb02af02af80fb4041002e4109c01f6eae26444dc2568302816a020d8c07146fba1ae01adc0def03780381c164e858542c221850110e2fea08a08d7e46bfa35ac1adc06c906f301c240de00b1a5f1e8585a120b01c580804233435c02c690d880b665cd74220478b816a00b74b04d06fd21ae80d8282d2113604f2422822a6c110cc38e0b74b04d808305ba5082a37d91bf48d6b035d01b240d8204514229211289e8c292e105437d91bf48d6b035d01b240d8204504443012390a80627683a686ac46af28891194c0caf03290333c199d077a728641ef46bf235ac0d9205a802dc22d98091c8886721b062c432801938193e0f1a07ff0e32c31d4221c83d2906608a1082a481c0d7e9ea983c6d74fa86b806b781b581bfe3c37483e8fdc84d5c2dd90c588c1a060f03ff90f488f2f60e58e9f50f5c86b8052381b85eaac1c2576e00d6b76470a4b7aa704524228a225dc74c1ae00dac0dff7f8d3ef346bf235fd1ad60d6e036e036d813948a9b05358bff02794fc7c23cd074d0d588d5e511223298195e06520667833387e3e5b360c508c37061d0d28c2b2c923f0b09213a1545506b4804e06285a15018440c68b9d34358a3599194c0cab06578199019540cd67e7f071603a401df01d9cc1ad0314218440c243a7a0acb25bc0442a96d6491e3f35827e41a583562357960f68ca606578251c0ca40cce76610fff20d0a25587e5c136027943e6c0f9c0fff20ce0fcb836288fb87e7419986bf241960a95056182cc419307bf418d86eda35dc6d7c18b10b480b4a075d03c1c1494fe2a0802c180422b022b80ec8408b452503639210aaef9435c02dac0b52ff6a16ecc17042e7029287f3004524228a2268112e2e0a46b581b14811688fb57e7a249d6f9441250d700d6f06c7105a481943b7d82cf040160690b769fcd062c8200a18b1087408760246024680e64089e46bf21b051ad606ba0384837e9cebc1c980eb00e4b07bf03f280fd1053e79b6bcd442d510909db2a2aac82700eaf20a403b598264e27a1dfc0ed75e69814881f8e8f6742340f7cd0d588d5e4653032bc0ca40ccf06670480cb66c18b115dc39db5c4f304c90e90fe6e0800c0ea20810d7c86c783ac3208d818a173a68505050383298196e066403440ecd80c68b8df510aa48f0105e086b491fb9f7820021ab11ab48d5b46af232980ca80cab065781948199e0d5f03360337c1a6e068a06a703338247e063443042ecc1174c082f1da1096f8200218440c5086ac435723579194c0656065781948199e065c0667048fc7660882f0435a211c084808ef445b01408644205221ecf04e81782049a0746a8611052f818a10d588d5a46ada32980ca80cab0667ba6684d702fd96192adeb05bb94bc852b0295c14b40f375fb7879084afadf3873f213f076bc3f1e0d98b04d46bb81c3080342aac200cae0e447d2eeb0384c18b11b2c06fc0844a1690169416da1136bc86816ebb2b186f30205dd541630088a883e0afd30de5c2e2eeec8dcc4225813c1b267f30bf3e080286c546c7235ac0d7006c903600114908a28886022090168200a35bc0dac06ec04d5a2bf915fe885e7aff0d6b06efbb258200abc7808a2885a1055062c6046a169016944090202822db9155701da155e0aaa203b05b6a03aa2aaa030412a8149423ea80124086204288faa04121b191adc0dee800d408011f70b570b753cf76003242f86ebc16e5127cbc0e16bef73e0df80e1676b940670f9d0ac615ff3fdf0df93ffe2038a1ae00dd900c61c2d01868028bffe080321c251c2c8d6b035c037581bfeffae0afc8dd64376235ac0d70070908033fe38844a1b257dce365a1d1c88f7452503639210aaef9435c02d5816d6ff6a0c588ef6078383c5dea8c18b10b480b4a078383f981fd60fca45b7a37d90df88d6b035c035a80dfc06ec7fdb108b0b730de646f3a35ac1adc0df603853047a01b908984f3a2a784f5c1b251b2c8d6b035c037581ade0dff7fdb06ec02f80afb836e236e91ad60d6e06fb01b280e14fb721a768d3e43502329819560caf0332019a4195cfcfe16ec862c46158185173241bb1f17c16a0158c05ba457fab8e837e4f8b47fc6bffe035c01bb1ff5c18b118ae8c56430a2e1182d40cd01f6fc35a91ad606f602d402b18593c18b1193c0c9b0c7506b8070b04019f1bc35bd4c8c86b806cb038587c7a44127fecffae0a48f9e216ec85a80563015f95e0e0adf05cfa1648175c2c9e16ecbd660200a2dd915fe8afe4563815907c742e7e188cb9fe1b2c06fc070b0fb6c88241ae00dd8fb920d70fb1609740a677f9f2e5c0c5906b8037e0ab707d2245721becbf960df90d967ea5040042560cda83c6413240a7c055846e5a37391ad606b8037f01b58847c2dd9097411d2026b22699173e84c905d73e7c85bb212e823a409a645cfa13240c32f9f2608c336a0ecd040145bb2fdd47efe20aa1ad48d6f46b581ae01bec0d967daf10894364a36590d988d6b035c035dc0e0a0dff03863edf8525beb3977206e09ca1816e96a5a85aa6a5738cb1ca18f59de6a435f90d808d6b035c01b241b1cf9ba7f1a0b9f44cb0279d177e26ae12ee3de609cd3f540c590b6e46fb21bf11bf48d6b035c01ae81ad40d8e03608ef9c47dc1328112c3e8044d5a2efc4f54b8397776352b0228a2269c86425d80880273e79a63f6e0802be9316ed05e00a310401444d811451afc8d7f46b5835b81ad406dc06db013c97ec404ca10550976022009ca86b581ae01ad4fd7255a835fa1b1cf7d60c322e7e0c5885a405a501e8116de889b78cd3ac661cb3d011c1d06fc7daf062c452b0295c2ac418b10b480b4a078383e981fcc0feb05b7a1bf10d70f69e60a6113a1b6e3e8d4535811084e7411e57e6a11ea089c91357b4f0479423d211647e623f3518528f5e8200211f9116c08b72ccf047e448f029ac0b5404420244a24bd11960d9b43dca35b80a7c06e60ab10dff083ebec59ecb047c8310016c059bc100108fc88cf2c2d0b7643162306c0c1c0fdb45af84340847418b114ac0a5703e02156116bec37e1cfcbe375dd2bebf8200a22b808b00e6a43ad23b2d12ac0b5f032804239219e16720e0a07007de90b764364a36591ad606b806d5037fc20fa3c3744d5a25dd793c41f5f69c221df6f418b10c74b1e3429b015007d30123a15560aae080321c251c2c8d6b035c0375860b68b765f25a2f7c176e2bfe20fafb46113611427196401a0b74be3d0b73089b09e505a805af85b682dca16c816cc3e91091d0c565f678c57862b2fb2c62bc2dd90c58862003113e1585bb218b11856061405cfa30fc31d42dd91bfe0e0e062b2315d0c4441fa0c58be37484721ae01bec8e0e06b58315918ae870903100185031d44129ed3cf405ed3c11f91a768d3e4653032ac0d100669091fa7c79f52015610c588a6e04972b2f83162372d0dd08d6b06bb81c241bf6b916188c146a107e20aa7c2626ae195e0cae2407040142210f5dd089c897660a704ca04cb3e0f9817862c830281b580e04b9061b2c0dbb024721500089813d20e0a870846b5835dc1ad406c903643d459ee7100685bb21b581bfe3a36134d0dbe0370827f82874f5242274f56047dc40190e128e164386235ac0d700d77036281b307cb023ee13ec39be16cc089a16f62421408d408fb4200a16e54c8c0dfa441521ae8107606c1113d06c946cb235ac0d700daa0382be579e223d3d86ffbd8d827c813f039c4f8dd0d700d8e07073e399ecb023e911ac11a179e53de37c15040145bb235bc0dac06ec06ff82e7d5e0e8bdb057f22b981794082a421009aa9f11862c827e0f78def7c2b98415423ed08bcf1720c588d96037e03858220885b942d4816a9f10c37fc1c1cf87a0c5886fe46ffa35ac0d700df606cb03858220885b945ab82d582226123a173e856679f30b765f0b0f4c518ae8afe457fa2f1c0bb42e7e5d022dda173e8c270c75040145bb21330132e3d4d173f0b76425e025e87b582e7e22b886b806b78363811f688fa5efe8f110091c86c946b58372c7ae215621536049e024721b2522fe0d6b06bf0bf3c39f441c0200c20b840dc18a176ec8611061ba22988ae2f1a15c1c91b97a990b76436b037fc60b6bdc8746d0b7642eb0176426b418b17b0e84940497029b8125608fb4362a36391ad606b8038481b000df8063a5ee803ffc08a41d06175e315e0b642dbe15be2cde0e12bd2e46b5823680d8a23ea1ffe3f2e132c414608028dcb48280dce837f237fd0e008d6b035c035dc0d8a0d9606bb3d458200a20a97a3ef67e16ec8c46062b2178828d435a91aec8d6b06bb836a80e0af66a0c748c2a143d0401435c836b81054899a135706d606ffbd9882ac2372d1b9c8d6b035c01bf9eccc35a91aec8d6b06bb836a80e00f6360dac0e0e7b1b0857089d06c546c7a1b211ad606ba06bb81bf81b5c070805bb241f479c40c5644d5a17905cfc117811f68d8e435c01b001b9c05585eb2bd7a82b2082a87ff827b80f42afdf0e830fff07e5ae9ec3a0c1b001b6e0dce02272272909e015620c5886c94366235ac1aee0df60386016e50b7485b222a339d40b750bdf5659062c4362a3639210a8d6b035c019240e12c0ba0b22166611f6bd5611f508fa5e750b3a9799022ec2474f4f0823c12e814ce143a110e3d4908a5063a5db387098533812e850dc25ec41541ae01adebf3e20fa26ae1afcbba046b581bf883ec23ed7a7623ea0802848e4473a22e81b0ebb7e1055045e091d08d67a410401446d3d2285bb235a91aec8d6b06bb81c140e002e8118ad0e0e1e80217b062b410050e128e164386235ac0d700d770362835bc0d9808fb447d220a911ae08ba091d04014382a383d0e108d6b035d035dc1ad406fe06d701b201054bc37441f88fb86b5235bd1ad606b803628365811f688fa422f0235c247430ec186c062847b506d007a5ce32c39a41ae082142dd91bfe0e0e05cfa3159175c18aa1ad61bfa0ae220aa16bef3a208028ac6045f815f9085c20aa16ec86d606ff8383879c4107d05cfa311862b41be11ad61b166bd00b5f16f62236811ae300d091d0b765e1ba41f4176c315e1474145a76fa3943608f39430b750e6e03a203a180e72873858528e6f9ca185b99ca1908e864d0f30d16ee0bba0200218290d4c8d4e432a032ac0d18069105dd815e90830158a78e03c78462d01918797605c55d3d0c30c69dc8848796685d103142356d19560d4e0322060a8200230592bfe0d4b4353235391a9eaed106530195019560656032f019c00cec067c068d8349c0d280d3b033d034380d220d5b068b0edcc0af486284212819100c8a0c37030e0175010368ade44c7810587900858002c52f2156192a52811d4214c04d7411f9135e04485bf1023f853342a69549e09ae08698f1e80b00162a08fc849908910634581ca32981a76370602e2a18a1238441d61abe86b14653032ac1a9606ac069f0511860b44109230623ea5c7c11460a7ce29e16ec862c45f582fb84f3c2dd90c588c1a03070b2a9e22012390d9286cc46b5835dc1bec070c02dd216e577ee18b20d7006d65cdf0b765e20862c8382af0fc8b442dd90c588c57431521780183606480c4d040146b78363979ac3068183618aa1c1c8708435c035dc0df806c802dca24f847d441f426b4417847dc6c30c4ec35f90d828d6b035d01b241bf4c3c616ec862c5e118f03918340c1b07ff219402084862a435c0e0e85bb2173017340ffb476fa1940208486b806b78363811f488fb57e7aeeec1afc86c146b581ae80d920dfa1784048e83162eefc77e6876a47dba19402092bb7d170721ae008bc0d8e07070d4ac11f48451449d812390d928d6b06fb016e90b7285a90593018e90c9018aa77cc8650080321dc90e128e1646b581ae05c1c8d7e0362835bc5f9e23ea209286b806b7836380dac3bdb0767ab83911f4845e1a95afcf8200aef4514d63baa0228a11495df404e40415210b04d34ef2908843bbb0229235fd1adc05aa604b352b17178d4b408a28558449f812390d92aef146b58e41d56dc100516ec895f21e7093b091d0927721d062c5db8044d1dc34100508a2aefa3fe9040145e581359774009ab44bb01145085820aa1ad60d7e5f9f062c4360a450d0d740642236b06b806ff907d85fb8b9f86b501b2480b4100516ec8d7e4360235ac0d700d6a037f01b58135684d644bb825d8173e899a10550d6f036b026ad09ac84ca605b04d64ed5045282d082cf83b643c9d14ce1eaa60a40558573d2373d112c06ba727f0df6481c3b2b86b706b68384a1c311ad60d7706bf037d80d9840fe76e40628430911c19a15217a00bcc17160e128e164386235ac0d700d7706bf035bc0d98bf7e1ad60daa5cdf3a751d91231d876b60f3a077501e79728638cb080330478200a2dd90c58889b0228a35f90d828d6b035d01b700ddc0de60384838781b9e0dfa08033af787750e9c879f4100516ec8aba055dae3f844382218537c11f91ffe052e054d229d814f409fb0244a2d38116c0926426f05069a15219181a7c8a9a4655819a491fc100144488479583da22dd724437d91bf48d6b035d01b240d82bf7e158c05a80b0913e71e37062c5d8683ce81dd438cb1ca184018763006344643b0e586afa1ac5194c0cab0356034f80c50861202e2a423818743cfa08028b7643162226c08a28d7e46bfa1b051ad60d6e035d01b240db806ee06f301c241c3c0e1b06e7837e8200c3ae4031d2ebd10abceb1a0c58863a42d9015040c083ac642dc2d5d90ab089ea48f08ea84718085814517024b8cd94eb280b708b6605af8123914dc0558429f0eb4d0c2406284356232981abe0634461b818703da4e9e872ea8ca606a581ab00c10862845f78307dd62418b10b5806421829048e82d9018102c7429b99aa4100508fc8b7645fd8e9e90c24062843562356d194c0cab06678357c0d140d2e06a7048fc0c688c8705ff0323815348a5b029702978091284981d51a2aec0abc0f3a444da47687ff81641d4cc100516ec895f025803ba911360451578f89e78200a2dd9182c8bef1d462257809600eea4773a272d11360db6578d845183162e32c72861006031d2ea0408a28452444d8225c71d21e7a1afc8d6b03648b91024741b005ffc888608a50644031a21ac519560d3e5e5504e809340bc11d37ce32c72861006211d040145bb2267c74c68aba055d81c880ea82e400ed50cfe068301a29d1f4100108fcb9e44437021bc087007161d220e925194c067906a30352c0d58062843090e32c7286222b0803042380c108e4e55ad2e360150ec3de0cf80d5f031a22ffc0a7813ba0c588c760725ae32c728610065ec1047e491f82a690a720a7704fd81225116c283e12ee2e7e5bcaba1d45bb81848733e92d2031421800247e06ac46ada329819560d5f0345035380c688608429e090e81534944f452f0223d1d443ffc445639f21ce9a3298196e0cd7034401a581a6c0d4606a5818290c108590420023ffc17ec8b4e02970e7d80c6886b04358a35990ca80cab0657834a81a7c0cd602e2a48fc1776288e5af30d969116c084711df053c061b02a6925a448fe0d588d5a46ada32980ca80cab06678357c1a8e068a06a7048fc0c68b6d30c110fff05878e70915dc39cf1ccf888ac73a2393673a7062c47670e32c7286100602dd216e50b52457e1a760d5f6bd30fff15fb8d5b87ff831680c22062843562356d194c0cab069d8357c1a5c0d4e02c810a58200211f9735888a7022a022a80e90074654e8223bd7196394302a4040187360861103142bf84507cd8f06e9ab8d8084707599cd4a3b39721e3bee719610061c998e50c72b839721cc98e67c211c38fe1f750fff0309018a10d588d5b4653032ac1abe0d2e06a7018d10b2041ce0c58b90f1cbba2ddc0c24062843562356d194c0cab0338019f01abe0d4e031a2321c17fe053c031d218211dae8b56121d016e15ec8adeb05af846f44c7c423871fc1db21a760d5f0b2e05c583162316818ec0a5f03088bf9d0c74862842d901ab11ab485b84653019500b4c0cfe035a018f913f685f81538014e4e5b41001096209a6426b2474812fc38ef42e80e5190c22392e43142100812d406ac4653019780cec067c069d826b8213a5daa4456393e4847391f86fd2e45d0d74089703608451820023ffc1dacade544178206d108c2e58465301a581a96afd20dacb8e6435c022680d8011460c588c76052f818440c74862842d9035690b70865402d30337c0d68063e42fd096f9c8781db171b08611031421ab1194c0d3b23830df646fd235ac0d7406c10228a11491134b82a2406b79612542f5c08a5045e024721b251ad62e4746fb30e48200212b012b4095b0257038ac1d1e30340f190c3a061baf298200a13591356841e20370b7644d3226ad0bb038ef46238460963be86b81c3f0b76430282e7d0be286fe46b587018200a1104110cb82e1b5486d646b581ae01ad406c9036038cc86afa1ac5194c0cab06a5834f85cf6182218740c37031a2357d0d628ca6065581ab01a7c05c542f4017503144bd0824741c251c2c870c46b581ae01aee0d7e06b781b3008a2af42202f089b1c5b2114516be0d7e4360a35ac0d74070906fd107f83162226c08a28d7e46b581c100e120e1e0625840180c7485415fc9047e429489fb85dd12488533812e98464a8303044199119968ca60655834ec1a9cd78a080085511b15225f870768721075383ea808100b7b02e00e1e50a900a96091fa333d0cd08669466b232980ca80cab065781ab00ce2068006b3018a170fa861c031a21844148e3d3e6bb884c844fd8c355591ce1d80a441ec61bf416e6708c385d031421ab11ab48d5b4653019501956067006af8351c0d140d4e04cf82639148e053907a7a2a692066052e031a22ffc17ec1822133ee15a61bc8d7f48dca35b816ae0886604b0a4707a7a184470948539030e028ac0c688d5f4653019900d10da96131c8671432a01870975c27b809f0098e5b40819c5148e0628432a03d3d0c3806b0368137dd031421ab11ab48d5b46af232980ca80cab065781948199e0670067f0357c1a0c068a06a70333870408e5a075f02df85bd2923f04f7013e1b40ce0087014380e04fd8e0686be6e06213dc04f86c8d04005c078d9a56c8cafe34274022dc55148424103705de6eff0400423f2229c08a823be0a9038055b5e03a790a423a6e13f6123f4507376a9bf0817786ff889ee027c02a59b40c1001133e37f1091f8da0509d009871414aaa29105c0a2b11df0400423f221bc087004061b05a263909d01512029c8adc10c689033452f823b8284c17e42704100108fc88a7045536168200211f9183e36a31b7cade45114e04540455012140e900754075f0de741d368521074f225fc130c074c5bcf011e111de886a02a401d590e68b4d64653019e41a96061e030e01d65208486b806bd8de900c688c771aefa34f919560cef04d7826fc1d5e8e9656daa221c42168ac605fb86b7d112c08de02b9085f8358a32ac1a7c05c542e80b6d4757cd35c332418446c78050642a4023bd0cc88cce4653032bc1a760d5f06af35e982002dd2c6f14ade95b82235390848b79e0800b7681bb5017786efe923f4334abb1d1956042404332e5982002dde908480428173984d182002ddc5194c0ce6081aa21985da4081b575584c88200219480ce0081b42642219809d0ab121c7485211c6f04004308818486c3c10354212021980bbc0400423f217150d3c8d3e43502195019560caf033881ac4195c04c8431a2206d4456053c0437810e0a27c152011dc141a0984097f04c30dc100800847e5b9221520094809471a6b2329819cc10354433042c110dc0438038b01c880e3487114316219e4137c061e038c239396a5a8d7e4360a35ac0d7406c90384837e80b7285ba42d8ae918200211f96e2888060240028ac0c3805141b83232980cc806880477a2a69447c0c7a5e5304004515818700a2837064653019900d100479454d2219818f4081b57350634869d8357da4ec10011cb42de946a5a3539194c0cab0329019d010368866206b36da1b058d9a56c2a36f345238f5a9b77a48fd0bbc061c6947040042ef028ac0c3836e44274049a0130e2ac45414a20b8477c10016cea861002e8818d12bea86b04212019500ce2263a0c2206121b5b0d8f06d7436c902ef36d1829e0dadc54d410010b8a869e432a019c4098c898f421229ce8200215206d7805de02e2a1a791a7c86540655819c40cd2098f4203123f82002dae423f4d7e9811c229c1154141a0a5c2fda1cb40ebe16f4a14881a968d4e46a7a3db9194c0cab032b0333c19960d16091f8145014560a9a428208ef8200211f913dc09ef027c02a580a8a0a8f1b1a8d9e51cb40f0f03eb02df80f2c874242910291c1edc8f5a430f028ac0fd8b53f422c822d8116e2eae4212011e50cc88ca606678d418244c10010d588d5e4653032bc0ce00cce1b1f098e9b35a18440c203669420021778145605c5469da1a79194c06540332019c5b2e4d94c6cce052205238f4b8200218700c688d5f4358232980ca806640338817781456098e421204798200211f91036886b4437810e4163e16266ca2364c0c6906b05afd019500ce205de098d061c1b230d0a90bbc069e575504c6820021ab11abc8ca60657819c0199c04c54212010a023cc1a091a0c8ca6032a034ec1abe0d5a6bd30400423f2229c08a808aa0477a291c19948e9b432a034182834100108fcb6144206022a81d7c36171b0aa14881d3c861c1afd10788673233a9194c0656069d8357c0d5cd7a65fced8565fc60a471d370400423f2d769102c0e5a0403012006be6b60a05238e379afd0c08d0c220a5f031421ab11ab48ca6032a034ec0cc20d06069b81ad00a12b577673d0d5f4358a3298195606ac069f0ce7c3144148871d433f90d0086814653032ac0cac06ac0358834fc685418d20b7290c00d9334c2080106285aef818d10c880c360a228608863b818405e5418220f6285211e9f099f02910291c6a4cb5621ae283d2d1e9e09fa467f21a010d028ca60655819580d5806b1069f818a11876061c693b047e5ab7048fc6b6885010280029780c508489435623579194c0caf067f0333813f688cb11df35aa430e01ec413f68cfe4340a32980cac06ac069fb42a9ad0827ed19fc86804653032ac0d5806b10da006288200211f96ae68ca6069d8357c0c6886110314235691ab686ae46af21950195606560657819841a0c0d37035a01a280cb80692066701425116c08b70244a14e811961033423ca30ec6af0855a055b0102010d6857a4607a23182e2a17e1118c18b10e120e1e609d06640356018a1140c0a2711df0ccf4334a3359194c0cab065781ab00d000d660314227ed0c22c08e17cc0be7078781f581edc8f5a5aa98d55d152c123f57348608830f01448144e35510fd90a8f02809a03823f2d4fd08b208b60503018a10d588d5b4653032ac199e068a0244a2a69093009ef03cb2d4143a1423bd19968cab034502a6913dc09ef03d121e590e84b52f182b21b056a5686ba02d511b5976da16c532344109334cc15a0d829143435d016a48dac35acc4ecd13513dc09ef054b01514151e34f742e1016f018b60f6e47ad21e590e84847e430d018780fd8b504465301a080d500a0e428321164116c1dcb1a830122521608668446731b5824c069143f3419481a0e3221428b222d808c805064683219501994047a49018aedc7dfc100168de349c07a5a1dd80f500f4f03c721e650e728c3b1a6c818a10d588d5e4653032bc0ca40d3b03550c0915d288cce02e2a7dec0bf0253b440da1060106e11ea694634d34653034ec604886100b8b0400423f2199019ae34bf02e2a1a791a7cae8e432a032ac0d0806b11764818d10912863c022d02499082c11ea0800847e4308018d10d6086b1432a032ac0d080d5606550bb240a2c84894fbd8206d08b4047a420b024990b4c104242dd21ae01bf48d6f035d01b0582b419a519ac8cab0657834f81acc11e20b8b0400423f2bf9c0c688d5f435821ac51acc8ca6032a032ac195e06640341019b80d080caa069f03358141c85064309022d8116e33a20244a12605d9207b203d881e691e3c873a42e2a206d187408ca03da211e5108c093a45ad8bb6c0b72ae3e60ad0400423f218700f620f4b4322830d868aa342a469da1a791a7c86a046530195019560caf033201a080cdc0669065701419116c08b71a170489835623569194c0654069d834180b8a8612141d34141a04a18700f620f4b5a13a32980ca40ccf066d834ec247e342a46ada357919560caf0345033380800847e432301914186c0a9a42e2a29780c24048957f1a22dc103688ca023ca211849d418a10c240c360b8b0664034401ab00c508612030d030dc0c8c0c3603da217151a7c86a04655832bc0cd20cae091f8cdc454d4b7a51edc8f5a46a5a1a99194c06541910a341814bc08b60a0d33ef4653019481a760d5f031a2bf9c1e968f4f1910a14c8673c8400423f218400bf00628529daa5d91ab48491032a088910d181203020c0561833201a080d100d4b0356018a1183e061a19e6218405fce0c7a181ca31dc1e968f4f0b32818210b8a869e469f2195019560d4a0334848fc1534853905150180511de8b1f022c81ea54da41eaa08fc8634435821ac50d648d66432a032ac0cac0caf065f033e80d080caa0340034f80cf00cd6091f8ce886700048959d803d2d67048a5e045b0403854d4ce9c1534851658d2814c0119c09ae11398ce743ccc14e41454339d0477a22d83ccc1df00eec8eef4309030ec2e2c100108fcb3800244a24786704b38a054d228a811de84794417022d80f500f4f040da1ce50844210b0f5531a503d401ce5208486b803d5235bc2372c37a60ec8a5e1e972ec903d901ec41e96861202e2a1770187407b459b882a6961dc9203039d2b2447b34141011de847a42320480c0e74abb71ecd0400423f2255c12b4095b0257038ac1d1e0ef703c3010100b7c05c119062247866aa8522052383bb91dd6afe76591327f66a705ac190d32d40775a16a86606333d59952296c14dc0a6b07732cd080c688d5f4653032e80cf2087b137d062c4643ab2f8384a35ac1bec16ea08fc877457c50c325657c923f0244a3298634a052e0332035180d5806284282023bd08cc25c045fb1a5e85bb218b16608055846e5a1b991b9c8d6b06b701ae00dbc06e2037f01c241c3606d6027f0cc340c688c87031d2ca2d194c322107772132463be89a6586109ab823f21ac11acc8654065781a1019ac0489430d30f09965047e84f7027bc151e0774477321cd914d604421974818d1190e32c00200a156163c686e646e7a1ae01adc06ba06b78366c0d82092f422721185829c11f91abe86b046b3232980ca80caf034101a1019ac05064244a11640c342ec90497a3bb90d9c853e026481ae18efc11f913fe0534195e227b813de07744773212e86118853e0777218700c6886b046b321950195e0684066b321e829f018707774be28247ea25665088c8719532caa1194c0c37077fa1df916ae062c59560ca2c0c74870946b5837d9954c386d1adc0df705af85b898738c3243ba418b10ab08dcb4373235ac1adc0d6a037101c241c36063a42d60ca2d194c3024186483bb90ee884c90200a1868186e0a36477fa11c0105484bc61190d4b0356018a1183e0644064322fbc304418d11abe8ca6035401ab0dcb431d85fce0eeb429a0c97d151e0a87063d014c40c508ee643562329864420eee425d0c9ad0a7c077457ad073682ac2372d0dcc8dce46b5835b80d7006d8037f036d80dac308c6195047e45bb218b1643a322c07772c8c464728ca60667848fc0912b23f054d214e014ee055843ba2372d09920d6b036c01b700dfc0709031d2c2310974097a026c02e7d180c279a0d12868a432a032ac0cf40d5b646f067903560bb000c508ee6460f812e808c414420c588dbf5484235ac14feb97664428ca6033c81ab05d80062847732307c097405aa02312af8823f2333c1a0e2ec90913062c44f7027bc0ee88ee6439b211080974308c42a0818e90e128d6b06d501b68139489df134d31b444f7027bc0a8a0a8f03ba23b996386320157f38c294775c2dd963dc8ca606af8c09061ce063447772321c099231e3435c01b581bfe30a504d3226ad63be897761830682030d0c771190e061c0777213240a7c31e3435c0c2958efc18b11b9c0e16181d055886df0371c09fc146208fc8634588221ac11acc865406578c2940d080cd60775a1419116c08eb0244a145809300eee4247213240a7c06c95837035ac1b9615620a440a47077723bad5fce3024465301a080a0c861c031a2c4110d6088eb032a2e8f98c3ac624634e854818ce018d11acc85220523832bc1ddc8eeb466b31a598cd0c67031a411f914bc30244244a32981196066403560a8b0477c18700a443bba08fc8d5f435823599194c0654065781a080d080cd602910291c1ddc8eeb576481419116c12265fce0a471dd730ea03ba2c4b918b40c7617f383bad62f48a87063d018a10d588ca65f65115c435c035bc0dac0dbe0370837ac1bde0dff18b021ab11ab48d5b46530195019560ccf033d01a28247e2ec0054d23b990a700a671860073683142307c18ee313846530333c0d54123f18a32299c1dcc89bf433d219500d120a9a429c830f9165e059203bf22dd90b500b27459522b396ffc18b10efc917f02d4012390b748df646fda35ac1aee07090374018e90a84156208028679176003b9914ce04ba0288226990a1c88c620392f8a1864a48fc194c0d4b035401ab00c508c1f18918c3406134296c150e3117031a21ac10ca80cfa0815211180e6c845148dc877e864382ffc0c380c37030423bb91dfe8bef18850156114fc048e4d74877e86e5a1ba11ad60d770364837ed57d418d11abe86b046b3232980ca80caf033201ab00d080cd60314248fd87b426f85fb411f94dbc04794244abb25385c42402dccbb2461a23bba08fca6de023ca24d8244c45710d700d6f61bb053e18120eee831d216a42dd445fc091c854008b9af12978805b99863040183bf246e40b5005ba46fb235ac0d922fdf0e6d123f44770333d5f90141a099214625fce30c9544aa3298116c06820a0d04d9618f067c06afaf84982c0b768228a1149112cae46444a182a0bb005e0173f040145bb2156152100dcb46e72373d1ad606b8035d035a80d9206fe036b01b04091c84514229211281054841e041d8474809ac851045d70b9f826504f285bb218b114ce04ba1846215000a82053e024721b251b2c86cc46b581ae01aee0daa06df836f81bfe070c08e9027f80c748b9f4617850e85bb2156152100dcb46e7235ac0d7006de037f01b58134c91d2026b21324173e89fe05d7050e823f21ab144488ca6045b2ea3831a2357d0d608ca6032a01a201a1e0a7b15350b764364a1b291b2c8d6b06b701ae01b540dba06e3036f81bfe09a6427f025dc138c051845cfa2f184f342dd90dac0dff5a8d04ba5e1d0897572304014228abbe8112c20aa0a80044c02ac2bc2c228c192831d41b250d988d6b06bb837d80e182e170c59303517fd818b10efcb03c024721b250d988d6b06bbae19979702d996f6414d831d4352c0d580c16463b862882453032980f2fda827e073683162ba845deec0861c2c2e002209097610550d6a46b7a35ac0d700dcb0882224b82ac4366c497c357c0c3818d20d70365a0802b01211f508ba1055062c57ffac04d0d8a8d8e46b581ae00e120dce088224019807c117847dc23ed11742ff11055092e02d611448200a18b15db6082a445d023ed5df286c54842a16b01ad605b05cbb0976134d0d8e11f72ffb5fed06c006cb2e438226048e880321c311aee06cc179e848e97f7245710d700d8e047d223681dfe846c5e57040148ae21ae01ade0d8e0415222fc47dc18445f6aafe10c5105b20c9506284284235690ca8341a080284514229222580898b81e0ee8afc5480321c250e188d6b06bb81b141bec06cc17e508fb8200a114508a48857041d882a83bf211797e3c32983414123916cc424e0c58afa8424c0bedc091c86c94366235ac1aee0df60386016e90b7291890efd0736422f2e0e851f0184414be283a0cf80d5f17b2040a90c688446063b01cd95eb4114308a3047e57c18be280912891e08ae21ae01b1c08fa447da119008b22f93031a2bd910cf88cfb4653032ac0d0406855f1b0d5f4358232980ca806820342042b01ddc90315ec70668466b21950195e0cfa06b30bd9031a4bde41dd6af7d445d8bbe516ae1dfa22b886b806c70118047dc11f9147c0611052f828390d048ca606678341c0912891e08ae21ae01b1c08fa447da11905ecc85390a2d0eee445f904785ff90b48775a28f814bc141a0c7485b202d405b8844384528360ab2c82dd418b10cf80d5f081522769088c0bfb05ff818d118ec045146bf21b051ad606ba0377037980e120dfa031d216c80b1c85b845ab85818200a114508a48897043f882a8200a40190e128e1646b581ae00d8a0d6f047d223ed08d441b6080288fa447da11a8815c235c11ac0eff430f0eee85dd05c5831a243182e2c26585cfc2dd911ac05194517a17906254114509e891011afd044102c326b0c229435b86bfc100508a28d7e46b5835a80da0082a423504a282dca15611bf68d770dd111d2026b2bc244e5c373d0d741b060bac2e7e127c16e616ec857e42f08aff8b78120086b5235bd1ad606b80362837d81b2c08fb574c85ba82200452847da460c88241b151b1c908546b581ae00e12ba8a0c5886c94365235ac1adc0dcb06fb037280ab085b943248a8682660b8104d5c35b86d5c35a91ade8d6b035c035f81b2c04524221048e8316235bd4c8c86b802d8036581c2c11045700048e971984008200210d1754c11f95d9209da4244a2ffc0a6418d21196053a0a2d0ccf4334a329819560ce6069f0b9f8268c17e84dfc3bed0be0040145bb2257812be09aa46d521b591b5c8d6b035c01ae80e1206fc08822383d74bc10011036898e4653a1950338c10c840dc10011036886b43292329865bc333c244cb954882435a91ade8d6b035c01b141b2c1104447da24a8247416e95c2a16e609f409f71e370cfe0683827e828b412390b60b8020d08145a0800869e469fa1a810ca80656065781a100d020cae040da27e8119c145a0bd805ee173f0616173f0bcf5cbf0caf035005c585d305c582ac2372d1b9e8d6b035d0b8280d82114a19d4ae4608f305e905e705c58200a2dd912bc095f134d0b5f08e310ae0d632225199f0b76431621884188c063a45cfa38590d7037fe5c7444120bd417160d70385a0e1218ea1c2c063a437e2adc8655081b833e0357c204018d20b58457e192e427a1afc0daa0228a1149135684d64223021e812fc04b15c212ad40c7508ca103711670c5906560ccd063a42d605ba824721130228c17c44d5cb8e45c783e6a59641b06110c16162092857e435c06ec82d08b89910ce04310901a5bc1414c2198086028294b78081b86e5a373d0dd08d6b035d035dc0d9206c106fd903f95b80f3a831621b250d988d6b06bb8372c1bec070c02ac216e514d405b00c750df60386046282dcc1181707418b118ae8c5643200192031d44080203c18d211f69183209311db133d2df21055040146b501b241054887f091d089708a305e00a3504fc08a30558453f863a82d6063a85cfa285c8e942eb850fc18b10b480b4a07d303dad1eae8b6e452304450818c2928879c35a91ade8d6b035c035f880cc421423e4421447d41001399413ba17cc0be70c1104d146558674823f23ffc56e085a205a302d1c0e50072a03ae01e041e0c07c203e801f481fbc87f003f881fd0090404840317018c059b00fff169422fec0bfc060016c80b6c41f76adc302e2ab4b069dc17401cfe895607ff8b6e91ab68cab069703539694c18a1183e061207ab21f91158c05a81369223192d3c2bb81cfe87e456caa17405b548abf441d0400457b294751a3e869043492108808041f4a0653019500cac2639433e032ec0d5c05480e92a21ec0c5085d448df05c550a0834ed15ec8ca61a3f0569073fa25585ab08aee16bea17405b0e8aef442504015291a1f9108440ad703f522d7c4c8c082a4567a20e8200217151a76869e469f21a81194c06540655832bc19740664066f033980cf20d4b035401ab00d1c0cef0657030590c508aef10e7279f908040429021507929135c887b023c213400a9004e2428284b8820023eed5a5e84220201010a45a8605c5469da1a79194c0654033201a3808f08ada422c82cbd69dc135923a40bdf173f05d016a0098c423c411645a768b2f056d288fc68dc10054e5a2d34435c035bc0dd82d3010550dde0882216040b5491ce159615fa1ffe0adb468da32980d2c0d4b02c80c168200218211a9686a646a7232980ca80cab0329019c00cec067c068d81a641a7606aa0330819e81996067403488356c0c50acf645dd817150ba005d405d38184809a20e7f567d8206d4a46260a42b7215180a90061e02cc0263c08f089da420ca46982002100808522ba4022e217896698b3a90bb80c3a03f5239fd09f82c9107dda2bd9157e220e0fc90b7642e2a1740174e0612057b03d591f768a47073fa13f04c529049435c01bb01bfe0b9f457325a895c20af9d0bb805fe16692255873fc100158b88422020101310595e846402148233c119c042603f523da91cfeacb007ddab2c5194c067c04ef214e016be07e4427e066c940022b9905ab81149200c06c142dc21ae86fd4347d639413f1648c2eec187407ea564f21ab91abc8656065781a48199c0e7f427e0b2441f768af643f222afd0c4418a1183e2c884665219990ca80656034601a481cfe84fc1648860647ddc2dd915be1049435c01bb01bfe057e457f22ebc5cfc100516ec8479423c2151808b20e7f5638a32981a3e04fc163903eed209286b806b781bb01bfe082a45cfa159817be2bfe3ef82bda0cb4067c042b22769088c07e4562f0b10509f8040145bb2873508a28d7e46b5835a80dfc082a42b40b9f855fa17a85ab91b982002b010582c2c175615018a10bbc0c3b060f8b101194c066406a581aa008f2847842a3011643b9609de440da329d0ca80cbe0224a4cc40fc8a6d21f7704004329019780cec0cfe040da26b924ea09fb04dd026dc576809de42a3011e519948654032c834180d521dcb0e7c883a8356235691abc8ca6032a032bc0cbc0676069d819e8199c09ae493a811e5137409b702a30177857684052581872ca0800867c467d232980ca80664035401ab0194e2be908f10546023ca1991194c065e033e01778161e5daa57f405de061d030ec08d28cc74655832fc19f62bb413bd0546029c8afccf2d432ac1a5c0d4e02c8060a820021989198c8ca6032a019900d5006ac0653811e90c509dcb1037040042e2a34ed0d3c8d3e469fa1a81194c0654065581958195e06580332033981a3e069606a581aa00d580cb6065f019c419f40684034701a681aac0cef0340832b80c50abb3040da772c08f4847842a30aeec44e68a2b04c7a134512cc309a135c89ba04db8850441d42d7c15be244b20930b0f0893040047ff8ae40571ca12a03f227dec08f0845915d20ae8513ac088e04278ab743054100108540987324d09de442b218000c0c057c07dda2b69165e9cb608028709470b235ac0d700d7e06b781149088220aa0a8c05393e731cd815c3811e10b320c3e44c38873c28b41001085004262055040045bb817400ba405f903f221e510b5009f615baa1088080426c244a30841473fc948c1f76a582456302558f974100108fcaaca44a3015180a9004a415698ac8d102c086e0437810e01cb408060203049a056aaab5a45bb817440bf0977a44508ca60356018a118ee88b627322b3c1114232980cc00cde0673019e41a9606ac0b32813840c10862842e2a88ad0c22069e422e012e40ca804784268819c419f4683e16ee05d00a27a180056568ca606af8509c0c50a97646ad219501a6eacb60b7490c10c750fff169f0bdb173f0fff034b0352c0d580c16431422e9c4a461642247e8ccf4334219a519ac8ca6032a032ac195e0d1f034b0352c0d580d2a069f035980c50ab1042de11f4820023ffc55ca8be6063b818d1190e0c3605ff841cd0c8a05c542ad02ad8156e0f7703e883e9d1f5607d8039e22bd957b416e50b62123a220891000a21062c47ff816411f368b164223013f008a28d7e4360a35ac0d74070906fd040180c748b560b75040047ff81821182c8600084ea1568156c0af60b2105b20b73062c453f029fc091c863a4366235dc386435ac384c100112b4095b07158203c30ac923f43000432033441001558884040407816f80b82a6ca55202aa715590aa2917ce05f402de02df80c10aa0b46a5a3539194c0cab0665811e508f4845a53c50400423f221bc08700e5a0403010184d8429b242ff0470cba7c100108fc8fff05f30aa2910de0438072ba2018080c26c214d9217f82e9e86ac4653019f013b684c10388a255809f817451c97040042ad0101408100b7b02e028848200211f924d00479423d2a98108b408b6048f812404d842a0b42ff05bc0103684280213030d854d8aa734653019f054e0276e0d580628463ba6de833b0357c135c85fa0c6916654304232980d4c8d4e433e01950195609db466f847380970a94e0800aa1f551b0a930511c1bb4031a2a76d0c202887420c820d853ce0676069d826b9213a04e24304241a033d4100108fc8a870db8868982cc815ff0dd5012254ce209ae424d0232c08cc081b44db020dc4bb8222b02e2a1821444a34ee48742a2b463d8137024ea8676465301a180d580a6642820628823f2a23854308ca60667819f01a76048942e2a427414ee049a2e192a0255098a23854308ca614f1217e150541a200d580a9a4314214f0919431ec54148ca6035401ab00c50850402e88c2694e72829823f2333c1abe29e24244a18d116ee049a2a250400423f2a7b5344c04894465012681196046609cc8a7c5194c065214f12206d16ee08374bdd06ac0b32818a118f49702511c1bb4031a2a76d0c2029e2465301a202cca0a9a453ba3a8823f2333c0cf80d3b0244a427414ee58fe0c5086ac46ad2356d194c065406558333c0d68068a0bbb8a9a82002103110f41001101e040814dfa2f9817ce0c5f03042352d1a9c8ca6065581aa819961f7b08f3040042e2a49a00d3c8479432a010a0119e08ce0213033e81aac1020187d040047ff8a5b50ab40abf14cf8a0a512b4095b071701d240ef2078203c221e181e1c078a1473aa3b54ce4100108fc840a51010400423f23ffc505284ac04ad0256c0e92078203c221e180f1428e7447f0a3d10a78298650c0818a118ee06344b3026de94bd8889008f48628433223329194c065406af818d10c785f4608fc845902488a5d9183ea5ba0c5086ac46ad232980ca80d5f035a018f831a49b443bf4100108fc8fff14422255c0958095a04ad838ac1c5c074903bc83bdc0f04078443c303c380f1428e7447f0247851da28f4429c014f00a720eee54a2232980cc806790356011e90c508459045b0247c183e0eeb48058291d486c11f90cbc0662033e0357c0c68a9250314235691abca224432a032bc08b20491035a033380c7c84794234a1df9165e05a8149509b40524c3bea0c0c2926077d28c00bb542b192b34307c18ee063c030883bad0a42291b023d233290ca85f4608b2290f023ca33290ca8067a04df83b990efc873644fb02558beec1190520011a61dcc8a6704fb012e80a208dbf4370235ac1adc06c9038481b98211264fa51ee8cab067b026fc0e6c8ee643bf2255813ee66ca0d220598057b28ef854d21a21194c065e033e227383bf29b4877d411f9150e04900299011e95186199208fca8d9031421ab11abc8ca606578333c0cf80cce0244a11e514ee049a09d9047e460f8a32408f486644665a329819560ccf033e0357c0d140489453b82769343a2a6a08b22887144aa296c150e28bf4653019f01abe11f113b5047e43320352c08f2a8b1031a21ac11acc86540657833e819ac04ec424d0489823f218b1190e0bff03042276917de0cfa43bf2195035d206680844812250930048e45ab81cd9110c092f46cd2367d1ad60d77038481c38200c0c860c75288e031a214f017fe0a9a44ed24e50344411f91abe8d664653032bc0d100cd64f8f0c7a030889f3822e4100108fca86e440b021bc08700e5a02400171524d01512069da34f908f48ca60655819800d5806b10314218d10c2211720800847e5414a2ad80ab80e4603be03ddc1f540fab1410a2bd91a3e86904348a1a491a4c873c47cda32980ca80cab032b032bc199e0670033e01aa819be0d0e035481a281a9c06660357033ac08f2847a43142a0e009128a7704658119809340a9a461f231e80a080bff0a5ea29990c1089bb09a3047e447f022d809200c26454d2316818ee053903042666c0f6284ea025c013f0c9ec10011036865249002329817cc0be706a586088200211f91ffe0559055b02adc1c8c0eaa07bb81f441f4e8faa07d581f600f98a72b53aaa307c4fb6a7ed136f232980ce00676033e0357c0c68853c05ff89fcc15348490052f014c008f489ae06652199913b4861c032a01958131e8cdf0675012e4268c1a250d148654065581aa419969b7218b40532136a011e90cc88ca60355011e919968cab034502a690a720c3e459783e6d158c05a84af1047e53e2a31e80c2227ce022e011e90cc88ccb4653032ac199e068a4f8f047e433021985194c0654066781a2409128a771535047e53dd818d11abe8d664653032bc0cc80cd613868479823f23ffc0a780bff13d2811e90cc88ccb4653032ac199e0676033e01a281a5c0d4e0244a2a690c10927502772223c2c8411f94efe8ca60332033980d0c0688034b0352c08f28a9a4304214100c8a061c061b82999137604dc026889e2d195606690677833ec4ebe122608fc8fff0663819c808d2898f024d027690cfc85904657834ac58b411f9199e0670033b019f00912a76b0dda218212bea8d4e424d0232c1956102042772263d0ce809ae44db04d1823f29d7c1534868a46558332c0ce80479424d052f509dc90a809a3047e47ff849d409dc849a0447811e519968cab06970590823f218a10d588d5a46ada357944488ca6032a032ac195e045903310333c0cec067c06af819840d140d4e0667011e54e6a0489453b812681534a736031a22ffc24ec182214be117208fc88fe024802a690a720469459783e6d158c05a84acd271b031421ab11ab68ca606558357c1a9c0c16483982fbc0c688f9b456301cf112ac6b2a08fc8c1f136d09bb44e148ca603320352c08f29073031a23599195e0cd60244a232c08cc970208fc8ccf0338019f01abe0489431a229dc17fe10734353235391a9e86540655819581a1c0ccb033a0345808f2847a454d21268297a8504027721345136c299a08fca6de46530357c0c68853c0839a35391a9e8cab032b0332c1a2c047a42480a9a833201aa008f488b6184d0c77060b2353919560ccb023d23e6d08b20ac602d4255982be28d3d1a3e8691434922f98194c0cab032b0357c1a9c06ae0839848c831442ddc0b780b7a05bd816f80ba0221e1337048c424000479423d29a104d3e8400423f21018119e08ce1338a12404d4406284356235691ab68ca6032a032ac1abe06b40345122a830801744376897020800847e440da948c10de04380240054484d2286120a13a11711abe8ca60cc10fff031421ab11ab68ca60655834ec1abe0d2e06a7042950c6885f84c1b0ba702e9018a10d588d5a46ada32980ca80cab06af819841a6e06b40345035382454060845ff888c431a41001080c08ca47510400423f23ffc0b440728039501d701e0c07c203e903f790fe207f40241018c04c788ba705d5018a10d588d5a46af232980ca80caf0329019d80cf80cfe033083418199c081b423ca11e9085008ce0213027ec4c8011721ad48d6f46b581ae01bec0e1620ff0a0e4543814b8135c40aa4b008422073fa25584c62261f42fc81f910f2885a804fba1058667232bc1abc0628430903d5909f80a470200a2dd9209286b806b781b581bfe082a45cfa12f08e9410011ffe0479423d210a4119e08ce0f9f82bd84c16045c4309018a11ab68cab069703538182c8608430005908fa08660820023ffc100c082b1301097b91fbc89564bb50400423f2293c0a50052a048382a690d10868a4653032ac0cbc0670033e0332c0ce82273423ca11e9145678160800847e4918811e508f4845a041b08ea114ee049a0465811984bb885d102fc090e80c5095122cc5256c430825cb823f296644ad8861002ea096f0246215f5423d2116847508a77024d0232c08cc25c045ff818211a968d4e4653032ac0ce0067c033a01344a5ec18d1187c86b0432a0d568200a2dd90b44072a03ae03c180f8407d203f881fd01f7684fc0824a1ae01ade06ec06ff820a9173e857105ed8afe8200a2dd9220886b806b781bb01bd60def06ff820a9164e8b9f42c922bac2bf417440bf205f80314235691ab68d5e432a032ac195e0d0e03450333808f4845a045b8299815348a7711d423eed0fc88ac63e5d0711073fa55582002206d0ca48ca60330019900d58223c08f525720844844110d700deb06f791bc8364a36591ad606b8037b037ac8de410010c50a53b46af220d8195e8caa4ac01089088221ae01bd60def4ab506c946cb235ac0d7006f606f5816482ca42cb9413e86f648329089820023ffc1cf687440737039dc1cf4074003a0a3a181cec1231096904800247e0479423d2206d08c8045a11d4211981cfc8adf05af894dc39f418a117568d5a432a06a285bb22b180b5010c402db237d90df88d6b035c01be00dfc06ec02cf22e7d0bc02bee08fc8907053b8223c297a18d208fc8aee118009475121e048844bd040047ff88e8108b223a6126b220ac08320836045b81168498aa3f5433223329199686664667216880e54075c078301f080fa40fde43f881fd01cfe87e447ab232980ca80cab032b032bc12ac05a8068d819e81a9c069206af02bd90c508569056f2174409f8061e030423da917f624e512722296c14ce817e48fc883a0802a2dc122aa20a9112e046e0228235f91afe8d6b06b701b241b36092f091d0400440da1949194e8ca6032a019801a3e06ac034702bd90c508ade43090187808b884a43c4d040047ff820ac08320836045b8116847ea85a2063381ca80eb80f0603e101f481fbc87f103fa018c01cfe87e447ab225580b502438521d091280c50861a060f891a008f28548123782bd90ad2249a4653019e409c40794427e0291cbdfc10050cec0d1b04d722b7909c4861e033d23da90ca806a6030422fec09f820c6523f08b7048aa882a444b811b808a08d7e46bfa35ac1adc06c906cda3028200a2218160c2473435c035bc10548897058da11453618379a1b2c06f402472226858dc347d0d208ca6032a019d80cf404e2135d0464122602bd91a3e86904653019500cc40676033d026b909c48a5b027e0291c48a6861e07b5280040802a2e716ed04694288844110d700dbe0370827f850f415a503dc81d82cf41ab11ab486ae4653019500cac0676068d819e80d2409ae457b2138915bc854802cc047982e8817e4db7c7b65194c065e0338019f01a3606aa0224890b50ba2226a0c51226a03142307c483a88ea1138040a90a721e2647b5219500a420659065d819e809f87b0208f2854602a4013b917f60628460f8903c15ec8690432a019641976067a3e37040142b482b793dba8b2f032a019e809c2079444fb8221c14ce22dc04152225c08a08d7e46bfa1b011ad60d6e035c01b601bcc0db611d59822823f23ffc47508a4e0527814a00a540e3f03a901de81eec07c107c321f141cec87be43d32255845aa85a811ed232980d581c9d03142307c148e8aa60cbc067c0224813b917f623d042e8818180c5095a60af923cb4357219580d2423c015ed0628460f88f0015ec8690432a019e809c204fc052385efc78fc10050ad21edd432a019e809c20f1f44fb8221c14ce22dc04152225c08a08d7e46bfa35ac1adc06d806f3036d809b20b1b42c109ce823f24b48244c11f9120e048409690480024624cbe0800847e51990206d10562396448381210128e123108f5047e51bc21ab11abc8ca6065781978199e0670033e0346c199c047a423c225180a9004a41135242612136052a0aeba16880e54075c078301f080fa407f411948e7f87ff818a10c3406100309017440ba8235643322332d194c0cab06af835380c108bff11ad818d10b44072a03ae03c180f8407d207ef21fc40fe80e7f44ab232b823f2293c0a50052a0240a289823d211e1128c054602a40129046808d360af8916c182d047e51a4a14a825a44cbe468a8ca60aeba18c5144c196019740679041d27ae043f43ffc0b44072a03ae03c180f8407d207ef21fc40fe80f56473fa1f910b508c060ca48ca74653019500cc80d1f0347231d8415a3298667047a83f2216a0463686ac435723579194c065606578346c0d240cce057b2477423c410050c50861a0309017501eaca301023c233290ca80659041d221e809f822dc04152225c08a08d7e4360a35ac0d74070906fd0401883648aa82474119117ec2c7c2662916c0af90401517981fa916be1104435c035bc0df4082a42ba059e8200a2dd90c3c059807b522bd90d208654032c820e910f404fc116e020a9112e09970228235f91ad60d7a037f0217d15d42e7e1ad48d6f46b581ae01b3410fe423122aa8200211f91ffe225e45270293c0a500529029501c781c7e075203e083e190f8a07c802408241c0c6209560e9988a9508b222ab43562356d0d5c8d5e4653032ac0cac0caf0329019780ce0067c068d8353819d4069206670898040dc85e8314414d0497c19e4137e0f1f427e17bf9144a32980cc80679068f81ab0393a0478457b218a10b300c1f0309017501efe87a644df82d7c0b500f1f504fa431016dc84fc05238221c14ce0462222104004329019780ce0067c068d81aa81036a26a0314217440ba822735138011e119948654032c832ec0cf4083a44df887e8276227690c00112614560c3e44c7a166009a2913815ed0d5b4357235791956065606578353819d40692066704cc43de42bda0800847e47ff8480025a412310997a21bc087008060203012002a242240023d211e10a8c05480a27a1800448e14270a72863486afa1ac1194c0654068f81a3823ba2bda44768ca6033001ab028a018a21abe1427031a218a10bf00d5a432a019841a6e06b407ff81171169e0a5f0c7d222b0ba7944f85ff84275218c18d20cf80d3b084e84ee86530d4b835623579194c0caf066783339109c100108fc8817045381150090c090e075f01d88b6bc48f02490123f08f50ba702e9018a12384305a0800847e47ff84ba93c061c7e42d102d18168e0728039503ad80eb80781078301f080fa007d207ef21fc00fe20fe703fa012080908062e031803cfd12ac1fdb5027884a0433e21cd02e2a34ed0d3c8d3f4350232980ca806560657819901a3e0d4b035401ab00d08068e06ab01a04195c0af64998818a1439ca10a021487d28187c8478486b228184fd4773c200417f8437a0c3b05dd8177815ec8d1f4348a7985194c0cab02a3019780cf80d4e0d5b89de82b60131042140af643f52347d0d228692461d832981956065607b5219680cec067c069d81a280ccc09ae4f1c285e117de04dc027e085cc43001adf442b22218d9cc10010802a14142ff085c9084404020262030ec1874218847b521fa919968cab06a70182117de04fc10b986b7d110c044133531f7c4653019f042f0845910bd018a13f10356a08c808ea100082a6935be85383fbb0c1f02d4209f8200211e908f08546021309de853f1fdd820027e4508008837020d0107042ae866446652332d199c8ca6032a032ac195e0676067f034180d520d4e06af026b90c108628426e030ec13f673e608f4847842a30152018760c3a02ef011a50cc48cc64663a32980ca80cab033c8352c19dc069e065f833ec266204492029040042e2a34ed1a7e86a0465301958195e0664034101aa00d5806810657018a14254081b441b811e908f085480e7ca289c4fdc100108047dfe16ee05d01087a2e9c175405d202b0018a10d588d5a46af232980ca80caf033b032ec0cc2067a0667026b910f604e242a4014b808b811ea3e5c20fe4211013f00b50841615ae08cf057b2166520d6347e08029104435c035bc105484411053845282002100541388ca60329019d81a3606aa040da26b9105604b6030d0831919948ccb433321950195606560351035380d240bab499882bd9183e0612056f23d5909f80b2f030f016a0148e0f6a500c2834408a2889a044b820a908e286b646b70d878200a35f90d808d6b035c035a80d92182244152118808dc123a41628654034801a981ab40af64998818a115bc8c1f027e02cbc0b30047842d401164304486b820d504514229222689e8c19e80d440bab460f816a009f820a142a40138920728d7e4360a35ac0d74070906fd1102823d2116422088b2e435c0def865d019800cc80679068f8352c0d580af64998818210c50856902750275809d2061a060f817500c240f5642d40291c09f8205e50352195019dc09ae503a813890a9004794232016600fd48b5f02cf244110d701bea08008419081ca11e11afc846402cc035ac0fd486f805af859e820021a3815bc861e02cc03da93c4c84784caa01520083204e20f290400440da21ec08b80ca74655232b908f486540655832bc0a900cfa067781a8080a42dd9086208670901a1949194e8caa4657213f0194c06540655832bc197406600332019e41a9606ac065f033e81aac0cef0350021ec2662062844d7211240c340c1f0ff9a2ddc0ba005d102ea0184809c48f56422e016a00a900a470477a11904030861e03f522d7c220886b8037d037fc0b3c8ae7173f0b7647b5230f9165e20010229235f91afe86c046b5835b80d7006e206f501bf81bdc06d602c902e7d0b2c84cc08e92285828d41005110c04410cd9229f8091c86c946cb235ac0d700d7e06b781145112e20aa080285c5484e8599518760c3a02ef0277917de0f6a43f5214e03fba1adf444301104091c99b246cb211c00d700d6f1055048a046f99b28faea7f343f9e920342bc81949195c8ca606578352c0d40109d0c151f8f0fd71fcc82b01f7a8200217151a76869e469fa1a81194c0654032b032bc0cc8068206a581aa00d580cbe067d01a04195c133103142206d08920837020e011e9184c85480283270e0814c100116ee1f92441b8106808381f99023d2199119948cce465301950195e0cfe0e5b234180d520d5e054384038dcb415180a901cb64653019e41a8c10ad2ccb0400440da7df43294100108041f7a0fbfa17f809881f86432a01a302b14100119940cfa04eda2769084c054608f305c5469da32981a2e158a119c7ce20c588ba705d5017480c508d5a42d4019501976067a043d813800f2889f70443811491afc8d7f4360a35ac1adc06ba038481bc01bf410060587216e10bf8457e08009e7e45bb817403d541f2e0f9ba10083e941d254e99a19f119f48ca6032a01ab019fe0628430909fa8200215180a721f3f057b210a415ae04794332232980d5430fa1a3e86924653019580d540666023ca233c61f410013db28ca60329019780ce0067c068d87cac40dc2fbc0bf21ac80f291f19057b21a410d248654032b019641976067a033301ab80c508c1f0309017501eac84fc05239ec08f7d2332919968666466721950195606560657819e81a9c0cea06af04cc40c508449056f21878183e061202ea03da91eac84d102908263c09f804ec4caa02a1c137e1e523dd08d5b4357232ac0cac0d4e067504cc408920ade4200218780b300479423c21518106c116a20550628460f817500b501edd432a019641976067a0f5c075983ca4339c0d4c04d109989eb3820021960197406640673019e41a3e0d4b035602bd926620628460f817440c2405d407ab2134409f80a470f600206d194e8654067d1eb38f5c01e5110fc0887025d0299c1074845921f704004270226fd0832054808f50cbe033881a3808920ade430f07899131e054609d9043104338480d0ca48ca74655232b909f80ca6032a032ac195e0cba033c81a180d420d4b0356032f819f40cef0350021ec2662062842248307c0ba2061202ea013801eac8a6603ca2291c110e1954022923da90d808539035c0405112fc41763cd884310901a1949194e8cae465301950195e0d4b065f033e80d401331022481715213a05de13b71e434e5c215180a721e590f13219500d3c05c54f3082eec57b4347d0d248ca6032b019880ccc0479461d046982002792815ec8d1f4349232980cac067c069d819980b8a909d023ca1310084c276e0800856c02148171508f28d3b465306648200278810a8c05390f19a78e11a768ca603320347c24e011e60b8a909d02b60182122d82bda3c4c8654034f01715213a16654304232981a9c866206558332c0d22788e198c0cca0348011e515ec859808d304004e5b232980cc80ce6068f8352c2cca0af64998817150d3c86a0432a032bc197c0671067d032b839b010b342248206d0c3c05980276211e1131e883609a30400423f23ffc149c0a4f0294014a40a54071e071f81d400ea4077803bd01ee81eec07c107c321f100f8a0f8f03e401204120e0c5e031883cd912ac1cf50e8c87728396c8ca603320347c1a9606a80356059942662062842e2a1a790d4086540657833e80d1c0cae090182bd939b00ade42cc0206d08f088b7184d0b7702e8074cc3b5288670901a1949194e84fc0653019501974067906a581ab0197c0cfa043d84cc40c5084e10224818481e3e84ec43d32221c0974097e052381149134c90e90d8104004ea5076150d588d5a46ada1ab91abc8ca6032a032ac0cac0caf0329019780ce00d1b0351035380d240cce040da4cc415ec8449056f213b13b100bab441b012d008f08468131f0c1f02ea016a0eb5c10010c508c1f0309017500f4c85a80eaea32980ca4065e03380346c10369d6b432a0339c0d2006a6026882bd926620449056f213b10c3c263e0cb20cbb033d026fc1e3e887e04fb8221c10748452422c835fd1adc0dee165d0b76433c826fc1e3e84fc05238221c09740a670229243ed1afc86c046b581ae01ad406fe036b047185cfc19f119f68ca60655819e41a3e0d4b03560347815ec9331031422b79183e061202ea018780f4c89bf07afa3c7d0a4209f732a904004201010c43a4a867c467da329819560d1f03428355c15ec8ad7086b0c3e82002736015ec86904349219500cac0661033301ab80c5086123a0b04004e8222e9c17540560031421ab11ab48d5e465301950195e0652033e019841a0c0cce09018206d141c045c39f91cb6465301a081a2e06a80356018a139f2158a08f08426021404ec8200220dc08380506184d040045f7872c439709cb64653019901a2e0d1f06a584cc439aa85fe084ea18180d3c86a0432a032bc19f4068e06570480c15ee9cd8040da2b79106e059808f104004427810a8276410010c1485790e6481715289e869e432a032f819f40449442709da8200230e8187605de04ed233e919f6865406558329c198e1cbc4201056282002206d08d2083708f11c9d4653019f01a7605c5484e817784ed417440bf20ba6031423c7d1ab489f704438195008a48d0606bf235fd141c0d6b06b701e990db00db60533909482002347c1a9606ac0998818a10ba21c8845dd817150d3c86a0432a032bc197c0cae0901815f10c0c144f44278449857b215e90862120343030329d0ca80cbe067d01124277410011ffe191a42ac81568156c055c02e201c841c8c0ea7075501df01eee07d107d3a3ea81f560faf03ec0101408100b7b02e001e7112ac1b384dc806e9038308bef0d65070ad194c0679034101a201a3e0d4606a581aa00d580af645fb24cc40c5089b704dd013f0386e0a9a491fa23b80cd086694335233590ca80cab032b032bc184c8cbe067d01a000cf00d66028321124204c8a2613f7047e429c014f00a7206344358235990ca80caf0cdea3358123c12260cbc0ccf0338019f01abe123f031a214f01534868a468b232ac0cac069106a782bd92662086a022494bd823f23ffc37681bbe031a231d837a88ca60667819d80d32069c0355048fc091289ae448f06fe015348538029c813a80c108d4e427e032ac0d22057a458f830f916bc19bc0b33047e4344a1a290ca80cab066f819e81996069106ad82bd90c50886a030883d3d097004fc0523813890b50087a048f8114911de8d7e4360a11901ad606ba0cd921b241bf40a9b02a801239223616e219740cde033c81a201a3e0d4b035602bd90c1086284435013a80c220a9a425c01290247e887b0335213880cac0678135d0d5f46b323298195e068806a5833580c10923f02750a9a829e02ffc0c108d4b46a7a32980cac0ccf068b048fc54d419d90cf08ca6032b0352c0d6447ca08fc9b710dca8689809128530052f026b9341a8676432a032981ab406a806130628826e026b917ec867646530d46823f2126011fc0947053b86d7936e21b8345f7813700f2289f704439adf8db5a2ffc0c108d4b46a72329819560670033e01a4415ec886a061b852f51f3c8446027e02d7cc6ac31e80a62062844d721ab1194c19da0c688d5f4358232980ca806a80356069a12af818a208a4892f46bfa35b86cdc2a690d108689434523459194c06540655819580ce00676033e0357c19760cdf033d01a441ab60d4f04d7221ec15ec86284435013f0367e04e24304212e117fe06110c690bef02fd06b7d0c6888860a5ea6c3c24746aa117de1ad6424c0251c14ee1b21054d21a210d148ca60655819c00cf80d5f034886b2815ec857a431a221a80c0c061c21a30a5b063d86c2c0c688d5f4358232980ca80d1f067d069a10af48459030306bbc09dc848e427e011180d92845146b58d7e864382ffc35f684590d80a19501a8e0bf6429706bf47a7c11f919940cfa0b1f88ef831621188d7ac18b1348a0791429703d3d35de048e436626ba51aee070c030c063a844302d5c125e8b0e46cf21ae8379418b10d9286cc46b5835dc1c34070c0803018e916ac321a08a48d7e46bfa35ac1adc06c903780123916ae2c3a08fc9ab6432a019a01a8e06b0091f812253594063445fb214c0d61417e80f2289f70443816a008a48b0e48958d7f829e02ffc15348688468b232980cac065e033e0353c09dc933108930cbe0338833e80d2006a6057b215e92662086a0303011242ed484ee429c898f8d412152009480947091fa333d0cd08ca6032a032e819bc067903410347c1a96087b057b24cc40c1084e10435011d811dc185645ff81e4512de192d44bf0289813ee08870283011491e9e86c04523812e8875411f934028a5b05438689834528498047f0696034bc1a68432a032ec0cf406b00d31821ec0c6884e0052f81e451e9e89f704438691527f8114a19940d560477a232c08cc30fa19be06b0031a214c414be12e608fc8bff09cca1821093411bf1a9d047e422c868ed0ca80cbb066f819e80d60087b0d2281e450a6204e04297018d109709399443501268afac27dc110e045246bf235fd1ad60d6e03648366c3108123a0d2006a606ad02bd90c108628443502ffc18f40504031a2357d194c0cba066f019e40d0c04b830b9047e4d0da1240244c333d19ac8ca606578352c0d580d660304218a117fe0c7a0c691a0d432a032f819940671067d01a9808f488ef4998821a8089204ec4515898f823f219a00d5206b00244a29780a64063445ff830980c1091c20c51047e4ce902a690d108689434523459194c0654065581958199e0d5f065d819b019be067a066581a441ab60d4f057b218a10c10886a060f82ffc0c6884fc0308818f01e9e84b80523826fc0f22843e04438299c09741954087da1ec508b208ef44930232c244c14e014ee053c029c81ec5332284fc0ccd866943376891e0cdea195019be0cff068301ac0097089fb031a21844507c64b508c866ca08fc84894667a329819740cde033c821ec09c225be0802989d46b5835f808a48451422082268112e048e4415236590d7035be334086540348064b511d62bda08fc8668066f81225116c12e210d40af64348a349919560caf06a7033ac0c1089d709a104fc0c9e8653d0ca80cc606ad064b50c5084640234a1868183e0b2f0291065d80c688d5f4358a329819560679034101a00137e100e03c8a65507a7c11f90c22063c07a7a16a032a8079144dfa19e519ee8ca6032b0333c19b4048944932247810f410fe422921ae01afc86c146e3837ac1bde0d6b035d014650b24059643848373c0a1464fa110e0a67025d05f7508c443ee0cf40cff0683026fc201c079147a7a221c14ce05210229235f90d828d6b035d01c241b9e10060ab104590c9982bd91a3e86904653019501abe063442911925847581488325a865403580649431a43ffc0d340d3a03530355826620b5e02cc8c3e823f219a00cf406b40244a26fc2eee88b603c8a307c2f7e3d3e08008fff0bb32255c0958095a04ad812b81c560e2e074781d240ee88779077b81e080f088786078701e240f1404040407816f80b8209560bde018a10c340c1f0c610632831ca060846a5a1a991a9c8ca6032a032ac0cbc067c035501a300d2209da4bb5214f00a720b1f061f215a80ac415ea18ee0634429e027690cf88cfa4653019500d100d460354019a017ec923f054d214b8613411451afc86c146b581ae80d92070906fd01239200c0b570b710d5f4358232980ca80d4b065f033e826625daa08fc8bfb030002ffc309c8ca6065d019900cf2068603440351809f818560c41a31dc0c688bf64358235990ca80caf067d0335831300a9a4805a14e010f4087b422922478123e0d7e4477a35ac08c806c903680123916cc089a0945047e452d82a1c0a60102a4244a11180930049a0228a23bd1afc8d7f422c835ac1adc06c906cd81239110c0b57125f047e4c3c22a1c18f4185c031a223bd0d608654065f033e8c19c18b1137e0a9a4773214e00a7208870777211490a440d7e46bfa1b051ad60d6e035d01b240e120e1e03780373c200c0558453584724091c863a45b3864a823f2124018f40504043d8138053341518128e123f433421950197c0cfa0224902a823f219780cc40ccf033e0341c1a5e0699034e01aa81abe123f031a231d818ee0611063d018f00b220eeb42d40601c30300479423d211643062102a424d0449823f229dc0a7204894234a2478165e05980c0f826fc1dcc89f70443843f90d700deb06f7816482cb419e919ec8654065581a401a34056215ed047e46652332d0ca80cab033d01a28137e0a9a4773229dc0a7209f70244a3bb9148e091e2fbb047e427e0291c2ffa102a4224a1270093417cc028b0c3e823f218b11ffe0a77029c8122516bc0eee461f224782f9888eb0bee83b99137e8cf7432b03368124c887a0229235f90d828d6b035d01b240e120dfa0247240180c748b670b71040144438299c097410fe487da1ae0118c0d6f036b020a9132e269a1976066c033d02499137e10fa0b328578060b21a991a9c86540655819e8199609bf0477a3b9908b208870533812e887dc11f90c5886ac46ad2356d194c0654065581978199e067c06af819e81a0c068a06a7048fc266204fc0bb522ffc0c688c760bb905e110a700a770543814e4091289bf0777224781dcc88870229243f91afc86b806b581ba80d9206d006f301c241c3c048e4803018e916ce089a0251211b823c210bb446f8576881522a69088c0a5b02988297c08a28ee64775a35f91afe8887025d151c823f229dc150e04894248863e85f7831dc18f605fa050703b991dd688872e55047e44eda2769126e11260800847e47ff8596c2e4c84090437810e00e348e57472f820182af685fe04ab02ddc2e9e86ac4653019f013b684c1027e1745831421778186c09db433e233e9194c06540b32a1ac091941ab11ab48d5b4653019501956067c067f0357c19be0d0606a7013b90c10853c0543814e417de063444fd831dc0bf4096f038c22838110e0e3742292299c097410aa1aff0400423f25b8d086216e90b1f25bc0240688a7022a024180e98926802ff023bd0a8c170b43562356d194c0cab032f019f01a9c13310224817784ef43ffc0c508c3a02ef030d8177616fa4653019780cf80d27034a01a7013bc858002d704930224c352c2cca9331063b818d10d608654065f033e80892277a0ca48caa4653032ac0d58166543589234830601d880c50920343562329832945b302dba163e430601d882daa18a20800847e45bf85b59114e074c4934047885dd16cf835623579194c0caf066783338b66c48f02490123f08f30400423f211502d44163e4b41a2ddc2d728ca603320345c1a3e0bba05dd848f015ec923f023d220dc2b141948199e0d5f091f82ee82490047a491a211f91ab48d5b43572195019560656034601a280d2412740244a24d815348c7b2cb90400430602de816fe0f47431421ab11ab48d5b435723579194c0654065581958195e065206678346c0d180d4e034903338247e1331023d249d0210c8466046502b78927411f92c7c8b770b3225995194c06520667848fc17740608492401a991a9c8d4f423d2195019560656034601a441ab60d16093a018a109128c7a049b0a9a840da2328244c352cb31c597c177418220c6886ac46530d5f86a5a32981abe0c360c69047e45f302f9c0be80e5a075f016f00f44860846a5a1a991a9c8ca6032a032ac0ca40ccf033e01a30199606910901848fc08f2847a493a01225126c049a09dd157b038d01d302b2c9612031421ab11ab686ae46af2329819560656065781948199e0d1b03520357c1a9c069206670480c247e0479423d2587d2c2606344300a2c7c83ac100108fc8608430521748163e0af6421482b7910368466022d048985ff15a88200218400ba20ba702ea018482bfe12030afaa57dc10368429057b2347d0d228ca606558357c1a9c57e60ca48caa4653032ac1a9606b103042191031a41001080457862bd48ca606678357c247e0634423ca332d19560d4e0322060883320352c08f28608491fa191019ac863446578d668adf857302bae8ca6068f8352c0af88af6430422c7cad7411f9199e0d1b091f81225126c0466054d21a2919560691255904a4022d011e90cc88ccb4653032ac1abe068a06a7018d115348c8e0c11047e42a4056d909200492023d220e9199486540cb315a5030423059163e15a846530347c15ec8598032202b790c68868e432a06b0835201910300c4770357410011a9686a646a7232980ca80cab033b019e81a1c0ccb04d78299908f4841909c1047e42e2a34ed1a7c86a04653032ac195e066403440345c1a3e06a80356019a4195c0628491f8480c08f2847a493a01225126c0a9a463d0141061343ffc25a412680900055d01cae0ebb265f0400423f2255828e614bb0a8821024086c086e0437810e00e2c0e3e072d8201809001512031a255540b8a8d3b4653033780cf206ac03142184418ee0c7a0a442138425cc509c0bf006284356235691ab686ae46530195019560656067f034ec19be067a0683034dc0d4406b403450353819d410a54a90254c510d40579023b023ac17569514027082a6912dc853904fd8a0f87ff854b0169e14884a8a063e8268a259c096404b1071ba1c6114ce09f70443811491afc951c1aff0fff0a8c011e50a90537e1ad60d6e036c036d887a421a80af20bab4a73a14c414be25ba0a780bff289f0400423f24cbd114c08a7022a0389c0e900751075b83afc1d8c08070407023fc120c04784477a21a80a8c0548027e05379194c065e033b019f01a7605c54a73818d117fe14eb46a7232ac1ab613530c5113310304211240bf244da1ffe061002fc018a11ab48654069b81ad0169e18fa19740cde033c8352c0d58087b0998818a1183e11f402e2a1a790ca80cbe0338833e8089214bd031a2184418ee04b8074da13880b500a47074b2221c14ce04ba087da1188218844aa203e861c131f0400423f2357d0d6086b14359232980ca80cab032b032e80cf20d4b0356032f819f40d3e033c04cc40c5085c542e8817500c2414880997a229c08a80751075b83afc1d8c08070407023fc120c0e9b4477a21ec089205a802a301520202884e2027e0291c12fc0e96425d043a88824100108fc886e021c038f80e520e5b0398013800b50071844fb8221c08a48d7e4360a35ac0d74070906fd040182dc4100108fc862c45a502d6c26fa8409021b021b810de0438071301c581c7c0e5b039802018080c04800a0b850f408f0847942a30513d28888d5f4358a3298195606600356034f80c5085c54309045c8277219f119f48ca6032a0352c0d58069e0304218a10ba217160c588bff031a231d816cc05b20a19863a83162509016be0b6602d9039392866063a463b030dc31a41c250e188d6b06bb835f81bbe06cc02472221816ae089e458b858582e881840273218d21abe86b14653032ac1a3e06ac069f018a10b8a8ba705af82bd90b30393a10d404fc09e824fe91abe86b14653032ac0cf206ac069f018a10b8a8c1f02e8817500c240b660270038dd0e308a4704438299c09740452487da35f908c445a20c5893e54653019e40d58062845af816c81c9c8c37031a231d818f40c77031d213840e12871846b58221c1afc114a0ce0067c031622d7c16cc05b20727211a0131e1020031a231d80c7487094386235ac1aee0d7e036601149110c123a272605c542e804eac0c5086ac46ad2356d194c065406558357c0d440d4e05af816c81c9c8c370316218140c6890a5463b017e00af2063a45d5a1c250962061e06b5838e91b5407010291047480be2135a0ba2061009cc818d11abe86b04358a32980ca80cab06a581a680d300c1642c8815e016be05991c9d053c05ff8182109dc8d4b4653067c869da1a791a7c8ca6032a032ac0cc006ac0338833e80d62062845af839390c3c0c3704c7818d12054861102a301170477c100108fc932f445381150115608070407023fc08f088ef4435015180a90133e031424d4d194c0d4b05af81d65186e135b02e2a1a791a7c8654065581a680d620599431a215e018ee305a0ba20610060b241e10af006b042cca195034d419c00cec067c069d8357c0b8a85d102ea0184020f08bff030e01821131e06a644ed21950135c8cbb033d021ec27141ab11ab68ca6065581a641a760d5f06a702d7c0eb2859942bc030dc852c1800163e182a0800847e491f8480c08f2847a4984a32981a360d3b06af8171526328d5a46ada1ab90ca80cab032b01ad00d14069225650400431421744174e0610031a22ffc186e060846a7232ac0d22057c457b22c7c08522b7a0800847e434301a201a3e0d4b035401ab024468628447f029dc08cc08ca054d2206d0a080c7a041b82999184c857c457b217e4163e0ade430421a3917fe06540358063487ff81d101cee074003a0a3a181cfe0711039b039d80e780742074381cd00e709268095484800240612d2091f84b2124c88ca624cd0ccf4334a3359194c0cab06578352c0d580d3e06b311f68200211f908f2847a422c849bd0d588d5a46ada1ab9194c0654065581958199e0d1b069d8357c0d68068a034901715245404894233023281036883702be22bd9163e2b7a16ee05fe091e048fc2494129b4901a194919548ca606558352c0d5806b1246b0479423d2116425288652465301ab0937c100108fc928a46530345c1a3e12740244a2eec1194493a08fc8676033e049bd1ab48d5b43572195019560656034601a281a9c06920304249d009128a77024d02a6909dc84dc135d0400422d0206d0ac4042915ed0628460f816a021880b2e42db242986f7448c50bfc492208f2924f24470ccf069d8357c247e05c5423ca11e924b006284308018d1186e492e08fc8d5a46ada1950195606b40345048a8091284662497081b441b8af6858f858885af8e7e85af830e873f4199119968cce4653032ac195e0d5f06a70357891ac11f90948094709130ccf466b23298195e0d4b0356035980c108628461b031dc31a41991238a8cce48f8232bc0ba20d5e0c51047e4248012441534853c031a218408a2c10010cc80688068b8347c0d5806284909a32ac1a3c0d3e02e2a2e9c0af88af6458f91de8200211f90cd206b10244a129008f48490022d02a691036853c0214818d115ec86100ac5040042188219c40dc194919548cae4653032ac195e0d4b035601ac40d40062842e2a17440c20060845ff863483322332d199c8ca60655832bc1a760d5f06a7035780b8a8608431422ffc0c2018d216ec90bd430111c082148166056f41958349410050c080b1e4325210b8166c15da134c84f244e304d885bb213590bc4269a15ce167208008caa033a0429c40dc27b839c418b116ac0641161d1064134d05c546530d3b8304245a46adc30e82e2c2f1c325423bd1956332e0c3c1db20b242c9e0c588605217f06c148a1a1ae816ac0dfa0b75040148cfa2d5c220885ba435c037dd1bf48d6f06c7035b80d740d9b0360824bd1174082a444f2215c47d41ae01b2c123a2326108502dca23e91bec8dfa46b581ae80d9206c10247224ec44f418b12310048e4364a1b311ad60d7706fb01c300b748b5622bf04a0049f0227911f486c0435c0d8e85bb21780177e192a0c5886c94366235ac1aee0dcb06fb01c300ab085ba42dca2d5888e412842236855845ab01ba10b748d771bf70d4e465586918268898f86558d4e8832848e824721b250d988d6b06bb837d80e1805b942d9063a83e72221c3c9418b11b2c0dce037e038582208848e42dca128416ce05584321063a87972221c7e741108110c3c9e08a48d7e4360a35ac0d7406c906fd111282fc063e889a05588316235f90d828d6b035d01b240e120dfa0247218e916ce16e61a4c8caf19d709ae09dd06b80d8105410c75040145bb22ae80abc07ce45ab816e9219216161adc1bc20c58911002dd216e516ac111b024721b250d988d6b06bb8372c0e1805584324863a831622d9c0942063a42ac21c251ad6372e0d701bf216ce18ea091c84a00b730df646fd237ed1ad606ba06bb81b240d8206e8024721141127e15620df80e16080305ba86b586dc835c06e1832810e8836003658202e11420a208dbf4370a35ac0d7006d806db813644e54100516ec895e071781d281dec0f07027e04125134c86b80dad040145bb216e91bec8df7437e235ac1adc06b8037f037b81c1c0c57431521780173e8aba055f0b278200210a80852145a0c000ad604c789da859ba37d91ad61be216be05a82189106c08470fc7885306f0832a033e84ed434f919561ac6155e100645b721c251ad637da18fe2fea1adc37ba0b640602163d062c45fd82ffc163c863442d9031d831d414f04ed4171515bc90710d3d04004802847e86558caa88058bf6829c828ec28b4273d1adc36da136e26ba098013421adc37de21428be7084ea41d431a418250c148be60326063485f3817f82e2c11f90f8a07f10913047e47ff83e181fbc122609b2273a0b502dba0fec8b3e0fd50b66091d107d134f0b5f0b7305b942dd22d9816ae123a094c04a8091d107d18af107a08fd06c546c7235ac0d700709037e040182dcc30ac5cfc2dd917bc0bda173f063206330489823f21218121c18d20c9805f8182d0c9705ff860a832a068e847d223ed11b408bf105505a80b750ca60d3306c0081b8452832a06a684d709da86bf235ac364c100516ec899a02f1020a9107e135a125416ea16ec86d606ff826ad134c8b9f45e582f6809740bab43fb218487ab42f6c4d5c35ac0d700d6a06c7020a911b423ea0d700e16080310428200a35bc1b1c082a423608fa8360036580df804524228a16e50b7484a0024b048e843d045286b58d6a8443101a82ec09a6851f82f5c268c297c0a382a6a08028d6f06c7023e911f6846c045f082a84f704ec84f7013b1150e403a13de101e0297018d1137c89af429e02ffc4ef417e80a62138a13fc8997105506c006cb011451134123a091c844a105509de4276217f8135c85c542fc84e2829c8151013f6141a13de26fa0b4407c203f881fd0200218b2103684894655232ac334c1938193e18ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19556 23651 == pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19556 23651 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108)) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b42 : f 42 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b59 : f 59 = true) (b61 : f 61 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b108 : f 108 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 76, 84, 99, 113, 119, 123, 136, 155, 169, 193, 207, 208, 213, 216] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 119/2=59 by decide, show 119%2=1 by decide] at ek; simp [b59] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 216/2=108 by decide, show 216%2=0 by decide] at ek; simp [b108] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b59 : CertH5.Sinz.extAssign p w 59 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (59 : Nat) = CertH5.slot 58 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (58, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 58 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, false, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b42 b49 b56 b59 b61 b68 b77 b84 b96 b103 b104 b106 b108

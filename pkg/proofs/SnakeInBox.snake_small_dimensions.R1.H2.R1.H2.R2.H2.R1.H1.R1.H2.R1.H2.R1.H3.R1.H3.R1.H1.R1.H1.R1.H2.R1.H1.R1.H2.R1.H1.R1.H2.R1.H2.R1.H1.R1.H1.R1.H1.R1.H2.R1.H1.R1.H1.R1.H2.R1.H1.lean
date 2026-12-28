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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))))) (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 18143619768329) (.fork (leaf 18143619751945) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454287)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528357404677) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943)))) (.fork (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161715) (.fork (leaf 65424633258023) (leaf 65424633258007)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926090784102505085681668)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 43435608825863) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 44535120453641) (leaf 44535120437257)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644899552838074382) (leaf 122609439694991)))) (.fork (.fork (leaf 122609439662223) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 62127843434569)))))) (.fork (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426780905495) (leaf 103366625961301253300994070)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 66526426882121) (leaf 48934106505241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426767385)) (.fork (leaf 1794139) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 1826911))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))))) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 141302345490653))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 1974385)) (.fork (leaf 62129856946257) (.fork (leaf 70926084186193) (leaf 62129722499121))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 140204310323383)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615723))) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))))) (.fork (.fork (.fork (.fork (leaf 8523833435) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599027) (leaf 17114816755))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768221) (leaf 139105067245805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 141304358985951))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 154751987681179281534091488)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))))) (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095))) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223))) (.fork (leaf 4424077) (.fork (leaf 4424081) (leaf 4456849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4489727)))))) (.fork (.fork (.fork (.fork (leaf 4522497) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 9664421904)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 11677687854))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 942171)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a2985f882dcc13e63ec90ad5876ac175609530ea982d4c13160a8b0b958292c110625c9064487b941592159516e4c2ee46b9309d90bac4972610020ad10ec0828d443930ca10b7a4fb2611461f830456891842e9a0b6d165085dea4593318905fe8892259930cf11f248e22249931f330ee587eac7f120d1d067882bc4469208a304218258c3d863a4891a4c2fc42b561dab04a98754c12d60a8b1544832247c930b311d244b9263b021ec10b7a499263f1a088c9d24c7eb42fcd2a498fd68570c2fcd22498499874cc2e6616530ea987d4c3f56172b0bd58d6227f130bf10494878a4191127898f9985acc2ca61f530e95826ac2cd63589844189626114616c314c4c7b8c12c5318984998d1c42e6621f10fa9831742f5608a29544c2fc410920c490aca8279412c608431a284e22610020933044587a2c3f1609ab04518e4243aa6178b0be5834743cba09f50b7a87e345ee13909840082fc419660c6b0644824a415e208490568856543b0209e506508258c2dea0843051a4e02610020c610f308760240130a530aa985d4c2ca61d530fa9874ac13560c6b04158b7c611460d1d12f8c3174108629f184418c7c63ffa096290f8c24cc3a6617330b298754c3ea61dcb0fd585cac2f560d1d04418228c3ffa28f184218258a61e316ed1bd08280c40e12f7186508ddc6119a17b493b8c2d4c14953b7186008240c2f1a0a9305d085b3416e935718b2c829e42c7208d894b8c5bb416b20a3d0b2c4f9c63cea09cc9738c20042aa609731e508760254e3177904734c9c6134616ad060985c3258e324c10b2c4d1c61a3a16530ee54e1c6110628719968876aa60e315c3068e481c63c7a0a929fd8c7dc43aa61d329bd8c2f0c136d27b1852687932776309a306818fe8267630c1b1c2882bac2d5a35b18afd82bb24b630c011f9887ab448220aed047587bec2bf61f6b0b8d85dac15d61d9b060d87d242ba215410bc887a842be130b1847585a6c17113f319c988d08419da15f10b7d857ec3ad60aeb064d8306c171225318ee485e42726309a3111882e241936099b0eb587bac2df609871518c2bb4646316ad1fa8488c6105217c90bc8857c410363831847585c6a506316ed041e87f7415253fd184d18326c13361d6b0f75874ec2df60987046a82bb419da16ad13884e74618523b11046a85ab411760aed0f75877ea4da3172b0ea98312a55a30c590f8c4cb463aa6172a9168cd30417113cd185c48326c13361d6b0f7585bec130e0ced1fa8c29b415c52f5185cf87844149d275184d185a6c2e7609fb0b438904417120ced0614879b411aa3151850982b8a42a3174f0f0885cfa5ca30a110b088793a4ca30a510bf58306c3ad60aeb064d857ec52213451847e82f8a48a32591046a4e146134617eb060d875ac15d60c9b0643857ec17120ae30f36833b24723164b0fa9875ca5b23175905dc4d64611d6081a92c8c305415c53991860085bb42baa0bd505cf87ab415da326106864ea462ed6087a9548c268c42220aed067685ab476220b89064d8266c3ad61eeb0e9d8261c11aa2711864982b8a762309a30f36830a415c608d50643875ac3a7525118475827ea72231e6d05714a446171208290676484462df615fb0efd875ac15d61eeb064d8306c11760b89042887f2411a9241184fd85a1c50232c0105764c0463ad609da9008c23ac18753fe1842988b825fc3081b0b4d8f40410a13be1842287f6c18761d6b04758236c3db625e1866c854e273c30c010b7685ea43e8e0a970b7b8783c13f232411570c596465c308eb05ad48b86180216ed057685bec3df609fb0eb585dac11d60bfb0bbd85c1c3d460aa3041e87e742baa17d50f264b58610020aa1065082d1272c308030b5a8c5863e3215b890b0c7b347cc316fb0eb5823ea6cc31fad04568918274c326c11710878fa64c32ca1043d4898612a615f30adc4b1862f9634618ea9831aa48c31f55160085db460c30c871030c75ac2df53fa18ff1857f25f43176b0bbd4de8614da0a030bc64ee8613461dfd0ffe85e3412c60a6d0b7182b8a4b4309e50adc4e6861a3a17b518e082f2a434308011a0082fc25d431d530aa94da86740216fc9350c33943b8a0b449550c7ce42ed616da9150c7b642eb13ca1840c821625943176b0f7d4d28661421e7d1b908d70412c530a1864182a0c2cfa2f2184c98258a6e431e7d05fe8347276430bf1068f831fc1911232185f887ffc2c3e17bf06444948619b217389c90c22b42ed9292185bf85f34157d21218b3682e227c4337c10f2c4b8863f5a0cec9b10c33b415da3a218b3687ab4171132218594822a417113c219be087a8a58432bc105f84d0861a36171b0eb5823ac190e09fb1fe0cb00419d92fc18ea187e726f8316ed0bde856f43f392bc185318598c191123c185f882c242e1209629ae0c264c11fa16829ce0c7a4c3ffa0a8298e0c254c171521c18af8877c42b6236c18fe8855024d8308ad05764eb062ca60cca9560c206c7b020a509160c254c16553cc18bac856e2598317eb1a60c75ac193524c1860085bb42b320a3d0aa087f0416b12f418aa482bb26e8316ed05ad87fec3ab216590fce874f42b7a0ae90eae82dfc148616ae98a0c76f43ab121418eb5823ac2ad6171b0aa0856c42be12a4184758c9062d0e2c0114204f10618021f6b0b8d85504136215f09420c206c2d3609fb1fc0c294418a23781867682bb410520b4905c44ce062bc20a5091c0c75ac2ad53d818b088ac025b0308dd0b2c4d6063f8a1ebd062c4e6063f4a09c50aca4c60618021f6b0b8d857c43be209b11d40c5f442a812a818bbc826e26503177904dc878545c012c818fbc8bc04174a09630bec87d64410309e51f80c7ff42f712f01857e83194147127018bfc8ec063d3215409580c206c6603169b1180c31447a03159105c44b40617120a910aa0494062f7209b905fe85d641a3a0cfd051c4b80619ca09150efc82c1274031f790bec4a806145a0a1f063f825fc5803300104d14d0063b020c890aa98754c1965300185c987e4c15c5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8b06258594c3aa61fab0b958cfd27feb0a530aa98594c3aa61d2b06358cfd61106091304b14f7d610020a01187a4d7d655ea16530f9987eac7f1209630678874cc3aa6172b04898220a55eb09330e95833c411063f89048985acc12c61f530b354c3d67f6a26751eba8594c3f161d2b04fa85bd411061f8d175a4f5d617e21f330ec58fe24191216c905988565415161d53062589aa24ceb0929056882bc412661d330b298754c3f560a8b0b958258c2b2a171304414fed617e2089516da8212414920af10ae0854cc12a60cd296dacd2d4110616830fc688ad42ca61f8b0b7a8bad6119a09130bda8258c17160953043548ad61256091306014b2d64ee20baa9a5ac20043a560b2b0b958594c12a61d5305b982bcc2e161d330fac8599415e20cc1041c4b4d617e20d1d0ee585f2c105616530ea987d4c1266088b0f4587e2c115609ab065985d4c11463f891c04833c415e225c9064485b242b2a15e313eac24142c853bd58fff8a5a44592200912ea87a9c3bae3e9892eac200417e216a91ce28ee94422a0c8105b085d843ec208e105a385f1c3b4e160104048a45412c63555068e8772c2ca617b30679826ac11460c430f718578c444a0c3906744d556790a08fd0451826ac2b561dab05d58594c12a61d5305a985fcc3b961fb305798582c3d960a2b04b582a2c2e5615731a5088254632a1561067a82dc43ae21d5d128a830e42b2a17690672877e43e0931958fff89a543e5a2225128a82f8a4d2b0c590f34829a418d21ec70463879943df21e11052885fac4e2a1fea904ac7ffc462a0cf1044a8fd924e2b1d6b0bb58236c2db625e0918ac558419ea1d5d1e728945618ca1fa50bb44a45613ca1ffd1f224845610020bf11f4c859443ca209510f238225c18ae1ed70feb858dc3c0217010ff88582411e21f710ab082c54112a09f917b28594c17a60b7304f98772c1a3a3ce504b187ff475ca172b0ea9876ac72b208a29d72cc66411060c91067e8b64279cb1fff04218d39611fa08a30ad58254c3d96096b1fb2c7cb417c52f658ae985ecc19e61d2b04d587784633208a30fc1897c41a3a0bcb04a985f4c18e615f306488de9412c60c430f71823a43b2e0a390456878942d2e1e110f3282ba477c20a3112308aa426f4b3f0113d2c270c3e313ba5840082fc43f56086b0635829ac2ca609530ea982d4c2ba60cf30e95826ac2fa615f30be5823cc633208a3068e8317412ba0a4311128fa643ca20951062b87b5c3fae16370f0085c043fe216090ecb87dc43bc20c91045682c54112a2501051c827e43c4a17e90b4b82ba455c224109112c200417e21761047085f1c194e1da70433820e4115a08c70f7c8784414a217eb060d875ac15d60c870afd8b00411d939c5840082fc41346152d0ed68df6419020b610bb087d8411c2164705a385f1c3b4e08670b0082c0410123d051bc2823c419e20b151f22891143f560c6b0b298754c106609ab0be58228c1a3a21458521827427c8b0bb904f9857cc2ca609530e95826ac179608831622c228c688b0c5d068e4911613461ffd04b185b8c2cda0a6d1cc282b8a6f0b09a3124287eb42cda0a6d0b938e61415c616e30f618258a730b0c8704c3875ac3dd617eb0fdd8266c171216110f5685e443d1a0d0c9e42c31741086333904b1492163f560c6b0b298754c3f1609ab0be58228c1a3a1e5d0fd685bd4119a17269e82c558413f2217915fc87eac18d616530ea9833cc135617cb0451834743f060c5d04ae8290c2cda08390f638231c3c4a1e110f3282ba414a23be113fcc5fac146222d095fcc268c69f216530679826ac11461fad053685c9c3d8609630b718578c3dc60ae3061c8321c118e1d6b1e7cc78442fd60a509a7cc21cc13e609a30fd6859b414da1727045887c64410209630b7182b8c190e09870eb587bac2fd6099b14bcc294462f3161105c4485e672720d1d042e8eae4114609ab0ad5876ac2ca609530ea987eac1456172b0fd6829b42e4e1ec304d18340c12c634a10b71823f419ea0ae30eae8321c18d20bc30eb58571c2ab60c0705128a5c418fa0b589d5cc31741086333904b187eac10d60c6b0b298254c3aa61d2b05658232c2d060c4d047a87eb4199a1726999cc27943ffa088305dc874ac4a73165304f94e4e63b960bcb0be58594c12a61d530419826ac18e615f306358228c3f5a172705e187b0c3e32096315408310c162a09d10fb84df6610020bf11f4c8794412a21d510f0085c043fe208f10fb885584162a089517cc8228c72b216530e9587eb419ae1ec31dac83474179617cb04a98754c15960c6b06668258c11ea1ee30b414ed6618ba08430b4188f0411ea086b06668254c15953959843982dcc13e61dcb0fd58347418ba095d042188f043ffa09c3044187c64165615b904a985d643ba60af30ef0828e25f3309ab0ed58594c3aa60ccb0ee587eac2e561fad066b8333411ea1ec31a504c66610061f8d05414fa6610020bf11fc48e02419e20af1190c8594c3b161dcb0fd583474663215ab0ed582eac12a61d5305a9825ac15160a4b14d44cc66100208a3062e87974108609630ffe87b0c1106172b0ea98312c13ea16f50fc6832842f693219840082fc41616088b0fc5874ac115609ab1c448228c2fe21ee50598854c42b2a1d8104828578c3d8216650b21827d42dea0cfd0fc685ed411060b8b0ffe8254c75d3086b04b14aba63ffe09170f738205c182e16170ff38311c16ce16e704f38285c3c2e0967047388b24655220091c048a5a47f12226912648594c599129698f99832cc2d6616530ea987d4c3a5609ab0be5859ac5be12269840082fc419e20af106688fb24135615ab0ed582eac2ca609530ea982d4c3e661d8b0ee587eac12d60a8b05258347453532a89064482cc42a621d810f6089aa613ea16f50fc685ed265531eed05fe89e247f122a491d948e02414a615530b298754c3a5609ab06358d62276530cf10578833444a520a530b29826ac7d912529840082fc4545216530f4587e2c4b920c890eee854c45c91) (ReplayFast.packedGroup 6 0xc6b0b298754c19e60a0b040587f645c020c4f12a987cba5ba70bf106218278c3e5e08ad12a98313c3fb20cf30f798594c16a61f330ad9832242c9217890af08bf8414a208eb0bf58306c3c761d7b0fbd875ac15d60cc5052682d34190e1f3b05428be4a4aa71e110f3282ba46efa0a311df04f94e15e61ff30b0587f645c020c4f0f97878443cca0c25052885fac18361d6b05758321c3e762f939600823526f270cd11cc985bd43f16084b0b298254c3f56096305128d24a73271d7105128da4c12a6086b1a498258a6d271fff05658572c165616ab18cc85eb459270ccd0be14d24e17e208b30579825ac19121fd91eee85b44189e1f831fde87cba562708010fff8b3743d5209a90ad4876a417521d470ba387c5c192e0977067b87bdc141e090f058785c3c191e0a8f048087c0417da0c1d0b5489ef411460ac30fc18a18c54c634e30441874ac1656172b0b298254c3aa60bd304f982aac13160c4b0adc8ab7413ca0ce50fc685f0c156a0a35057a4d38e3dc6096304f2856e413e615f30b298254c1116162b0455822cc2dfa3f890aca82e942c853563862885fac18361d6b05758326c190e15fb05c48b0043d5a08ec9531c7eac10d6165304a9874ac2fa615f318cc8ab7250c70bf10efe8200c3ffa2e430b298574c12660cf305858222c2c5609f916a18e08c3dc609630b7e821ac2cd609530fa9857cc2d6623230aca8e80411ca15e10ef0829442f121f890bf587dc43ad609311b91c326c10b60b890b36856441451232385f8876943c2a0865154083224162208c90564831443ee217eb0ff5833443ad6176b064d8766c171216111211c7ab43e91382385f888f0c3c2a15e313a18258c3ee2086b04a985f4c2be6398291e1c268c3fb215950b3b8239419ca1e110bbb82944144a17eb0ff58306c3ad6176b05758326c190e1787043d87cec580208d50eb28c9c417120ae30f3682a4a4e870bf104248578c120a1de1041c859925a870b150f148fe24116609530be9857cc19222a809721c2fc417a60a330f99827cc3c161f4b06658272c15561fab1fc48258c2dc61ee306218578c13c60c4d0ebb822b478062303067882bc419a231831cc1caa0415920c9098c1c2fc43dca0ce50644832c42f121f4d04668fc0c3fb216770f7c878445fc208eb1441c75ec3ef60a4d05a64fc0e15e616f304a98754c1096158b1981c28d42de9230385f8854cc3a6609530ea982bcc15161fd90aca859dc3dca0ce50f7c832242eee1e250bc48ddf278070bf104fc878946ffa2a810648827241592267d05a285f0a6ffb0bf104d187ffc3dca0ce5064485eb42eee17c30bc4899f43ae2377d0b3b87f643de60b530ad9859242bc20a510bf58306c3ad60aeb064d8321c2bf60b89160082b8c3cda08ec9bbec30043c221e6505748bf8477c208eb0b1887dac16b615410f4c8596262fb1dd304d982bcc2c921fd905f0499f6199a08f50b4182cac2e5609530ea982bcc3a661fd90fb8859dc19a23fbd8f088799415d23be093dec2fc4134609ab0ad5876ac2ca609530ea982f4c3e6609f30fd582bcc2c160a8b0b958fe24633209f9156e87ff412c616e314ee890f411ca1ee50f0a8339419121fd90bbb85e242cee1e1105288bf842fd608eb0eb582aec1936085b0b3d8321c2f0e0b89160082b8c3cda1591051482ec461e23ba10fd882dd2487b2a810aca82c443b4a0c650fd2831442cee1d770bf587fac3c220ae9138a4f77617e21ee50f0a8322418920be294eec7df43dc61de3057e85c142cee1d770f088aa7255bb0bf10edc856e43d920c90966ec200417e21fff1da68b27419021f61047082b1c3d4e1fa70b008ef5417fa16a90f768f9741356165304f9876e4183209f91a2e4f97611460bdd0b61876e413e615f30b298254c699a086b14c44d176135615ab0ed58594c12a61d5304f985fcc3f561fb30b0585cac1772088304f28785419ca1f7d04b1877e43dc60afd0fb48231c2e0a1e110f638aa7614a21e6505748aa843fd52c9d840082fc471da0c6119768be3443da38090f28825442c120997116482ff43ee20b151d0e826ac3b5616530ea982f4c13e6172b18cc832444c3b0bdd0bdc4e8763ffe08a30ae182f742d861ddd15f68594c17a609f30f258252c139617b9040682eb44c920c9095f6c74ac699a31990f718258c10d609530be9857cc192217b890f6c294c2aa616530ea9826ac699a0c6b12c44cbb613060a3704518e0241356165305294e3b64cda376d17c68260c146e356d04514ddb610020bf10ff68b5b43ca209971eb6c8b2411e12d6d8aee8f9b26adb09ab0bd58594c3ea61f330b998d9b27cdb278911248d9b67f120cf09336c200417e2095114568be34705a1eed19d68594c12661e8b0fc5857743bba27890b7a8fe2415e21ec1051a4ceb614a61f330fd58fe242bba224905788962417e215ab0ed582eac12a61d5305a98262c15160a4b12e4832242d9215950ef189d32515b080104c1857b43fda1e2f0451826ac2b561dab05d585eac2ca609530ea982d4c3ea60a530f998762c1316172b052585ccc7f12319905788972458420b310a9885ed45c91382d85f88be343dda24cd1a668594c14a61f331fc48577411062249059585cac3e560af104a98754c16a6098b0625876ac2d1625c90451832242bc616c90aca4f3363b02153106444d3363a5638cc9266cfd34719b15dd04414a33612c609ab1066c594c3f553f4d8e958594c3f56274d8b618258a769b0bf10b3e879f412fa15a70beb827b4145e08830e9582cac2e56165304a98754c14a61f3304f98262c3a660c4b1c048fe2419e20af112e4832242d923f8d856482ee25f1b3bd505638265c5a6a290d0451826ac3b560bab0bd58594c3aa60b530fa98294c3e661d8b049587eac2e560a4b0b998e0247f120cf105788fc34721a0963060187e346b813f0d840082fc411060a83052e87e342dea0ca10bda8b4363b020b31056883222721b17fd115a4a43610020843062e8797412ba0a431ffa8e0246bea3df50ec0832842dea))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7d18d388e9c5b4e1653049987a2c3f161d2b18cc8d59c17fa3721058182f2c105609530fa9857cc171617531c0487bd446ce1d810bda87b04119a08f091b3c20043e420aa104dc4d59e10020a83067a8c99c1a3a3e4505e58254c2fa615f306488a99e2e4215b89933c20042b861dc305ee856e42be61df304a98754c3ca61e3313d382804146927a784008760419621ec1047848e9e6e4e165316d3c27cc3b960d1d1b908a69e17ba15b898d3c317419fa165d045187e3c2b561ef90f088254c14a2160b0bf587fac2e0a1d6b0bb582cbc11b616db0f32894826e4f08010fc5874ac13563199045183174444e1ddd068e82f2c105609530fa985f4c2ea6380904fa82c0c7c8a1f2106484889e2dea0af506308e02416061e5304a985f4c2be60c9105dc4bf1e10021fff15898335415aa16d504ea82474184e16270f2b8555c13ee1eef062f8797c2abe1d5f0faf8237c1a0208810ef682074139e16a911cd884ec497623070fbe8a9ac750e165306798282c11161f8b0b15874ac115609ab0b7a85bf4633208a30f6c8576413f23d870aca8fe242ee208b3065982acc2d6609530ea982d4c3ea616430be9857cc101608f30b3582c1419222c8111c3c59143bf13d8785f88239413ca0ce504b1821ac2cd609530fa98decc2d66178906444ea1e17a61f330439827cc3f563f8904b1827942b2a0a8b0b458754c16a60c4b0f9585bd46332156106488de92460f0bf10fff896ec5f7609630b71895ec2ca61f3305b98332c13960aab1fc4832242eb2178911fd8565411ca0ce5055c8220c2e5609f90ea98312c15ea1f8d0be185eb44f660ccc91fdc2fc419160a8b04a98754c3f660af30e998312c3b5616f504518558418861f2f0474827e43c4a0a390456857843f120a510fb885fac183609310eb582bac53660c9b0afd8765410aa0b891d88823b24af715d30bd9833cc11161f8b0e95826ac2dea088304518558415720c430aca823a412523f890ef082acc14720b53047985d625f771fab0b358594c3ea6088b0e9585acc11063f89055c856524b7709e50ffe8220c3a561f2b0b2982d4c3e66168b1fc48565255770b7304798594c16a61d2b05358a7c249770bf118ed8d4ec59160c89043285e942eb2360b05b98254c2ca615ab04558b4ee2c8608a29a9dc27642eb216fd05b98594c2c55213b85f8823242fe21e290f728bd6c63b6383b0fbe82764189e1ef90f088fdaa70773adb0ffe8220c3a56172b0b298754c10e609f3062585bd42ac21ec31bd285e7c162209f90fd68d58a63b715e306328fb6e1146175904d58594c16e53adb84b187eac10d6165304a9822ac135622cb13ea8228a51b70a510fa487fac2ed61d9a97adc565411160c8b054585a2c2ca609530ea982d4c10e60b7304f987eac3ba61fb305798312c3b561f2b0bac877842dea08a30ab0827e47f360a390441823a43ffa205b86218258a7f371f7d057e8fdac12c616111bd28ce6e7c360b8891cdc8aac3efa2d6b0464878a43dca309b0aca8222c151616530ea9821cc13e61fab06258a9ac2dea0af504b185584160609c318b04c26e3b4a1de31d0d8258c3f56086b0b298254c3f1615f3116582bd419a20b031f7582ee4171209f91f0dc2c4419360c51130dc75ac2fd53a1b8f0987ff477d60cd1180d8254c3c5616fd05d28dfac3e5d301b85f8854cc2be63f8d0fb84dfae13460a311af54efae1346344b062782e943e5e3eeb1af5c2e24133632eb0f758261c11860ae29f75c58443d5a1f490b8685e6c15d60a7a9975c268c1936099b0eb587bac2b0e0987160082b8c2d5a16129fb5c29442fd61feb0eb585dac1936087b05c487ab42e192d6b85f88b6ac12a608b30f15821ac7f120c8915358258c2dfa086514354a9ae15fa0c4f1135c7be43c2208ad052885c3470d73a910ff54a1ae13ca1ffd0aca8222c2d16165305a982f4c13e61f2b05dc8f6ae63320c9096d5c5f4c18e615f3042582cac2dea0af518cc8558416060c91156e82ee419ca1f189155ca0ac112a09290f148fe243e6608b30b298254c2ba617b306798282c3f161d2b0ef085bd463320883061c8558416e2177116a187ff4189e1f691b4985fa42c8a1ef90f0882c1414a21f2f040d8789415d22ae09415c2fc460161da50f0a8b22c651608c90bf888d2c5e9622cb04a98774c15e6086b1c658778412c608390fd28313c3e5e1ef90f088d12c4ff20a509165c54cc2d561f710e9882cc42f8538cb8fd9821ac12c60c650fd2833a25e970bf10ffe8cce411060ac91fd885caa46970bf106688ee2c12a61dd30fd982bcc10d61de11a258313c18ca083905d28258c11d233390ab082b246be9344b8f7c8784414a217eb0ff5875ac2ed60c9b0ecd8908c17113b8b842582cac2b5616f504418228c2ac21ffd0af18241412c61fab0b298574c2f660cf30585823a44e85328b85f88ec2c10920c889645c7ccc2d6616530fa9874ac1356166b04418228c6e171ffd0af18258a7617360b04a985f4c2a660c730af982cac15e21f7118cc8558419223e0b84dc875143e31360b85f8822cc1956086b064485e9414ca09630ffe8590c7017088314388228a60170bf114b98565411160c8b054585a2c2ca609530ea982d4c3e661fab0ee9826cc3f660af30e998312c3b561f2b0b7a8228c110615610fc187ff412c609f906218278c3e5e08e90f1287f64189e0be10f088799415d225531df0831bc19a21f710b24874c419112973847287b9413ca0ce506378c4cc13f23b331a598eecc2f1237b304a987ecc3fe6160b0435823a43bf20963062187c126f67369313d9c24c453653bb385f8832243e6616530ae985ecc19e61de1061c87da253670c011b91875ac2fd60a510628830442b221e911959c2e242a82169b1659c23ac3ed534b390598254c109636930eb885bd241670bf1045987ecc191216d104744ecce2ac216f506258592c3aa61f530b95875cc11061eb9042c4c4ce13f237931f298254c2c6615ab1b498228c12620cb1056187e0c3e9a0a2516e98258c3f56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbccaac0c2004171617b505e1823342ade2c8f04788954c112a0cc13f40c28e4129d5e818400876043bc209d10f298554c2ea60af104a98754c3ea608950af987dcc10562500be40c5bb418c21e611c048294c3ca615530ba9827e42ca609530ea987d4c2ba608330499833cc3a5609ab0be9857cc2d561f73041587784633208a30bac8324415861f831cff87bb410ba0c5d04ae8290c147216af04e8822b4112a1e250fb8824c48c020bc3055f87eb4482208eb057d87fec179a1e750fce518062dda156f0be187d34c0020a510bf587fac10361d6b0bb5823ac1476157b05fd85dec16b60a4d0fce82d34133229710b4282b12c0030c010b0883044536617e505c48326c2d361d6b047585fac3ed635ff8628897fe3d2215409cffc30041a3a37211a668770c2b860bdd0bdc87df42ade0abf04728ddfc7ed61611060882e245366169b0438823ac3ed615409bbfc2a243f6229b29dbfcdd7c6cfe3e7f1c04833d414a617530b2987d4c3a56082b1b9082a0a7cff3e3f175f899fa6cff083515ef499fe10020d1d0ee582f2c3f96082b0b298254c16a61f5304998282c3a5608ab04d585f4c2be60c0b0ba98c66411461d81064887b0413820af10b2182254160a238719404bafe10021eed149f87b04158209c1199f82bc4126615330b998594c12a61f530bf98b69c2c160cab0bd5878545c022d3a999fc2c54112a2da70b29833cc2c5636a11a664a4fe1002313f8ec08df7c14a53e3f84008280457be3fdf05fe82464587e223f84a98262c14692c3f8400854cc2be61db90adc82c84162a0cf09fefc34743b9637df8b2989f7e3d160a349defc5cc4473d2bdf84d1879742aba0a5d0451856ac115a09530ee982bcc3bc2083904a787be43c220a510bf587fac18361d6b0bb582bac190e087b0afd8b0042e1a08ed04fe8fd426ebf080117e787bb410ba2aaf174f8f67c14022a5f1a4b8e65c13e615f30b298254c13561ff304518290c2bf12a5f840082c5419ca3f9f0b7a832843d6a0cf104998c17e2ca60aab0be14fe7e3f160a4b0b2982d4c15560b3319cfc33c4473f1f310be14f67e1002336f0b298294c17a6087304f98762c753e1d80974fc7df419fa226b04a74ea7e663e16f504258292c12a60b5306698774c15e60b3305d58228c3f060a4304ae85abc763f09f90f12881ba663f2bef0a99874cc1666173304a98754c16a61f53057985cac2ae617ab18cc8228c192217b505e187e0c1486095d0ab785abc18b20c250f8c827e4137225530f0a87f64129d2bef9177876ac17561d5305a985cac2ae6319914f7c32442f6a080105e18233419e208f1058a85b0455a22a809177c228c3f06095d04568ddbc12a60cd30ee982bcc475e2cd704a74ddbe3ce60b2b062c8c664735d336f84008234c2ba609330b39833cc3f161d2b04d585bd4633208a30fc1831741486095d0b578316413f21e251037876043ca609530af98e6ba40df23af04a785f843c220ae90f328570419a23be091d7c200410721fd906608225415e139af8be9831cc17160c910bda82f0c591e1f19058a826e2555f0c610f308e02414a61e530aa985d4c13f2165304a98754c3ea615d3067982c2c18561d2b04d585f4c2be61f73041587784633208a3064887e0c18ba0a4304ae820e42d5e166504a7878943c2225530528855bc10360ce50475894042fd2374097e7c9b3c18c2380905298794c2ea6165304a987d4c3a5617d30af9820ac63320c91068e8dc8417ba1db89367ce13c474e0b1506728cd3c591e095305e583474619e1ddd0b7a4c33e3f160a4b0b2982d4c14660b3306788ad3e2b860cb099a7c2004549e16f50fc58292c2ca60b5304f98772c16660d1d1b90833c412320b210edc4a93e100209b506508347419e21dcb0b29824ca709f0801104782c5419ca398f11c78772c2ca609330fc58872419e1238f868e8dc84136a0883136885bd2731f2c8f04a982f2c1a3a37211a668220c2ca6172b05198754c3a660c4b1c474b23e2c66153304258e23e19e216f50466832c2411f080116d38594c126616730fc5874ac699a16f518cc834741796082b04a987d4c2fa60c730af985d4c46ce39a1064887604178608cd04dc823c4681f1f190b6083162701f080105f887ffc2e4a1f25045283294154a0bc70fe38215c14ae08f7057b82bbc2dde0c1f0b0f8247c1a3e1f1f044f830243c1217a3063185b3c2d5235e7198b8a9dc5b4e1653049987e2c3a5608ab04d58d334633208a3068e82f2c105609530fa9857cc171617531c0485bd446ce3e778bda823343b0208f11d3bc7b442c852a778f7682174732e32b70f308e02414a61e5304fc8594c12a615d30679874ac135617d30af987784633208a3061c8324414861f8f04dc82cbc3c220ae90bf48789414a21659155bccb84103532b784008a95c686e09ab0ad5876ac175617ab0b298254c3aa60b530fa98294c17a608730ec5828ac2e560a4b0b9987604633216f5064885ed4137222370eae85b0412d208f1045887c62446f1f8304ae822b475ad343784008228c3f060a4304ae82cbc115a37570b298294c17a608730ec58760475ae09530f398212c16560c590b7a8c664192217b504dc82f0c3e313ad786698774c15e61fd90fc78b35e2fc21ef90f088570414a20cd10ff585dac2ef6174c9babc5bb419e61fd90fc7827e43c4a1e1105748799414a23be10bf58206c3ad608eb0ab582fec16b62c710fce4a95e13e61df30b298754c19e61f8b0e95826ac2f1616f518cc8228c2f6a1f8305218257417860b2f0fec87ebc3f1e0c250f7c8954a732f0801050083184692e09f30ef98594c3aa61f8b068587aac2dea1eb516b085f0a692f080111b385bd410960a4b04a982d4c18660b3305d58228c14863416998bc2004482e1e5d0aae820d4114609ab0ad585eac2ca609530fa98294c13e60c330b0585ccc70121d810b828d05e13a227e6920bcb69c2ca60a0b0f45822ac135608a319f3828d24fcf08f1059082284137133e7840087b0413820b050b214d79e1002) (ReplayFast.packedGroup 6 0x40f10b7a8212c12a60af3061c827e43c4a3fbd0fc7503c618020cb51bb78254c15e60c390fc787be43c221e652768855043d2208510bf587fac3ad6176b046d859ec2db67571866c87634141a1738a2b8c2fc452d20c88acb8c2fc43c12090914b48802463123e98a0b8c200417e253310ec087504b4e21e090484878a463120af0ad38c2fc48f6209ab0bd58594c3ea60bd30f99821cc13e61d8b0b9982bc411e21629044a824a4ab2223211d9082a947aea0a2d05538275c2c1e0a1f052f825fcca621fe6a3d8c7ffc11460ac304218290c18ba095d2d58824cc3a6616530ea987eac2e5608830ffe9dac412c60a2d05538275c2c1e0a1f052f85efc18fe097f0ff385aa4ea6176b185f887c94114a0aa5060499142b5630af10478858a4162a08950494902c4d9617cb184fa89b442d056cb185f8992c4154a29691f4c592c6d16216531eba8318cc8a168b184698574c19e615c111d785f8281631fff051682a9c13ae160f050f8297c2f7e0c7f04bf85abc3fce093f0456980c2a6630a530f298594c12a609330fc582e2cdc6175318ea0994c2aa6317330578594c6127e08ad3b18826ac175617ab0b2982d4c3ea61d8b052585cccdc6316f51bb8823c2ec630c01045182b0c1486095d0b57980c411e2153304a98334c2b8215e104fc93b442a821e91042885fac18361d6b05758321c2bf62c011360540c6aaa20b88b018c24c4dfa140318fc68c6644da209f4b7e8c3004e7a20abf0fd68904411d61f6b057d8550412ea0bccb9e8c30042dda0bc30466855bc2dea084b04a98334c2b8215e104fc9e7469da215410f4887a6410a217eb0eb5857ac17f61fa10aba87e729da3156b0fb5875ac11d6159b17f0828c4aaa16ad1840082fc43ffe5e910b9287c94114a0ca5055282f1c3f8e0a57060f8587c1a3e089f06048782418c616a91ccb9a54419a2755104d5876ac175617ab0b298754c16a61f53052982f4c10e609f30ec585cac2ae60a4b0b99906443b017551abd08228aaaa309650fa45954619e61fd90fc7827e47f796951b2288594c12660cf30fc5826ac6e4e08f10b7a8228c119a1f830521825743fde0b2f0fec87eb4115a1f8f3f20891842eda09f90f12878443cca0a3110885914610020a5305e9821cc13e61d8b055587604ab2208a3062e82574e72243910478854cc12a60cd30ee982bcc2b821fd90bf05ce46137215b904018324287231d450be187c64119a0c5911c885bd2ab231dab05d585eac3aa60b530fa985cac2ae60a4b0b9990646633229ef0b7a57a4610020bf10fff8802452d231891f4c87d8411c21601058082024522a40910578823c4162a08951f228200cf1223c851a728258af1231fab04358594c12a61f8b05c58ddc42de94091bb889fc462ca65f118419826ac9e23214504515dc463f563c8504b18228c11fa15ab04a9830cc3d96096b3188c7ffc13a21f2d0fd282f8ada2375111f2e8f912ea231ffd1b909944658c20962a288c27cc3b96372105dc5a4462ca61d2aa488c26ac2f5616530fa987ccc2e667210af08c200417e21e810f2882544161217090beb828dc7ad96a1193c488924e4233f890578548463cba0a5d04518a1c42d055c11840082fc43ffe2ae91c078bf1c145a162d0f168229c154e16d704eb8303c2c1e0a1f042f8297c2f7e087f063f879fc12fe0a09048482e8c10c61fcf0b548edfcf90245213f309b3841a3a1dcb05e587f2c1056165304a982d4c3ea609330fc5874ac115609ab048582e2c2d560c0b0ba985bd4633208a32e709508419422a5f0be1823c45ac27ce18b02857e2b9c33e7704005b38617fa6f610ee18777417ba16f50fc58312c619e16530ea982c5417a609f30b958f6ac2f716f6184da82464a84216f5055f87e2c18960a4b0ee18594c3aa60b530ab782b4c16e609f30ee582a2c1666175911c791e843efa09d904fc9ce8480c23f6b0b508584467357e61840083004c1420bfd29d082884140209190ee18570c88c2156f055f874cc3aa6172b044187df413f273a11fb585844182232b2a230c9f7c2ca609f323d083344af4208a33030c88fc2b5540618498855c4c00215951fb5823946efd57a18fc1822b4fc8147a1840082bc411e20b15059085ee2e74317e51bbf54e861002313f040087b04158209c13d50824cc2a661d330b998594c12a61d530fa982dcc2fe6160b065585cac2f56175904418228c13b21dc30efc8cf9af5430af1047882c54112a1dc30ae182f7419620a330b19878cc2ca609530ea9833cc3a56177305e587f4c3be63199064889402c1430801068e8772c3f96082b0b2982d4c3ea609330505822ac13560c0b0ba98228caa421d810f6082bc411e2089519f3879143bf155218400828047fbd45218f7682174f8421e5d0aae82974106a08a304d5856ac2f56165304a987d4c16e61dd3061982bcc2e6617590ef0828e4112a0ba504e882bc2f8432e9f2fe08288413f2742184569a082a8431eb50f9885bd4199a3ac10fc55a08618022411047587dac2a820c113ca082942bf8308010600939042ca60a5305b98762c15561d810bac8750416d20ac32c60854cc3a660b3304a98754c16a60a2b0b958292c3aba31990b7a87e0c148617b50b57827e43e9a0bc30456878942ade46013160831442b221e910aa0831c416d652c18bb58786ac5830c010bf58206c3ad608eb0ab58326c51061541051882ec4171158c1b1a08254c10960b2b0ad585bd4633208a30bda87e0c13f21f4d0466823c4115a0cd11441823ac55814b418628829442b223178b1a0c2bcc14561d5d0fc1822b413f26141044a828e4670279418bf58306c3ad60aeb0643857ec50216141857883344fc8324110ba69b90611d61f7aa720c574c10660933067987e2c3a5609ab0b7a8c664110608a3065a82ae42d720cb9056187e0c12ba0a430b57822b43c4a09f92f409560412a617730bac9ae04147208950678824c4ef0308cd055f87eb4179a24112dc0c23ac15f56b81840083304670208f10bf5824c4119a1d6b055f823ec3f5a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b3985f885fc4109215950672832c43e9a1d9f369cc58d4115a59a8ba9cdd8e4114609ab0ed58594c3aa61fab0b9585a0c73821f7d04b18767c2c6a09e70b548a9aaec730bf10fc195b64dbb254390b29824cc3a560cf11ce08258c2cd61f530b599b0e619121d313a1cc2cc481d1543985f887ccc10e609f30fd58322412c61ee50ffe8e7041656172b0f958254c3aa60b530b85874cc12e6168b067882bc42b2a0ac91bd28241417720c590b6c85992dbb30bf12f6c8594c3f56096304f28e7042e561f2b0ea982d4c3a66168b0578821242b295ed98499822ac9db30af10b688590aadb31ee30b4185cac3aa61d33057892b663b3e0cd1296cc58d4c5b308ad335450b6613ea7cb10fc58312c1496167d0b298754c16a61fab0b9582eac738229890451543663dda09ed0af6877b417da085d2f089766463122009067882bc490b27e59040082fc416021f310b9898e64109251590451826ac2b561dab0b298254c3aa61fab04b582a2c551151598421831744b7640e8bf2cc200417e21d81389487d8411c20809148a9896414863c8504e887eac2ca60832b12cc7ffc114609ab0ed58594c3aa61dcb0fd585d2c2e5634a104b1823f4d83148598f2e82974114609ab0ad5876ac2ca609530ea987eac18661ecb04b582a2c2e562a89044187ff4c6220962b1ccc20041602153122b85766610020bf10fff828b4114e0aa704eb8583c143e0a5f0bdf831fc12fe0a09043193c643cba155d0451826ac2b5617ab0b298254c3ea60a5305b9827cc2fe60c330b0585ccc3b020cf10578822842e620b210efc9026413a158998ab587dac3ad608eb0b7d85a1c7f8140998b8287854174a1759154053c6680d20a210ff399c662d5263193f0c833f4127e094f045687be4d04163198b9987d4c2f5608a3052185abc13f21e25328cc30042dda3241047587dac16b61ffb0aa087e7413d22970bf0cc20043ffe0cf10578832843e6217311fcf85bd4e83209d105218228c3b561d530ba585cac2d066c1984418200c10997419982f820caa83308010fff858043a8250192ef485efc2d5256e8a80cc200417e21f25045282a943c121595044582a2c2ca61d5305e9821cc13e61d3304b99ce4419e20af10ea28d03abbd3080105f88c62419e20af1056885b048ae21ee50564874c416624ee9062e823f4ae125ee984518a45451994ee9a6d48210ce9d156e985f8999a49b52084304ae93da4631235f5057882b448ae21ee50564874c4166274e9a07487ff411061d2b0b958594c3aa6087304f9825cc18b237a4a074c258c2f86086b04a985aaa9ed30c010b76828b4154e09d70b078287c14be0c7f04bf8777c13f23241047587dac13761ffb0aa087e7418ea45698ede85fd2f2d30c010b768904411d61f6b04dd875ec3ef61ffb0aa0879343f3a0a4d0eba82fd2ccd30c5d067e823f4114615ab0ed585eac12a61d530fa985c2c15161733057882b443da216650aca87b948ae21ddf049f858d45d3d5069862387f9cd551406984008760414a616530419824cc13564f11057851ea6a75232211208823ac3af61f7b13d854ea61936169b0eb5823ac16f61d7b13d8536a6100208a33b9485eac2d821f532a98566a6835232211208823ac3af61f7b2b54506a61936169b0eb5823ac16f61d7b2b54c2934129966a98ba69f90416f634c119105aaa610021fff0ef38245c2ece1ee70af38205c182e16170b738c62452d220091fc4833c415e21d81049882b448ae20b310bf387ed43f5a7b2905f35dca611461d5d0ad58254c14557b298b76858d4115a246105b685bec13f61d6b0475823ec17f609bb05e687e74107a1df4a294c2fc43c121ee50f888de9412c5712985f885dd480626e290f8482224bd216e29840087ffc82e20cd12cb896b243a820cc10b6087b4415a268c935f8824cc2a661d33059985ccc145a0aa704eb8583c143e0a5f0bdf831fc12fe1fe7049f85abc2ca609530ea982d4c3ea616a904568762c15e6172b052585eac2dea08a3065a85ed418ba09f905e18220c2ade1dfd34e4927243b4a1e653f405a726bf125c10a4e4c30049da26a890aa087a44176208510bf587fac3ad6176b064d8766c3e920b88ad64c20043b020a530f298594c12a608330fc5826ac171616f5045185ed414860bc304e8824a4591d68c9840087ffc3a820cc10b6087b4415a26bf105168798c154e09d70b078287c14be17bf063f825fc10c61fe7049f85abc2d5208ad238495c24a91208a3056187e0c8b120cf1044a9f6242dea0cb52b248594c19e60a3904a7827e43c4a3fbcab24c300416e61d8b0bac85ed414720bc30579855bc12a60b2b0441877f413f258c12fc493b44d51215410f4882ec410a217eb0ff5875ac2ed60c9b0ecd940c2bf130c010b0885834e71208eb0fb5855043d225b898ec6831444c36167ab9c4c5a6c12f60b890ac887632fb131f8b04258594c12a60b7305799962614721758a2c4c24c4991216f50fc58212c2ca60953051982dcc15e61759051c8769413f21e25394482f0c2ade60013544c3004f3a216ecb944c32c4188a2411047585f6c187617f90bc253226196a7780ba44d6e041799548984d5856ac1756165304a982d4c16e61d8b05798292c2eb216f5051c85ed4112a08cd067855c2618ba0cfd1f6d51c2666de165305e9821cc13e61d8b055583244da120c5d2ac88228ada135591045187e0cdc12157121c88aa0419ca2c8f0ab78254c184a0cd30ee982bcc13f2206eb704c33c4162a089505dc877f411461f833e0485bd41096095306698774c15e63b1ebe04c3004196a17b51bb787d3412a60af3061c8253c3df21e110f3293b442a821e91042885fac3fd6081b0eb585dac11d608db0b3d85b6ceae22882b5f8c2fc43ffe45710b9287c94114a0aa50fe38295c15ee16ef060f8587c1a3e16e705f782cbc2d526ad1045695bc42ca609ab1b938228c3f061e2532a855bc617a609f3064882ee43bfa42f1062e82c0c11462cb504fa50bc6e9e20bab05a98292c81e216f4ba78c228c3f06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54550fb0823843d4e1601058094364a6ca0bfd1f2e826ac2ca609f30edc83064188e16a904fc8d1743a4d4255840082b541a0208810ef68207490895455840082fc445920cf105789065415a216d10fc482124a1b2741505fe887b43b0208a1059085b0c9b2a73950b29827cc872a1db8b9cac26ac11461ee32f6c50e5616e61fab0bac82bf412c54d959a668220c2ca60b2b0b95827cc12a61d530edc87ecc5ce208e9394a5065610027e152d8a93254b88a25bb04b19db9410867845066085b04f3ca729585b98772c2eb237213e4ac28e4110622c105795325610020bf10f0a8c76c591624cd1ffa8aaec191263990bac82b243a620b310ec085b643d824ee93a8883474110669110ee556c56ae1275150ef1827646b920b730b2982c2c13561665268ac24141145751585f8971148c2a16530f99827cc3b960c89068e8dc843dca0ac9130e5f856a02a72152e22918542ca651e5047e950528c2b088b04d585654114609e514c45c8563bc654150b29822ac135608a304829305618ba1642ba0ad7394ca09541585f887ccc3f5651e506448258c3dda0ac9148a5405610020bf136f28b22c191215310564874c41662333931f28594c14a651e50ec087bb43d825de8b1f2c26ac699a08a30af1903a2dbcb5c4512dd8258cedca084328f29e7962ca6088b1a66856543dca4570a8f2c2fc43e6609f30ee5832246e421ee51fc65db96114609ab0ad5876ac2ca609530ea987ccc12d60a8b1eee8565285cb080104c097842b9cb08010f8082204feca167d0f3e87e8c11061d2b0b958594c3aa60aab0e998ef7c19e17f6584008347445920bcb06788254c11421f310b9882c842be616ab104085f0aa6cb08010fff9b69415aa1fd53f32994142b521da90ba38325c19ee0a0f048782c3c2e1e0a8f3ce29b7149cc97e65840082fc415024044a732c200417e21fff3282826a42b521da9064b8283c121e0b0f05479e7142fe24bc504f296194c0c208a30f718258c419a5ed8ac32dde9492220af10451824cc2a66165304a987eac12c609e318be5de9617e20cd1062496e943f065da4add2c228c135615ab0b298254c3f56096b05f18258abb4b62d905fb5b69610020bf10fff921143d5209a90ad4876a43a8e1747064b833dc3dee0a0f048782c3c2e1e0a8f3ce285fc42f126dc525e28239413ca0ce50bbb922942ca609330679826ac15e208a3066885b443f121f830ebb8e8043c4a6c24a452c2fc417a60a3304f987eac12c669250451856ac2f56491104a987d4c19a20c4904b585ccc17c60cf1065882fdc3e9a08ad2a9290b64b24a15f6aa92c2c0cb24a15f720188ab72b24b16352cd45a4963f061ee304f18310c3aee0c253b1282bc42a66095318be5d89619a27c250678854cc12a60af30fec859dc17ee0b670b7c85aa46ef97c2584989009419616c258b3b879942df20ae90422910963fb6083b0eb585dac19360c87059d8c8845f254025bde28754c2de61fd905b3859dc17ee16a90f7c8a6caf78b0c4b046685bd4fb894bc58aca8222c2ca60bd304f99ce42fb8b0bf7296c857dadb8b0bf10f0a8212414ca0af13862824caf38b0bf133628228c135617ab0b2987d4c3e6609f30b998322419e21ee50564826e2cd8b0bf10fc19931415e209330e998594c3aa61f3304f987eac15160c890f72856e46e161594b262c3344f08a6a450ed287854fe8a70c58b29827cc3f5631f10adc5fd1617e209330e95833c4c68a09630435859ac12a61f530af985acc13720ac9064458d1617e209a30f0987ff4110615b90fbe857cc17ee09531975822cc64420c89046482e243d5a0b670b0887d242b361f9b0eb587bac190e0b8716008584c15c56a45ae228258c13ca1ffd0aca856e44a72088aae22c2fc43f56166b0b2987d4c111616b33c7c5e1162bc60c432e7c82742908b080105f8976142d0240458fb0823842b4e0809068e88b24522a1dcb0be582bc42ca61d530419826ac18d608a304b18310c13a15d85840082fc4ca0a16d504ea8589c13ee1eef0aaf8757cc20a16f50fc58212c18960a4b0b258279c3b3e165304a98754c16a61f530f99821cc13e60aab0fd985c2c19560a8b0b9582ccc17561d73067882bc411464705064487b943a620b310564856542f8615e3048287ff46f4a166504418776418b1470585f885fc42da208490b21856542b461ee306728220c76660c6f055c823a413f23792b282c20043b020a5310048594c2cfa1e7d0e958220ac20b080105f887ffc19aa16d50f6a8589c2aae1eef062f8797c2abe1d5f046f8267cea726ab90fc19dbe4dbf25ed90b29821cc16e609f30fd58258c13ca1ffd39fc85654109217a5043282bc42eb215330599856e41386095305a987c643f661573067483162e7f30c8b05458254c3aa60cab0e9993b62dbf315a3053292b6415e209330b2982aac15e21d330ea982a2c2b2a0ce50be187d343b3e1635045691ea2edf30bf1347c8578c18865cf904e882bc412661d330b298754c3e660a8b3c7c573e617e2083306198594c12a61f3306459e3e619121ee50aca5a3e617e2777904b187eac2cd616530fa9824cc2d666c3906785dde617e21fff04f287ff4d2f20af10499874cc2ca61d530f9982dcc13e60a8b0ba585cac1912159504418d72417721f1104265a5e617e27fb90b29824cc2ce60b0b044582d2c3a560cf10aca8220c120a0d1304e187b0c2cca1dd904ec83164e8f21d53065987dcc3be67eb906445d1e617e21fff0f19829cc19621f190564856e417e6084d0fa98752c2d197fb985f887ccc10e60b7304f983224eb7225bb04418d7d42e560ac90e988754c41020bb90f8c825cc2eb216d9062c5d6e617e27eb90aca82a2c3aa61d3304b9833c4159237a505dc88a8418b17eb985f887ffc6b920bb9056487c4419e21d330ea985d2c10996ab985f88228c135615ab0ed585eac9222165304a98754c3ea60cd1051987ccc16e609f30fd5830cc1516172b0b99833c4d6720c890f7282b242b2a5b3904b187ff45b920882ad9cc7e9413a1) (ReplayFast.packedGroup 6 0x53ed8ab587dac3ad608eb0bf58cc02dbdb342104f8537b6684215f0baf6c200454ce0bb8b2f6c59f43cfa0882bcf6c31643aa60972b4f6c2fc43ffe43b50516858b43c5a08a705538275c181e160f050f8217c14be17bf043f831fc12fe0a09048482e8c10c646cd0fff914b43bfa0bfd0401909b4c6da1ddf3876834749a5a1dcab876c21743fce16a90fff95db43b561d530ba585cacca59576d845187e0c148616af049f9adb62c6a08ad296c858c4f2d1636d8bba87f9c127e6a6d042e955b43faa5c10aab6c20042dea6e290fc58212c14960a2105008a97c2ca6095305a999c6413e61dd305d582254692e1de1045182574fb116a6d868e982843b9616f50b2987e2a84db0cb50ff385aa48d5a177537d682174f0da1f7529085e1b618027129049f828843d6a0abf0fd6962642a821f352e085beb610020d1d0ee582f2c2f96082b0b298254c3aa61f530ae9824cc2f6616730679874ac115609ab05c587dcc2ea61683045187dd4b9c22fcf05008328415422a4f0bac8778411e20859044a828e41a0a08e8a356c20043bbe7d2d051082804194270ad068e8772c1796165304a9824cc171608f10ada833443e9a772cac56c2d6452e21fbd0fce5c2b610ba40ad318c823c2815b0cd13b9687d342b6a7f110ec55dcb618026d392596823ac3ed609bb219685502965b17bb120883034155a7388a196c74d417e97d2d8fff876d43b164d2d8b2982d2c3a56652d842685a0a8a5b08010441874ac1656172b0b298254c3aa60a53043982dcc13e61d8b06658772c15560c330579874cc12e60c4b0ed58228cb79a1ddd068e8217412ba1e5d0521831643fce77cd0ec09c4a4a8320bb5058a82254178608cd0f8c823c42b720cc132c45df3610020a010650925d413a247a0ade6dcb34ab9a09dd0ae182afc3fce09f931268777c2dea1fd52e08824faab9b16ed068e821743cba0a430b7a85abc3bbe1e250ff3827e4ca3232410475826ec3ff61f9d0b3a915a28d9b48753cfa8277417fa52cd3966c5aa43fcd52cd840093a3414420a01048c9f53412620ca10f9885cc416420abf0ab787f9c869a1ddf31a68594c13e617b9047287eb4127e09f914d998004ccea1ead05288b004183608ed29a6c2bac2bf5634d8fc594e32869b09f931265f5363bba15c3055f97934175617ab05a987d4c149617330ff3827e4c49a1ddf0b7a824fc3faa4460af26c228c3f06444d0a9982ccc12a60b5304c58292c3fce09f931268cc0c3bbd624d8b7687ed4648208eb04dd87fec17ea17f50fae87e72889b0c010b76833c411e20b15066887f9cc71a16530fc5827e4a71a1ddf1920823ac3ed609bb0ffd855043f3a0b350fde87fd2a71b27df0b7a58e3615a609f30b50856e41622093f2f469823413f20c010b769b38418a217eb0eb5855ac17f61541045a87e72bd1b1fd52bd05ba363d5a33b0a746c2004901a5a0d3d069543411460bdd0ee187e0c811a16530499874ac11560cf1047882c5419a23a770bdc876043ca609530be9832446332093f3046d4b643bbd408d84008294c17a60b730bf9876042eb235c90efc857643db24b750bdc82c5419e2153304a98334c2c160cab1d3b8cf9c2b81550d84d5856ac2f56165304a987d4c17a60b730ee582bcc2e6617591ae4833c42bb21ed9058a82f7496ea2500bd06d3034534d5a0d8400827cc2be6165304a9824cc115609ab0f29997d411e14c0d858a833c41266165305e9827cc17ba1f0d156e52036afea0bdd0ae18770c19621e330ea987f4c3be64b750bdc55fd6162a0ce539fa8ad3af7eb1d530ba585cac97eb084d05415cfd610020a330b198594c12a609330455826ac3ca60af132fac228c74ee1d80bcfac20041a3a1dcb05e585f2c3f96082b0b298254c3aa60b530fa98234c126616730fc582d2c3a5608ab04d585b4c2fa60c730af98242c17160acb0b5587dcc1816175304519cdd43b023a770578823c4162a777539c8875143e320c590b348590aeeeb17590aec87b64c14215c0bdbac7eb43f6a7489192052dd63e1a0c90b9bac20043ffe42752e3a95484127e3bdf04788334492ea61750b5c85c443e426ed50541525d610020aa10f0c8b24ac2eb17b90b508200c160609f50eef856d43e9a6d38b33ac3004190e16870eb5823ac2fd61f6b0528989d618221540a13ac2c5419ca339eae3ac8d9cf0ea08f1066685f0c3c327ce105a25e1d6100208a105908aa0290eb08010f768217414ba0cfd049f8253c115a16f935da82884140250d90b149a0843fcd6bb5b8948777ca0d216350b548ba7a876b080105f8953542c520b15044a824a4e5aa71350b4085d843ec208e10ad385804160222c9355a95ad43dda0c5d047e97ba2ad6b45110b29826ac11461ee336885aad666724f3522888594c106617b30b39833cc3a5609ab1a66830e4110608a3068e9d44418860bcb04e8833a412a608f1062c831cc2be63e0aa79ac7bb410ba3e4504019d4d42ca61fab1e428228cb74a15ab04a987b2cda697d3585768c18415c56d358fff87cb29a6b1dbd0fce5d4d63ffe0b4b0e95826ac2d0608a30f2e9c4a4109971359fc487ccc11660cb30b598594c12a61d530fa987e2c16961d2b04d58552c2f96166b0451908d413da25f0a11ac20043ffe69d50b3e87b8c12c61e130b6187ff473820d13068e82b542daa1ed50f778317c3cbe1d5f046f8279c2dea5bd4abeac33b418da0b88a3eac904440220844adeac268c3ffe084d0ecf85a34162209f9062885fac18361d6b05758321c2bf62c01057185ab415d969d5840087ffc1106168304018dc8415aa16d5376ac5bd410994ed58536833b2edab09a30bf287f9417120ae304cd87bac130d4ad58eb58321ae5ab08010ad4876a43a8e1f0116a18fe2410062261045955356100248d5048087c0417da0c1d29b25235684aa795529aa951543cfa097d04f685fb4110674150e9585cac2ca61d530e99833c415e20ad128f254d5610020bf10fb0823842b4e1601058094364a6ca0bfd1c388f972f2ab080105f887ffc2cfa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb05fd82d6c2cb2297105ac832643f3a17f927c1c5d741709778385f8826ac922216530b689c572b70709630fd5821ac2ca60953044587c2c3bca1594aec1c5bb419360a9b0b4d875ac2ed608eb0aad8576c2c7617db0ffd8596417f21ee90b1c823143f3a163d0b3c5da0e2dda0b5b0ffd962b28d070ae92e1e5ea0e3d226274ad41c300418a257dd3941c5a442a815283840a8264411aa743d06285720e15260ae2b641c326c13361d6b0f7585bec130e7883bd0e8268ab1076b033bfe8268c17ee4f0305c48326c13361d6b0f75998729e075d3d0b36937b2ae070b65057159c0e3a5609ab0b4187b8c11456b03854494c0a96075e032b7e5cc0e13f20b66a981c268cc2ba7bdd30815f40e2d0e5d03a00e89042da0716e90aa05340e2ad61f6b0eb5823ac3a7624112c81c5d2411a969038ecd87d2292071fab3881c270c12c55103847585a6ac2070c012901857c2fc0715d10aa05780e13467ffd39018346c2e361d6b04758321c2e76241116009f00ae4070bd10ef85480e3be215d131fe85502f807174904d689142d8070c0104d19db742a8215d10ef899f741a36342104d6875ac10da6e9cb001c5ba42cb140038b8d877c2fffb77fd2dfe57ff61036169b384e53ff613220b88bbfecb004130e1eeb04cd9bcf417115bfdaefe89d4411d6171b0af898ff62b621ff704d89d4f2bbfb0c0113a8823ac3ed6171b0aa087f443be179fd86219adf4c3fa08a2a4fec29b4152571fd845182214c3fb15ab04a98582afdfb0c010628829442d2209913c0e55bf612ee68fd16008321c130e1d6b0f758346c2df6099b2a7e877c2f9fb0c010628829443d421dc10aa0553f617ee0bd13c7e513f62ca60a0abc7ec2e242cda3920b47ec268c8afa08c93dbe82e241936099b0eb587bac2df609870576833b464620bf6bdbec2d9c17a25c1cb5bec5f1418861fa50b8254df613e61fab24de8aa0412c60b110b7182d9cad7a38510628515f617e2707d2a3e832242f122751047585c6c2be21df1049883344e4fa096324de827cc3be616530ea98282c1a166c7cb93ec7eac10d6165304a98282c12166c7d935085ddc630271bcaa3ec22cc2d6609530fa9857cc2cd6487da4de8258ae0fb67bd0ebb9bef43ba267dd0f5682fdadf7b2751047585c6c10621df0b3dec2fc42f8a0c430fd285c14141616530f998782c1912178913a8823ac2e3615f10ef8824c4b37a0ce505a2566f62eee1fd11e20526f63ffa25a0b8dec75dc2f8a17a50582506f615c60a6d0456823b2dd7b1e11052853af61836534d057655af6134609f30fd58aa042b720b110efe87ff412c616e3062885fac18361d6b057582eec2cf60c870afd82b8c14da0b8d047687ab4181950bd86008314414a21e910ff085502de7b0c0116008321c2d0e1d6b04758346c3ed66b3d8af8877c4156236c0a99ec30042be21df105588ea02ba7b1eb10b5887fdcea7b0bc30bbb554f62bba0d1cb29ec258c58c20d1cbc9ec5a643f39593d8b7685ac4198a1f45049e8548ac27b0c5104bc9f8f6602217eaaf1ec3044161a386b05285d8f62ed61feaab1ec300418a217eb0eb5855ac10b615410558828a2a47b0ced046a908f63bf61eeb045d570f652e20b59321e874e2e87b1f3b05758306ac87b0b5d0fce510f62f920cecbc1ec5bb417ea0c3d0ffa520f643da2008b81ec55ac3ed61d6b04758346c2df6169b0ef89997415d957dd840882942cfbb1df11c1889042f7bb0d1b0b8d8d0843ad608eb064394572c7bb09a3064d82a6c3ad6176b0e9d85bec2a7608d506768324c2c2959dd84cc920743ab149dd8bb58756ae3bb156b0fb5875ac11d617eb0b4d8294414220b88bb6ec268c3ed658990475821b42d361687120890074171152ddb98e82002c5bb080104b099572f9bb0bf1326e856e419121ffd05328258ac9bb1d31057282d12f1bb1f3306598594c3aa616730be597e7418b140dd857e87f62febb1df7043e830042dda17a90fd4855648ebb155b05ad85d6c3ad608eb05758321c13f624110f839e972babb08010ec085c64eabb1e532aaec254c18e5655d8530876028abb08010ec08758414a616530f695c5763e660c88a8aedaa744821615d8ab587dac3ad608eb068d85a6c48221df1332ec55241711465d85769e976d43a0cecad2ec2be43df21d8ea52ec5fcc3c1615f905a2589761712086d200e5f17612160b44ae2ec200417961fcb04158254c16a61f5304858302c2ea61d810afc85cc41689605d84de82ef43f397f9d85a187e72bf3b1f3d3f4e5be763ea6082b068e5de762cba0d1cabcec23543a761f3b0eb582baca83a0c1b05285ce762ae6589d067858e76197a173d068e5f676180216ed0bd487ea42cb1759d8fd6831c2ab3b2ea1063559676d2221f32a2cec5bb413460c230b119267615c61f9d0b43823ac3ff5419dab8e89042fd3b0abd068e57a7611d61686b74ec321c15c54e9d8b4382b8c13f64ed4b34ec554c3b01469d84f987eac41020962b54ec26b47ea14a9d8f498bc82e53b17eb0aad8314414a21d5905ac82c442bc217e9063490872c93b4ad50571512762a621d80bc4ecf3441345589d85a982ccad13b0ae3244ec26b415d9709d85c48264418a1609d863e87562813b671d3f8ed3c742b3d5f1da9a68306ade3b1611068653c7664820bf52b8ec23ac1375671d8616964743cc20c611c04887b4ca09731d8b3082184ca0a21ed0ec05f4763a761f3b045d875ac15d61eeb064d8306c3bf63f80ac8ed0ed42b9d691d84d18326c13361d6b0f75874ec2df60987046a833b42aca561d843682b8acc3b16fb04c39e87654620cecad0ec20c4b8396a1d84d187a8c2d460813310ec224c15c5421d90408bc0412c55c1d8ef89b07670623240a60ecedc42f31741da9f685502a83b0c010ab58326cf03b15410ff082e22d03b1e91062852076107a0ac4b80ec27e418a1501d846a87f9415c5401d84d682b8affdb1f9d0f428a5c2dfdb175d0fc253fb61346092d0a968597c3ade1eaf0bb6858944a223180b9f6c549473c1) (ReplayFast.packedGroup 6 0x52d90557533ce17e209630435831ac14d6166b04a98754c16a61f530be9857cc12161553040585f2c11e616b31fc4945cc80e60c8921b9874bca0e617a50b688b8042b294373bcb985654168a6963043285cc42eb2739137398333af2e70ce50aa29b9cc3ee216d10667545ce13ee0b770fbb9f9ce14865e738ee183472dce7080105f8901cc191217892839951cc2b2a15450fb8833c42e8216d1045787cbc3b020ce705109d084155d5473b4b1822bc19ce2841047582abc3ed633b12f61541ceb70617a50e97501cec9ba0a6f0637874bc14860d1d04ee8570c12de63b30aca9770c70120ae73126859bac76709050fb882bc41262380905739edd42cdd55b3840082fc43d5215a90ed482ea43a8e1f170f7b82c3c12020bed060e9304c2f126ab30512878942eee1d773cfe9134ad5677f93395952ace135a1612b959d2b4c3aee0aad38199bcccaa661da50bb2875942cee50b304b187eac2ca615d30679877842fb150b384d18784cfa6940b38643875ac2df60aecb799c2fc412ee547d326197d4c7f120c890b299a58c174a09330b15826ac114609050fb882cc481d216fd17a5554ce2dda09a32419823543a760b3b0b9d875ac2ed608eb05ed828ec17f60c870ec382d6c17f26c3304b18784c15c674530b299844c2eee0c993f7185964a1861d58b619c2fc410d6166b04a987d4c121616b3064482b0c87854833aa6982fc2e06717790fbc87c5412ee167705b387594142265d304b18784c81a60c01046a9c78c16761f3b047585dac15d61f6b0ecd8306c3e920b9106189ca0acba70bf10fd5821ac2cd6165304a987d4c1416090b0b5982c1419120cd10561993743e92177705cd82f94193208eb3f7152b4e17e21ff904b293d4c2ef21f7904bb859dc15d24c432a69c2f942eee44d384e18258c10d6166b04a987d4c121616b32f095034e17ca09c30bbb57d4ea8fa3f89352253d4e90a61e132ca99154c2ca61ec30ffb82fdc3d5a09a326a99d14c15c60c870eb585beccaa54d538ec385dac3df665538fd6823b28aa779c33261825dab2a709a3046a874ec16761d6b0bb5855ac14760c870ec382b8c135a74530b299240cc986177704bb8326418020ac30f6185b143fee08710aa0827a4988574538e95826ac11461f8304898584c3efa0882a429c258c3f5616530455826ac5a757f938b719e7f43aee09653f4987c543c2a15e306328228c2cee09ab0b299844c2eee0ae93ac982f9412ee56bd05b35d64e11aa1d3b059d85cec3ad6176b04758236c17f616db05ad9310ca9857e9385f885bb413466e13268985ddcc62667130b2987ccc7f120c893f898565411ca1ee5046a825dc3a760c990eb58236c13b60bfb064382b8c98860ae90af4823643f3a16030b3c5fc4e19160a8b04a98754c15e61dab3d8959c4e19e609ab3d89d0374114616770fc182ba414620844b189c268c3fb644250eb587f94dd394d13b0898594c19e609ab206e8228c2cee1f83057482ab4146247d4b089c2fc43e661e0b2f09d937419116e1384d185de43ef209770b3b82d9c14220ae926218305415c60c870eb58556c15b615390fdc8596298274b630bbc87de41a2a1f1504bb859dce1c660133cfe9a50c3aed60138b769778c2ca61fab24819e70c12c617770f0983264e3c608eb05ad87fecd28616590eac9fb8c3dd260c2aef1c282c15864ee30f098270c2eee0c9905f29c78c11d669433f715c78e1346173b0b4395c0c11a97ee38bed878ec17f208c4a771c2fc412c648230435859ac12a61f5334a18242c2d661d77058285b443ae20c8905a2823242eee0b89064c82f9419365d830eb5874ec11a970e38512878942eee1d773cfe9240c2ca60a0b05828270c12c648230435875c4d6c709533e2e52d8ef0c664633cb1822549cc609630b35828943c4a1f530bbb875dc2d666962bcb1d598c9cc60962b4b1c2fc42f4a490306448594c3a62093304d5934543ee14e6384e1828942eed566385f887eac10d6166b0b298254c3ea60a0b048585acc144a1e250bbb875dcc9ba0b050b6883222c8c779fd0f12875daf0c755c304bb9748c2b4616e33cfe875dcaf461e150af18228c1356165329be55e8e4ea208eb0fb582d6c2fb60c3b0ebd87dec3ff641a304d5856ac3b56165304a98754c3e660af305458fe2481ba15950b3b823943cca40c305b35068e11461f830f7191c8c2ca61f3305558fe24b1461e650b3b87f6415e6095306458565419ca17c30fa68293417ee16ed0456879342a9a17353ff65628e13460bf71fe8822b417120aed0b7d877ec3ad61eeb0643822ec15c60a15046a51c8e18020cf3206e859dc3cca0ae9042285964170a163113805748ea8fa64c31fc48594c3a5608ab04d58228c3f06712321618590ae2471da50f0a9e88c12c6086b04a9857cc55020b1105b38314467620bf6bd11c784c3ffa09c30f618220c2eee1ff70fbe9508c11aa17e505c48cbac17ed54238e9d822ec3ad61eeb064d877ecafa9482384b187eac10d6166b0b298254c3ea6093304d58242c2d6608a31fc496f0af78717d90b7e56f0e17e25ed9067883224c9ba7438b1e1c848419d943c3b26e98b0c2eed5dc385f897b6419e216c906445570e4ea208eb0fb59bb0af3870be5248185ddad3870ae324e1c32b415d971c39fe882e24102a39d1291e5fb0e847a0cecaf61d630c18016ec385fb8cec4115a0aed0b7d875ac19367efd05b35ab0e7f1217710f99913f4160962c3864c82312858779fd32619a9142ca616d1050582c12a9870cd93c615930e13e61fab243e5e30e8d0616ecac61c314414a21691313a5c30ed2220a82a861c2374c187083d0fce5030e180216ed046a910943a76173b0f9d875ac11d60aeb0ab58326c17f60b5b060d82e2418a20a5105488550417821dc114b882d64108a175d0fce5650e15320a78b4a1c5bb413461e6505749310c102a0c1505f282e241936169b04cd875ac11d61eeb0aad87f6c2fb61ffb04c38a5c42ff20ae30fce87d0c17094c438b7682354884a1d3b0b9d875ac11d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1601040487514138609452c1d8594c1266088b0fb885654be2215e3329e528ee10021d4504e182514b076165304998222c19e215950b308578c3b02559d04b1560ee3b961fab3725520ee100215a732f6874ac2e5616530ea98294c12e61d810b308d602cfb756db3a0d9966cd43673db0f12856bae7b77ddb1fc482f7487b709c338a55f76e10020bdd0ea28270c93b608b911648786491aa65050ba087dc293b7080135cd8210c18ba09631afa821ac12420953063985c62adb70c43052196d6c9e36575b326d82f74c5b572db84f29ed6c2b2962db84008347417960953063982c643e3209212e725936e1002089527ad82f741a3a0bcb0be58254c3aa60c73065987c6416023f88a7adc2004ceb60bf0abadd5face205675b8f288554416097b5b85d285bf2b6b715a70beb997b4144a1d2b0b9587cac2ede16530ea982d4c3e661d330b458fe24128a1d4534adc5654120a1f70b8adc200417e217790fbc823e42d2a0d150f8a9ac6ccf3615a70f8782d7c2fda0b4f050b828943c4a176f0ad782f0c3a8a09bf3f95833442da21ed12eae8248419e209330b2987cccb0560c88b02dc2004135617ab0b2987d4c10e617332f8d85c62cf37759b06218210ccb366b9b840082f743a8a0d1d0ee582f2c2ca609530499831cc9d35759bb94d9e66ccb370a250f12874baf337080104e18258c3f56086b0b298254c12660c7305ee875149d3717190490833c2ad37080105f8876043ac21f61067087e341919729bb14d9326c12c5629b843595fac12a60c7305ee82c62993709c32c4d9542c17ba0bcb2aae82c62b137080104d585eac2ca61f53043985ccc1a325f1b84908228419e14f1b85058582c2ca609530ee587eac2b5665eab58dc200417e21e5104a8855443ee21e250a998765c12a6160b05825546e10020bf1250d826042aa217d73d0d9a86c144a179704e195fac47815e1b8b39855cc2ca60b530ee587eac175665eabd0dde7f4d4355a1bb8fe9a86e3c4a1d96a50dc200417e256eb0b408569c2c02080939f59506ce8371e250f635506eafd67103062187e94114609ab0ad58594c12a61dcb06198582c3d96096b06429eeacbce557eb8fd5831ac2ca61d5304d585f2cfce608a2b9f5c28942b8d53eb8bf98202c181616530ea982d4c13560c6b0fe5997aeaa160962a2f5c33b4f3d72061064d567aea1960800b4f5c228cfdd6096328f5c244c2d86344504415fbae3dc608432a9e8220a9dd70c6f061287cbaadd71f99051287894b25651ab3475874bc3e5e15f90bf98202c181616530ea982d4c13560c6b0fe58228c3b8609c337255a3ae17e25dab1fc492dac180a08050bd28228c191209ab0bd58594c3ea617f30b99877e43a621f70a5b5d55ac13860c6f0efc85fcc1816165305a9826ac3f96550aaab5d85ac3bf217f304058594c3aa609ab06358816c1145616b840082fc4e75616530ee587eac12c60c430451856ac3b560bab0bd58254c3aa60b530fa9830cc2c161ecb04b582a2c13a60a4b0b99832142da21ed1064482b943a62398106788770c8f560ad50b6a822043ac20af50f8198c428f570d1d3dd5c23f4c6215bab84d18321c2f0e5c82b9d5c24cc135608a30b02879143ee15dab8f99832cc2d6616530ea987d4c1356080b0b358228c3bf20c433881546ae2cfa1e7d0f8782d7c2ede15af39559eaac2d2a3f8932ce8220af5570bc3052287914c55609beb955c7c54180a380ab155c2fc4fe560cd10b6885814114609ab0ed58594c3aa61f330545832242b2a08c90fbc82d3cd0560a16bf95c7dc43a661d530545856542ef21f79051782d3c142e7d2b2d418306cea560aeb05568d6c2fa5776dd063696262da572841165996a0aea570c1b1c2882bac195a35b0bc95c75ac6e45592bb64585de43ef21695068a87c54f7960a1d04f68768c2ede15af05a78285c17e20ac305e1826fc905616530505822ac2e0a0b05066885b4474ee582b0644886841166173135b1560ae1192682b9a2582cfa90570a530f059844c168a16d1049882c142c1609530a9982bc470127b750fef5ef2e10027d8b2725874bc16ee08af0f9782e3c199e0ce70ee199b2c114609ab0bd58594c3ea60a530ee582aac92064a5d0b998347477be08fd3b948760411821ec1057859b2ee29672cb3d65c594cb5971dcb24818210c1a3972cb840082fc412661eb33fa583474179617cb2e2e8254c3aa6090b06359937412c60c8904f19432e15a2164905a082bc2fe97080105f88210c12c6086b06358254c3aa6090b0b558554cc9ba0b4506448ef7c3b020ad1057882d042c920b2d142082bb411d615fb0fb582bac18365a82b8a5c32cc2d661d530fa985f2c2cd66e4b9478834729c97080105f89e7f412c61fab0435831ac2cd6165304a98754c3ea60933050582ecc121615530be585acc2e0a0b05052185b443da25173064482324c9ba0a6f063782b3c2f1e0ae7068e876042b86153104b7833c42c4215c90ed69db7419da5f1d2d415f62e10020bf104e1831bc3a5e0d130b619aa2caa161dcb05e585f2c1056165304a98754c3ea60933050582ecc19661753058285b443da25d0b06445aa2e135615ab0b298254c3b96160b068e8290c2e096c8ba5059902c13860c6f0e979e42c2ca60a530f99876cc3b963f892a85876ac2f561d530fa982a2c2e66080105f882c4c1a2616c30aca834742f4a0a4306449c7f43da25d0b8ec0854c419e216210ae45542e11460a430b6183472f21709330445826ac11460a43056187b0c162616c304b7834742f96082b0ea987d4c196617531fc498ecc2b294a0bb2f685dbc2b5e1d2b05958594c12a661130b0585e942da20b04b205df7cc2ca60a530ee587eac12c679fd0e9787cbcc2260a652f398200417e20843047e8228cee525ba50ad58312412a6491104c58e02411820c34bef9c24cc1416088b0e95826ac11461f830561933cc108679fd0af199c0c3dc61d2f0f978d33411060d1d05e585f2c12a61d530a95832cc7f12159506728551418061f710fc683344195e) (ReplayFast.packedGroup 6 0x160b054597c5ae32f080105f89279c2ec21f61047082d1c912e64970b29833cc2c561d2b04d58228c148674c738539d44458022e21044185c9cad6a46c70f0a9ef0ac92f09f30fd58258c3ffa09e505dc5225e134616e30e939d31ce14e2c0120de57c5e17e23f890aca833943dca1df9064485b443e095b178f7487e72d62f69ed370b87bb414867e6714b48228c10063f8904d5876ac2ca61d530fd582a2c2e560963044182794ae1215951f2285e943e224570b70bc7ffcea2253e739738594c3da61eb3044582d2c2d96162b0e9582a0c1106084d040087ffc2dfa172d05d296f9c12c6086b0635859ac12a61d530fa98552c2f9616b3068e8fe243bba5c452cf595a6c2da27be78f1087dc2b7cf09e50b618565452d23f88a9f3c26ac2b561dab0b298254c3aa61f330fd5878ac1516172b1fc48258ce5b60882a4f3c7ffc3e1a50e70bba9f39cfcce7511317396c9ce5cd76e784d185cdce98e70a73d73cb004b5cf0aed067692b9e195a3f50b973c772c3f5665eab173c7ffcf7ea1daabe73c7ffc2b460c430451826ac3b5616530ea98772c3f56174b0b9582134694150e7840082fc49ace1e5104a885544112e0b17217287dc4e98e70a7044a8b00486ce0c430451987f43e094367a78d9b2ec8d8e2e21066b5359ecace17373e13877dacacf74c716009cc9ce14e4ea729d39c99cfcce2e212fe38577afccf1fff05218228c13561dab0b298754c3f56174b0b958258c109a39c0b933c268cf84e7ba70f768290c114609ab0ed58594c3aa6087304f987eac2e5609630f0987ff413ca0ae3044187adc2d5a57090476926f4ebda1fad1bd887c62f74f2e212fe3826dad74f1dcb0fd589d341a3953a784d18568c2dc61fa506219e7f415c608a30536826ac2b5608ed0b298254c165a17f304b582f8c3bf208fd21ca833945b4d4ea78400831a42cb20b5914b885fa4fb8e085d2c538310cba4e08a30500855a41356165305e982dcc13e61dcb0bac8dc8455b958a7ba8897c9c5c427e26b853c57ecf44e0aeb0f489fc9e18360c50af93c20043ffe16b734f687d043b021621234e96c9e2ca60b4b0e9592fd2e64f0b5b2ce3823ac2b22081b06285749e134616e30fd28310c15c608a30536856ac11da0953059687ecc12d60be3057e87da2fc4f7c2704db91b1c188608a304d58594c8c4f1dcb18385e89e2df615fb0eb582bac18360c51052885644a8397c279c049a7b2b84f15493613d3af414a14c2785e882e2419361d6b3c4e9e09e2df649c2ac13c2004135215a90ed482ea43a8e1f1725818263abf8f15c30f61994f29f8f0c0105ac8756417823b00a3e3c5bb42cb21d59046e9f71c3c4628313f71823ac3f0d7dc78b768340c3f3a0c7d05fd875ac180d65c78600830442c22741cace3c556c16b61d6b0475855ac1936081b26635fb1e3f560c6b0b298754c3a5617cb3bce8220a8d8f15c30f618258c3f560c6b0b298754c135617cb068e822f412ba08a2a663d42f4171174c7864385a1c130e1d6b047587bac2fd61f6b04cd9431e18a250bd1e805031e3b225b47062887eb42fd60c1b0eb582bac190e15fb1fe056d1e13461d91062885fac3ad60907064385e1c3a462c0105718305493f9554785f8832943bf145478aee88922f28f1e6505749310ad28f4c1504415251e12661d330b298754c3b96172b28f55791e10020c552a8d85fa4ee0e0c270f2b8557c11021ded040e99e1c112a16951fc487ccc11660cb30b598594c12a61d530fa9826ac18e6080b0b358228cdf0e09c304b18310c3c4a1f2eb7c3d3bac11321df935619c4d2cf0f5b870512831baf70f15fb067656e1eb10e6e870451826ac2b561dab0b298254c3aa608730fd5878ac1516172b0fcc85c643c4a0ce50f978565473020ba504b187ff42dfa0882b743c7e64b50d4e87af6187fac6762176b0f5685844d2055a878f1287cbc1886548706728270c3a8a09630fd58594c1266088b34ad5521e2e320c7304a98270c75d158878bbc823e42e32605b063987894114609530f978270c10d6205abb83dbbec114609ab0ad5876ac2f56165304a98754c3ea60a530f99821cc2fe61fab0b0582a2c2e56173320838569c2fae17ed32f68fe242ef208f9302d5041ea00e54072e03877e4ac0e73eb23035581e2ef208f92c4d5181e10027c0732cd9626ce3fa08b90f689515412421d80be03c2f74ff755c07840082fc43ca209510fb85501e112a680727ad85e5c184a1d96b403c77e47f1217052add5401ec3f60bdd27fd85de411f21695302d53fee10021f9931fd8fe24c0b608b90f0c99414a8aa17410ea287dc2c7f7080105f887d8411c20b013a0d85c6411722915067290ed412c639810fd285dc4190951fb867e820e2c3f7080105f8879442aa25a1ab77dc200417e21f8338ad99f6cc4f61e5104a8855441a12089704ab85f5cdcf61d97061285e5c3fd2161904cb979ec11e21f710ab08225416ae09672d658594c19e61d2b05e18270c19ae28410475877ac92f609630f719fbac2f961d530fb987d643fb21f570b4b9adb43c2274210b1a87bf47ed616910bd8829d43f41497b86358754c2f960d1d042e9adb43ead5e7bbd65824cadcf70c43278d82c14112a1f71049985ccc2ca61f530ee587eac2f5665eab13dc2004e976547b32f6920ec2e5609213cf6551ee100245bb2add82f74ff763f8906599e3743aa609210b3099a72ff7708012bdd824841142739d062c55eee100263bb0b29859cc6b021661296e87604eaba0898b1ddc200414a608730ec0822642cc208b9246a556ee2b8e0c250f63516ee10020c4305219786c6b0209210b3082f7410020bf1068e82f2c2f96082b04a98754c3ea60c73063585d4c113209630ec09d44413ca1f6104708f912d97708950bb882c12e9770a190ff4858649076080105f8924ec112a09290f1496b2c2ca616731ac08598443421761047082d1c144e0ac706238268c19e617d905e18231c2e4e6d2b0bf58306c3ad60aeb064d8321c2bf60ced0576831b4c4b9493b840082fc49476))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46afa99e8774417115aafa7978f102d55f0ae90f3282e12e55f1e11325782942c55f0ae33cdb8321af95f1e65057487612d95f1de90aa0532be11d61f6b3e7e552be6f821d58b257c5fac82ee1d6b05fd8df02d15f1df13b97857c2e15f0c0105c4879c42ba21e1b2fdb85502de5f0bd105c453cbe2d62412ebb97c30042b62512eb397c5bb42ad616eb0eb587bac1a0e0807302e85a8ac65f17072017826f42d455d2f86008321c2d0e09870eb5823ac3dd60d1b0fb58266c3be215f12897c55043d62412f8ae882e22fc5f0c01068387c1c110e1d6b057587bac2ad60bfb0bad8226c2a827b0f2917c7f043be1622f8ab587dac3ad608eb068d85a6ce85f1df10af882f443d620b88bc17c770c2d8608a30ab78816c3a5d502fba638259ac05f08eb1420500be2dda1ffb0b8387e742d46175d055155f3e3ad60bfab3e7c31d42a8147cf8fd69173af79f0c010b1a87f4417ea0ba10aa054f3e2dda0b5b0ffd85c1ca39e37c10fce8588c2d4555cf847d9973e3ad60d1aa2e7d17ac3f5a4ded0ad887ac4d8060b88a8e7c5bb4f61e37c10b6e87a8abd9f15c505a25bb3edf6e70a73c415db3ee14e0aecab67c5d9c122e161706738239cd2861f66a567dc29c19d972cfb8538b882a59f1593386787bb42bba0801054182cac2e5609530ea98262c18961ddd057a82304146970cfa1c791e3c2b460b133ba783474af2e70c30ee55dd3ea422734f062e8228c3b561d530b958244c1505734f840085a0c7fea1d2b059585cac3e5662dd0b298254c3aa60b5305e9821cc16e609f30ec58792c12961dcb057985c2c18961dab0b459cedc15ea08a306908244c1a261ec304e1825743b0217b50f8c82d04809e080d05469a13cc986452922b8821942eb1684f85f887d64112251fb0bf885992809f15953e4a85d6472c2578f040682a32af1f0bf10664822428f1f096333818594c3b96583b068e8228c50e235c0a1c7c7eac18d616530ea9874ac135617cb162285a0a8b1f28411c18857c2b31f5f1d06285a63e17ca7946a4c7c5bb413461d7d0bbe879e2831f16ed04d18560c1706154ca747d223c17120c9b04cd875ac3dd616fb04c382bb419da7bf704d158a3e11d60b5b3ece5f23e2dda608f04d15b23e1a0e7f0f11685d23e2dda09a30f5182a8c107a1d83044982c8a911f0c010fb585c6cd679608f8ac18760c15457f0f8b838221c11d61eeb04fd8226c19da17c90af85ec3e6f820b58ad87cbd043be16b0f930d8dc8a961f17eb060d875ac15d60c9b0afd98f0aba1f16ed04d19c43cb81e15830ec185ffc10a628413487c2a8c11d61706b887c5bb4133a159d0eff87edc10a62841047587dac2e3615f10ef89f3f4eeee17eb060d875ac15d60c9b0afd910f417115c0f84d19fddce7ee0ab70f6f8214c64826fb72e0e823ac17a2171b0b839d4ac2be20c510ee482e2419361d6b0b7d82bb419da7bf786568593415c6089305515cfdeb3ee08531600829dc190e16870eb5823acb83a17eb068d87dacf3ef7cfd0af8567de648208eb0fb585c6c16b676f70f9b970742be20bd13a959f3f2edef0c01317b87594aaee0c51052895f741272154104d085962c5ef54f705089dddc14a21feb0bb582ab4d20554f7ba959f474da560c51046a87f2417120c9b31ee875acf04e76d4bfbbc30042dda1fa91cf053dde3b920b88bbbbc7924b84d577784d190edc4b225876bdbbc300418a257dd12ff52dde18021d3d05ac905dc3ab216e90628826842a814d778eb585facf9f9557784d18306c70a20aeb05098d6c2d2ef08eb0ffd8df02e2ef1efd0fce545de2ad60c9b1680505de180216ed0bf58206c3ad608eb0ab582fec16b61d5905ac87ba42dd21f9d0acc85502c4ef1f6b05ad87564b8ef0b59054c9b40a98ef0b59155b82942a8ef0c2d0be6826da88ef1e4f0f3282abab0ef5283046a95e743e76169105759fc9a80ef16fb11c09d4dabf6f176b05b55bede190e09870eb587bac2fd616fb04cd8fe02b76f53b704518290c60e173b7aa8594ede117a0b3d068e50ede190e168704c3875ac11d61eeb0bf587dac13367efcbcdbc75ac2ab67d9cb4dbdae5ca26e16e33b5b8573c2aee0bcf2f5bdc29ce98e4eb796009e20aed6f0c010b768268c3b220c510bf58306c3ad60aeb04ed82eec2cf60c870bc387cec2bf62c013deb552de2aee53970be7512de180216ed0aea87754fe3948b78f08858443ec950b785f887ffc174a15950b72857943bf20c890b9685b442c920bd9058256cdeaa160b130be5856543aa60cb31fc450cde1002491106789de0c3da2449cba9bc5bec2bf61d6b05758326c18367efcb49bc58d4115a090cb89bcf3e43b1d513784d19b0dc2b9e15773a639c29c5802463704b18784cd38546378fd5831ac2ca61d5304d585f2c11460a43068e8b8842b8617ceb61bc30042dda09a30ec8831442fd61feb060d875ac2ed60aeb064d8276c1776167b064385e1c3b0e1f3b0afd8b00493ae7bd7857192f5c17aa58d6a5ebc268c15c60a6d060a8240cb1ae08ed2dd5823542af230f130ab9031c181a17450ba48a6ca93af54d70476859b43f5a0b890bb28235417ca72d705218228c135616530fd58258c3d8609c304b75cb5eaf2e6ba70b29874ac13560883045187df43f0648d6aa6bc268c135a0a13294182e22b1af0a6d048182e3291af176525595c35e18020bf10b76877f4af2e0a430451826ac3b5616530ea987ccc3f560a8b0ba585cac7f1209630f0985ff42e2615950ed282e942f4a0c8904649c55c3baa0bd50ae787644b71171578fff82134ccad6157860085bb43f5208690abb8764418a27e3d0f3c5995e180216ed0b4187df498ae17a90434855dc3cee1d390ec885b6cec7a0c50a62bc268ce98e70a7160082b8cc0ae0c510528876443d2265c705e75815e2fd61d6b064d9227417116f97840d97ff4ef2f1611052855e5e1226096306358754c2f96553cb5cbc22e44592483d3ecb54e5ee98e70a716008b882fb2f0c010b7687e64e32e15d50eea8289c12ae409d055b5665e2fe6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92523cf56ffe2dda08ad0b1a82fd4f07a1fb50fce829342eba1e4cb6ffc5bb4b35e75ff860085bb43fea17f50f1a824d4d3ff571f0fce527fe2c467f9cb8ffc5a6c13f616873b6f89042fdff08eb2f7fc26ec93bd6eff84759a37a9dff0ae90f329f3faadff4e9d04d159bfe11d609fb276a96bfec4be2750b57fc5becb4fe09fab97fc5a6ca57d52ff8400826a4ab66098ebe7fc326417ca08d50e9d85cec3ad608eb05fd82d6c7c4158ff8b7682ba452e20b590b2c87e741932175d27cf57dfe2dda0ae914b8859643f3a0c99066193e7af6ff58832ad982cdad6ff0c010b769aefcff7e1540b1bfc55ac3ed61d6b047585bec2d367adebabfcc884aaff0c9b0b4d8266c3ad608eb0f758341c3ff609873f6f585fe3a4a735ea0bfd277410757e7fb85382bb4da560aad3a955d9fee98e567fb8539e6bc959d467f8bf58206cb4ff1d6b04758326ce4ff171b2ecf549fed8fe1f9d0b4c879e4b8ff1fdd0eac5b1fe3dd259ef059c5d1fe957e09a2aa3fc5db42df609fb0afd961fe3ad608eb0575855ac2e360c1b3cfb877c2ff7f0a990b489017c3ab21fdd0abc55efeb83a77773a95831442b224c26b5dfc5ba410221f38b9dfdcb3c3b7d53bf86009c97c2dd943bf841e82312fb7f0c010ec8831442fd61feb0eb585dac2ad609db0b6d829e4a37e0a990aa0546fe2dd208110a9c506fe3ad608eb0ab593afadd7f4ad50bf553afe2e366beebb5fc330c3f3956bf84d1824b42a5a082f0fb687644b31d4abfac6b9a70ae57f602f0b8354afe13f67adeb15fc268c2d4a1ea5046a572fe1346092d0a968783c2cbe167f0ebf87db413f668bf84759e5ba917f728305c85c2fe3db66c5f0eb2828442e717f3f86789acfc15e16f3f85c893cfe6b22796ebb9fc33c415e20cd1319f9acfcd28617aeb59fc200417e216d10f688f332c67f0bf10bc487594155a0a11064487d243a621d9b067785dac17ca0b3b046a524fe3ff637c1346f544feb4de09f0b09fc208c10da1eccbf1fc200417e21f311686538fe2dda09a30ec182e0c3b7e1fad10b08b882d47f09a30b5287a94103e08d50fd69fb0af87f17e73d8f9a5dcfebd4c3f860085d4411a21567056b874dc2d521fad04298b8847cc209ccb01fc341c100e4bdebfefc5bb41936169b0eb5823ac2ab61ffb1be09ec3c3ab21ee93c9e52f7e6f8272deb9efc7844bdbd53df84d182b8ce3c60b65040a9197c17114ddf8eaa9d77e2eaa2c01064385a1cf3bf1d6b047585aec93bf768338efc5bb4e93e1fbd0f6e87fd2fdbf37c1316f57b7e3b220850b76fdd31c58014edf85769db7ede3e0cecab6fc764414f166df845687eb416d97adf8676829b42cda625f05c45cb7e2d467cdf0f5158b7e2d4674df0f515f37e2dda09a304118288cd43d74df8b768268c3a8609430fce87f0c15c568df8b7687fec2e0e16a30f518288c5f817f5f84d19ec7c5c4208eb0b7d85c1c3ad616a30f518321c1046094305715cd7e5482796ea9afd80bcf2dd635f85f88772c2f9616530ea98222c19663f893c7c5957e92be08d504d185d942e927d34a4afc268c3a7608bb0eb587bac190e1dfb344e5b97e2c460ac4a72fc7f042a81765fb90f87562acbf1f530ba98e0228cbf0c0105089eebc172216e939415c97e153216993e0f5897efa0609a2a12fc340c16b60a07304e5b17e2d361ddb05c48205413220978a22fc341c110e1d6b0f75855ac1936089b34575817eb9de2c00a02fc5bb416b61ffb2d8b859629f3f17db061d85fe41709679fb25782e428f3f46af0ef85ee7e58020c870b438261c3ad608eb0f758346c13365d9fa34f877c2db3f16f90fb35367e2cda159126f68d08415621df10600833b4b13215fb0aa082bac3b820c1b0bc857a7e1936169b0eb5823ac2ab60d073d4f51a7e911e6f2ebd4fc7fecd8dd5a9f867c827e411cd4a9fbd8f823ac2e361707338f50a7eb4de15f10b588c2c4a79d4c9fb8f79507ae93f0c010b7687dac16b609bb0ffd87e74f07a1dbd0bfa859d42a7a1541041085562de3f711f04d153c7e13f271ef3ef755c7e2cea1540b38fc77c417a24e8ebd8fc268c2d3609fb0b438904419da0cad05569847afa3f1ffb0b839787ada3f09a305fd87fec3ad608eb0b7d85a6c2d0e241106769c47e3d5a16ad308fce4441711411f8fce82cd4cf9d5e1f8b769687cc65e1ea30bfa87fd43c7a0add0fce5687ec0ba16ecb50fc7e743c860ae2b90fc30042dda09990f4c9f07ed95e1f9cae0fc5bb413d215e926b787e72a83f2751047587dac2e361df10af89bfbc911e0b89064d875ac3a7663af046a5bfbe3b2a0bc905c48326c7fa21d6b0bf59f3f417cd6bef90e08300297df17410ec05cfbe11465bb7062187b0cca217def93a89163cb83a33b126575d7be2dda0b5b0ffd9da0c89de5b16acf7c5bb416ba0cdd05ac5c7be1346786f04a485d242eca1d490ef88346c2e361d6b04758321c103609fb057190bbc3ffe0a51060b58bbe3eba1ea2a177c29b43ed97cef8fda87b32b9df0c872e97875ac2b620d1b0af8593be3ffe1d3ea277c5a64628178ef8600874ec4282173aa477c2fec3ff608070eb5823ac3dd60d1b0b4d85bacd15d776f860085504fc5e7e6ea3b7c5bb42c4616a3051e82b1296df156b0b75875ac3dd6155b0683959babadf0ae30aa185e129adf0c01067585d6c2a8215990eac5e5be16b61ffb23375a5be11aa1d3b0b9d875ac11d60bfb33375f9be2ad616eb0eb587bac2ab6566f84039b1baccdf0b5b2337c5c1cd8dd7a6f8f5082e42b4df0d1b0f8d8226c3ad60aeb0f7582fec2eb608873637c5bb46f8251cf0b5187564127a1f9cbc37c2f443be2171b04758206c2e7608d534d795ebaff5f09350aa057ebe3ffe177906179fbf4182d57af8fff874fcef2e0c16bdd7c206c3db6173b05c8854e410f208d4b1d7c268c1936099b0eb587bac2df60987067682bb414da3150bcd7d2b9c15d959af8fde934d2d35f09a3068d85c6c68421d6b04758324c190e5d02b757c313419994eaf8ef896abc2be156af8af89573c2b99) (ReplayFast.packedGroup 6 0x1d6b0b368326d1841e3a18bffb9704e77dc3a18b76ab685bb420b9d41107768704421d2531479c7fb5b431d252e5f736862fde08d70bfb822fc173e153f55a0796861802fca10f208250416a21751046885a243d120937046bb1a842dda09a3045689b04482216fb0475875ac3ef61ffb0b838321c2a9a74df0ea18250c3f3a0ae305368280cb7560b95740071a862dda1d3774e0b2884172e0ad7045687eb45c4216fb0f7d875ac2ed608fb05fd85dec7ce276bf0aa67f286180209a37a50824b42a5a1e0f0b2fb628411d9f4a18600a82842dee09ef0bf7bc2843d3eca21040f8b885b14316fb0afd875ac15d6156b060d8d7fbe14326c10efd87bac11761d25315f682877e4217f7045f82e7d5681bf21860085bb5724215d50eea82f542faa0adf0420822750e42e7218f6f964758e431d915a9061c861a0608ad1360b1c043df608eb0bb587dec10f61e070f2683434121a09435190c78442bf9c321842885fac3fd61d6b0bb58326c2cf60c87043d85634de3e0d0cda90f04858e0281017310823ac2b1a091b0b369d673724382210f47822b415da6c836490c57ec15d60c1b25a06c4863b220a790428876542c2271c2e090c2bb4d906c100ff10c2bb4d04216fb0afd875ac15d60c9b060dbd88618a20a5105488c5e32c431d255410798862df615fb0eb582bac19360c1b042885844171208151b9172887cb8209ab0bd5924442ca61f53052987ccc2e66bdc0c110dc29df78217eb0eb58326c115a08ed0b36a30861712161136136d0861346085305c987e4c2b1e17ff4210dd31c15c5f8218f08b2f0459820850cc10c5504470217ead410dcabc3b1e6f970475ac0863ed60b5b0ffd9ec3c6f8253bf0eac600862dda09a30ac185e0c2ffe092f0fa7ba704df2e0baf04758789418766aaef3e0c321c876e1d6b389b61f063a4a72aefde0c294418a21e9132e366f0611d60b5b55e0c7fecb1fdcbc1b9ef85fac3fd61d6b0bb58276c2db615390eca875949ffa0a78dee0df8fc19e1ddc1f2e0826ac2f5649110b2987d4c14a61f330b999f8fc6cd9e5c1845187b0c2b86714b169a8fe24521a08b92a2a7a707b582f20104519542c188609633973831ac2cd616530ea987d4c126615530b599fcfb3d830b47044b827dc2e6edac104518310c14865797169a887b4d4222d6d13c49acfb758309f9696076b06135617ab3bc18594c3ea61e29052985ccc866dd2c18fffb0b042d521d3ed160c236414f1c2c18ecf82e7c3ffe9cc10e9f773061a361df0ce60c5cfd9981ecc18bf5ab3066982a540e660e35056682e4c10bf7b6303a9831dbb0f7587d6bc98309a30496854b42bae1e0f5c60c5494a8fdd8c18600a030416a21751049bba2042a4a171b1a1099f7411d61d6d065695bfb018316ed43a082e742a4a467f0528831442b221e912a0e875ac1a36e8810ef89f3f43c9253ecc3a0cc90411d61f6b0b8db2d055302ab41b7dbbcd0396830c0152c085bb3e683567f04d16cd06180209a3057085b8413121589053385e442fd60c1b0eb582bac190e15fb3d7363506164e08d70e9385fbc2a7e08bf7ca069506ed9e4acf42a0c2ab44241f941b4db875551c821f5744a085add4c825e46c4a0c5fdc3d6e72cf0512878fc3cde08b139f7826ac2f5616530fa98294c3e6617331c048d9b31c8309a30bba9db9cbc8ea641044b9d9fb4c83080155c0a8104a7d64f1b386bbb104114672e70682878142ca61ed304998222cb66e09633f639a8444f121f410eb08fe24f7cdec418400826ac2b561dab0bd58594c12a61d530fa98294c3e661fab04d987ecc3d960a8b0b9585ccc7f120963044190cdc2cba1f41285b87da34083080106218228c13560bab0bd58594c16a61f53052987ccc13a617331fc490cdc3e821d610f10824843ee216d105029844c144a1e6ed5c0c22e4907a22c9358b8310c3f4a08a304d5856ac3b56165304a98754c3e665996cec0c5d642dfa64c33af687bb44f49f5818b5287a942b4a1ecf3edf8213b4b031fa939f6716062fce09f92f5b878fb7303099b364187bac130e2c00d4c0c755458025c1d0af8935dc190dd18184d185a6c13f632210496854b416d9fe818ec8984f37d03f6813a9b97b0d81025576d740c26341a2217c105fa7da06bd864e873bbb8cec32d0332215e408326b4d03467f3e7e71a0618020d1b0b8d875ac11d60c9b040daaa0614a20c510b08830445a01b281860087dac16b609bb0eac85fd43fea17a13fd76f2063ad61fbb349b6720618025e3d5640c3145990315a10aa0632061346d8810496854b5090285010bb6875556e0184818faa855556e020b6cec40f5c042aaa8300f440c2aa42a4a15f0e440f20056102d0810af86c2074102d081858d85dac2ef6b000d040e02043be1c0818f5682bb301037bcf5800afc065f421ebaef80c33b42f92703cf780c7eb4f9ddaf0184fd85a1c9d6d8f01f98082e7bee0316350ffa6dc06fdfe09faeb80d7ffd8e0208eb5380c26ed8c01c7018b43b0c030e0394012fff8b004190e16870eb5823ac2d761ffb3aff7cc0617ea16bb04dd875ac11d60c876180cb004e3fd830199108326cf3be169aee80c5c5d3a031ef10a9285c6c684267dd047585ab43ada56feca80c268c2dee1e0f0f4798abb0a0309a30496854b43c1e167f0ebf854fc3eda16fb04fd875ac11d6156b05fd826ecdbfdc1019d10833b30203167b0f3d875ac2ed616fb05439e20b5c03f6011910738063cf217950ebc7d8061936169b0eb5823ac2d761f6b6300c7fecdbfd860184ddbe80610fa1df4dd00c276c2bb61d6b0bb585bec15360a87276f7c8063b9617cb04158594c3aa61f530499832cc2ea67f3ede00c5bb413461d4304a192673580309bb3e8f73006115a1635057687fd4ae3a09faca00db47ce3fe5fff0475826ecebfdf80184d187a8c2d460943310e7a006115a40b33f6f720062ad61d6b05bdac006115a16350f2664006134617930ec982b8b800308eb0b438b004f63d5fff8fb59626411d6169b0b439bc7c482147ffadff9d7faf7ff))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb890ac885633a0630d030686a8c841219a03184d1a8b442b4a16f704f785c7c153e1e9f7de8822dd9dc2ddc10ec88207c18a21fad04568306ca69a176cfde8e7b443d9ea9d10ab5875ac2fd60d1b0528857843c22084f0ef8822b41062547f0b9787eb4103e73ef04d5856ac3b56165304a98754c10e60b7304f987eac8c4e0af30f1585cade9221d691780667462bd24f8305ac6a74713a2c9d1f6488300313a30c01040d823ac2e3615f10ef887f442a823c410ad8821bc1786081ecf68c30042dda1d917f40831443c0617eb0ff58206c3ad6176b0475855ac13b60bfb04f582d6c14f21f9d29df82a6416b215410fae830443fa20c20d168c268de9a2175f056f82b8db9a30c8704c3875ac3dd617eb04cd92d03e9a3d4d15a68c223d2a01d4d18b768268dfea21d7d0bbe85c74153a1dff5068a6347f782fe810bf58206c3ad608eb064d8796c2e369751212f683463f6ebb117f40858bbfea374c71600bef042fd6081b0eb5823ac1936171b2ecfaed8418ed97518600857c49d5ec7518ed085e630ea3160f050f8297ce98e2a00cda8e2d442c1e0a1f052fbe64316a309a340a8ad5442d4a1ea5062b85bdc13de171f054f827e58ca21e9f0ac9a2a44701208b70a92ab6436aa30c010b76bc9442dda8591060085bb5f32217a90fd487a3c193a1e9d6380a254611d60b5b05038340c13f27d9d04ac8749418f98151ee28ab943fca37c8f0bff6f947730225b10b089367c1711ae5184d1a19442d4a1ea50b7b827bc2e3e0a9f0f4fb194613f2c510c328f294413f216ed5c90856751321ea5185289ba35fc41ca51860085bb5e4a31dd505ea85d7c15bee251e088ae60502020b890ac8859b42b19dc51860085bb42e4615934548b76454f2298510eea82f5412ae175f056f82104156e591d057cb1c8330a30c010b76be6443f520869044b8223c3d1e17375e08ae805bb820af904078b8843b2215fb053c82bac172a0c1b58907de462df615fb0eb582bac1836d090d3c8c200418020c570b7b827bc116eddc17f88b3b84103e1d81057c876445c420a210b7d857ec3ad60aeb0ab58306db521dd91f2c885bdc13deb590d6c8d8afc3a76173b2c3f87ceb6b230c0104fc85495d521e5918b76ae644133a85918acebe64613f28990dcc8c27e543220adf60888cec4d9062300c4c8ddb3df7824acf0f5685fac2cda22d0d0c8eea44180216ed06818a10411d61f6b0b8d82d6c140e6ecf0f8e85a7418fa152574408756416b21df17d48c76849cbdba918f47b2d03b5231541060882143d52362bf0e9dbf2443e758a91d248b3243e5230c0104d1824b42a5a08ed04fc85bec2bf6fc918eb582bac2ad60c1b7648c3144f5060a50e648c5d4c43da6f9cfa48c258c13ca1ffd0441833f53b01a491852985d4c2ca61f530e95826ac105608a33f75831747fe988918b0882594146228dae848c314414a20c110b08b0246a2ee0c00c048c22b53e21ff118400828043a82ac10cf88c27e50e21ef118b76bef04df2e17eb0475875ac3ff609db0fce82e643c061578c388dc29d1742fbc0dd88c22e48769db118f768a43336230c5d04417ac4619320be5046272c4611b609db51607cc463f3a0999372f74c462bd20b430fc278c462ed60b06d188c27e4c2fdc3118baa8b004dd7e0850de88c5e842fe9dd118ec8831442fd60c1b0eb582bac1776167b0643857ec181a747ed288ea844d26dc5118e929a5bb0a2308ad057685bec3df609fb0eb585dac11d6156b0abd82fec2ef609bb23ff7844617920b88d088c7494feb9c1118b088e643022316ed04d1856742afa0b7d061b820fcd26e1635045687eec10f61d6b0bb5855ac3fd61ebb4e4082fd374230c0105a882344126e8a10d508c21ec59420aecc508c22b42c6a094d37208904324231dcb0be58594c3aa6093306599c8437823158f0abb8564c8769ec118fda8203b5823080105f885dd55dc216930ac985c54192a0995254e87eac10d60c6b0535859ac2ca609530ea982d4c3ea60933067987e2c2be60b8b0aa985f2c11e616b30578833c43da216c10568833043d827e3f0644827d42dea08c90564874c43f1a1703065a85ed4cb360a39261f85f7413f22501351fa07855bc21e670eff87b7c2efe158f0bff8233cee7e152ed6f0c30042dda4e3f56d0a178417aa1e270baf821058e4215cec2f0c300513c20a410bd38331c2d8e09c7277f8771b13c308ad057685bec2bf61d6b05758326c18362978c0f0c5fdc117e0b9f0a9f82c9c2e7eab40d770c27e5edc1cee18f4f90ed43d9df6e18600b558410a60b930fc9b758565c208270b2b85bdc13de1e9f6ee08207c115a1fad6c5085db365c30c0104d1bb385a9c20ae10b70856242f4e0a6704289bafc15c5ece18b2f85d7c15be1edf6ee08d9843f3dd4e186008268d81c2bb610496854b43a5a15d70f0785dfdbb8216bf0bb685bec3ad6156b0b3d855043d2209750ac670386180216ed04d1856743afa0b7d061b877fdbb8215bf045687eb42eda16fb0eb5855ac2cf615410f4882e3376c3cb61049b874ddbb823661056b72d87684208ad6ee0a8d843d1e080f71b0c7eb448c1a361deb0876fc3f5a70a70bb66f587084209a2eeb0c5fbc11ae17f7045f82e7c2a7e0b270b9f9bb7baac316ed04d1ba584133a159d04718338c2f4e0c37411085cfbd2c30c0150b082b842dc20851060d82bac2bf626c1059368587cb423f890f99832cc2d6616530ea987d4c3a5609ab0be5859ad9b4292617930bc2841802bc610f20825043d1209374d30c74955e0208eb0ffda29862e0ee800f930c7a7c3dbe1d37703064986114671353f758258c2d86290d068e6f186180216ed7030857543baa0bd50bea85e742cbe0adf042082274115ae7210e928ff84e3fec1210ba1823ac3df60a1b0fbd85dac129a087b378e878c3c0c30c010b76b0e858f421fa90f0787a3c193a1e9d0ac7a7b05cb82713505bb952dc3c4a6f9704759097b8f43bba10bbf9c4d4ad7dbba18456b8e8557421e9134106ae8618a270a745d0c5fac11da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99105c48759411aa0c15043c82b8c13fa1738e724c7ffc3a4a15250f12828942dfe0bb704d7aa12416dd8649840d85a6c2d0e53deed24c7564a77e0b58f524c7dace3ba08eb054497ff3e49316a971448235c127e1d2705cf822fc3eae17f70bf785cfc2a7e0bef0593a7e243d8a09550eaa87494197e1593642485a542a4a1e25051287adc155e1e6f5424fe6c5ad11c849c5489c29d2b1215250f5b74126b5ce09a2c824c321c130e1d6b0f7585bec13360ced42a082bb33f131f9904fcb1e2410a6735ec7c4c7dac16b61ffb2a579c87cf61de789840d85a6ca18dc789865f8564d7b121e6f79c487fe42f8a74c71600a5a257581f3898557b1624ddbe70a761c482095fb11c389c548a5625fb135a1d0f5b6f6263b8a74c71600ba6243ff2c58945489c29d2b124c9f0f5b6562612e238096ee08e9838b1317790fbc82f3c3c9e8e89223ba6f03d3130aaf2bf5aeb042ef21f790b4a82f3c3c9eb9b16b4487add1d1208eb0fb585c6cb50617eb0eb58326cbb3d8e89840d97ff45ca20a50eb44ce025d381968984d185de43ef20bcf0f2782f941932587705b287594bb060ae32ffe82e2411d61e6d05ad91f1bc5130c010b76b27c43d8aa9090f208250416a217510fa885a243d120c37049b827e53e121d37041285f143b8a171705cb87e5d5ee20d1b058d87c6c3ad6176b0575828ec17f6083b0badbfc24b3ba1f9cff84c5bb42bd26fed05ac67c2610a6513f0b8b85714178a1f9705cbbe42411d6173b0b43a7425d61217bd0af4b4c4482fe0b58f584c5bb43f3a0bfb0bfd875ac2ed61fdb0b1dbf424198a08d50ab291673fa1309a30eca87f94badd9d0984d1826642c4615bd0562828ec3ad6155b0683879641946154304c294073f21316ed061d878ec3ff6d31179886a4261346fc090b5287a94134a08270b7b827bc2e3e0a9f490487a7c104a17c50ee2822dc2e5e086f04fca582593a2359118c0658262dda156b05b585bac3ad6176b0f758556c3fb6163b0403b48243f3a099921df87563a41399d10b766482610a609f9315f874edc4621f3afe04c5bb41346980904ce856743afa177d047185e9c2e3a0a9d52048214d0121a4098eff820943f6e09f944c88215531a198098b768268d5fe21d9d05ce85d8c14cec0090429b802613f2a009b95f9f23b801317ff0412831dc13f2e33144c882155ca61aff1d5f88214c1802c7f140f882b842dc2c310f3f8c5cdc104a158ee3f8c5a9c3c1e177f041285f143b8a4fed0edb6afc767e216a70f078597de521b3f18600bf7c587e20ae10b70a4dc387e37f775af893c7bfbe3edf10b9b82adc2a8e8090f6f8c209413f2a5f15cc0b24858241b5f1860085bb43baa0bd57128697c618020a410b2082b842dc21e6747b882143d3e30c010f508314393e3bef144f8c2d842c8e0b470be38289c194e1da70433ba2c303e317556e688b0037de30c014db8b95c43c8209410b2882d442ea208d10b4487a2414ae09d7061b824dc2f02f4f10b49875542eaa085305c987e4c58021d370643875ac2fd60d1b6678a2a4539e238090b7885c5b39e3acf157b885c5b59e309715970733c63ef26ebd0f4b7d3c734c21d370ac9827e541e29d010b8bbfdc42ddaddc1056babc04115a1fad047587dec15f61ffb04a68f9c42e6a1f9cd078f740470128a917fb8c5de43ef215970f4b87845b6e1af718a9285bc39ee30b2504f863dc62fd6081b060d875ac11d60aeb05fd8321c2e0e15fb1be091973b6e31d9171b866dc618020ae10b70826242b1217a70533b0c4526e309f971b8c21442fd60c1b0eb582bac190e15fb3c41675c62ddad5710fce85a6414f2ce0105ca971fbaae31efd0f7482ce3cae30c010b76bb2c416f217790fbc85a543d2a81710aea8775417aa09ef0b2f85d7c15be15cf17a88764586418171860085bb5cce217a90fd485bdc3c1e0c9d0f4ea59c42aedb671fc108264513c19671c4a89be5bcce316ed04d1b1ac5e4e2157d05be8854414a21feb0bb5821ec115a0b0cf938f41c42dda09a35838b9f054f6215830ec1858dc113e097f0f8e85a742ac61d63049787d3cdf2e08eb0fb582d6c140e17076c388214c3a4a0aa2ec38c30041a068021063ebd8c42a4a5c77212f6c1c7eb0209a2e838f01c5af621725044fa9ec380e316ed04d18214def6215830ec187d8c125e6f970e929a43bef63962143e08213baf6309a343d8bd6054f63e7c11600a08830f630c010b768268c1a061f630b1b825fc3e3a169d0ab18758c2ffe092f0fa7b9f04e64e6f97047587dac140e0c7d58d883264153208ef0aa085ba416b215250f12bd8c4175e38097cd8d5fad73630a530ba98594c3ea609ab04158228ce76e205ad8d8c256484be0c69057485494144a0baf7b18823bcafd63809052985d4c2ca61f530505826ace756082b35bea9ac6e76e0962e358c268c125a152d0e96859fc3afe082f0aa7878442dda1d91042885fac3fd61d6b0bb5859ec17f6087b05c682c343c067176f658c268d4962092d0a968783c2cbef2910baab48c42ed9a4b1d45885c9415ee16ef068f8227dd16198b1f1988b003d16309f92f5b6a2c736a21693042a875542eaa085305c987e4d4c629d31062b85bdc13de0a1f0f4fa2a44701208b754e8855ac3ad60d1b0ef8857c4126208ad2a3f820c4a59e1dad0fd685cbc11ea081f39f7826ac2ca61f4b06659babbc6630c8704c3999d43ad61eeb0bf58266dec419d31ee68bf0c4540296314718a2a447012f6315a68b94c62dda09a33993bef042fd6081b0eb5823ac2ad6171b0503b84c43afa177d0b8e82a7531a1e131860085bb41a062c010f8e85a7418fa425f05ac877c5f52215f0c718c77fd6841f63184d1831dc3f6e0ae2cb18c7f5c2c6e2c00d318c268d0ea2b231044b8315c12ae1fd70b1b82b8c190e1d6b0bf5bef0364631f995018748c62df615fb7118c75ac15d6156b060db2743f8630c010b768268c2baa1dd505ea827bc2ebe0adf044e82b8c190e0a8704c3875ac2ed61eeb0fdd8581c3cf6099b681887ab43ada) (ReplayFast.packedGroup 6 0x15e7068b8564d76228a91470c8239cf63e08eb0fb5878ec2a82ef191fc487ccc196616b30b298754c3ea61d2b0455826ac2f96166b04519fbac12c673b704899a51bde33e9c10578833c419ce0ad10498a4c643e660cb30b598594c3aa61f530e95822ac135617cb0b358228cfdd609631d3b8244d3621931985f89f8fc191217e70464874c415ce0be50ecc85b1412465a9f348e9957c1711b51984008345c2b26bb1145488239c3b028e19508c8fe243e660cb30b598594c3aa61f530e95826ac2f96166b34f56846619e209310b9882b9c17ca0c993d8f823ac3c760ac30b62638661266173322a38594c3ea617ab04519251cb07586198af3be866e5fe08eb0ffd85c1d20927eded50cfc86417cdca198ffd85c1c7841f219b68fb1c0411d68a60c90cc30042dda15d50eea82fd42b3dfc198ffaaa7a42fe9dc19860085bb565d2d7e90fd4821a4112e0af70b0787c3c2d1ef81965a0a8445cfe1f8198fccb606370335423046a760674222158f04fc8564c648208eb05ad9f674172a15250f1285cdc16eecee97bf4855db7fd309ab0bd58594c3ea61e0b0b99abba4bd9df7e98bfbae804adbdd7e9860085bb56dd215d50eeaa1fa62b3e09f9278e6efa62a4a1d25053b66fa664826fb7047587dac1376b5e906008268ced9e4acf0b36829b415c609ad05c48326c3ad60beb0bf58294418a27b7757406d7a61802ea516d74bf883cbd31ff50bfaae7a410421edd34ff6e7a61802b1e904ac85e842a81a9e98600bbba42dd989e9840087d048ab9b1e98b76bfba43fea17f504ac82cd503d3153d0fce7fba6b35e16ecdf74c2bb5bdd30ced065695873ddd30875208f6bba6140a1f70e774c5de557018ee98aa98d1857361b6e984fcaad03add3904968249e7acbb3da6e98fb5823acb5fe2751060a9340bb5d31ead0f06830446762ac8105fa62ba613f27eff19206cba63ffe1775627487a0c18ce1e370b478327c19be157f04ff833fc2d5209f9376faad03e9d35fff5f406d3a6190e16874a74c75ac11d6155b55e0713a63ffea0e9053e82e9c106e1f0f058f82d7c14fe1eff0fbf85aa413f26edf44c882cfb41d31fff7924823fc15fe1ea704d38775c17ae0d0f0b0f8787c12be17bf0fdfad72413f20c010fffacf242dfe15934fe4be5a43f2a0ca94ce482edc19360a9b0b4d87a6c104a1d6b0bb5823ac15d68a910bf58576c3ed60cdb1c04aec443a7e0c2f0ec887e4418221e110aa082364b285f96984d187ffdc5521da50f2a87655b4d20bb70412a2a447012bb110e9f830bdc662fbc10bf5875ac11b6d66904d7855943cca0ae3046c8240dfd01d669ed60b5a2411463f896d888310c5a6a579713c4769a63ffecea904d785f143a7efbc10bf587fac10361d6b0bb5823ac2ad60c9b042d82f6c1476157b0483824ec10f6177b0f0385c6c16b60bf90600b7ea540d20b890eb285d242eca09490b78826c43b621541052687cd55b920b4d2cf78eec340d315910b58828a42ada096d2c9e77ea63ffe0b6f2bf58268c3ffe1d3f7198bef042fd61feb040d875ac2ed608eb064d8216c3cb60cbb0b3d82fec2f0e0a5b049d85c6c16b6d5a90bc4875942eca1d4f05718784c12c60c43057e8228cb74a15ab04a987b2c3e59d5a98b768268c1712159158d4859643ab208dd0fce87f74187aab290bc682d942ada0ae2d8d4e46a42dc67102c8d4c30042dda09a3057187d942ada41772b1e828a4147a0b81260e73aa63ffe156504b2874fc1346e3317de082b8c2fd61feb0eb585dac193609eb05c4856442ada563d04f4830442fa21f35061078aa7d4520855529487ffc3a7efbc10bf587fac10360c1b0eb585dac11d60aeb0ab58326c3cb608db04ed859ec17f60a5b0b6d821ec2e360b5b0423a2ca419b216ed5f9482c75815297510b2c702a62dda08dd4ba8875637e5316ed0fce8a5c59e527bff559473ca6180216ed04d18340ca37e1e1120bb855042e721fdd061e87a4413fa178d0f898314b56530c01291782fa3165316ed0ec8b772586521f9d0f01828f42af1c3298b768268c1a060b5d046e87d74d6fe1659046c82a65fd0265c7048185c342fc60c52d294c5bb43ffe0bb70412a2a447012bb110e9f830bc3b226f977de0823ac2fd61f6b05ad85f6c18761ffb0eb5b77255c52ef11064c8b6035c531fff05b785fe5f45209af2bf5b6b05ad1208a31fc49e0bc87b5fa298b7697dfda412793d65887a8a63ffee82904b882095152238095d88874fc185e52832bbb961ddf78215ad0b7182f942fd61feb05b7875ac2ed60c9b0ecd82e242c2288910fa4826bc19a257eb6d60a48454d61e8298fff82edc3ffe1d3f7de085fac10360c1b0eb5823ac15d60c9b0b8d87ceda79208d4cfe4c7ffc3d8a15554548adf242a4a0bb6dbe4c7ffc7012ce490f12828947f1209af05b787ccc1966dac12bf58594c3aa61d2b0be5a498367931d2571e474f262be271ef708878f2707921f552f4fa6723079364ef7ee4f8cc52002edc8eee4c2d6c3ff6da48f6e4d3cfdf781adc98fb2922dc2e92170cfae4e400411a9b5c98fff82de42ef21f790b4a87a54152a0c2f0ea7b3925539199c98f94874a41711a9c98b76beb243f2a16550f94874a417120c9b054d85a6cffbe1d6b0bb5823ac2ab60adb0aed87dac3ff66b7f6d2482d74fb8e0a3d0fee8a5c43c721678fd64d93bc3c2294c9042a87955d4920d030ec882e44cf3e17eb0ff58206c82ee1d6b0bb5823ac13b60bfb0b6d82d6c140e9d7135bf967bc18fa1e3914b8653273292cb490ec8830042dda1fff05c899e7c2fd61feb040d8306c82ee16ff0eb585dac11d60aeb046d8276c17f609eb0b6d82d6c3e769d71046a879942c72357104d78a5c419320a990fce82dbc2a821f5d2bf5830857362d6890fe882edb96931fff0eca8205417ca0c1505b7a192411d60b5b0ffd963fdb49209af1be085bfcafd6b9b16b4482edd0a920b910bf5875ac1936786f05c46152618021691063c9800c2a81994984d1855ac3ed61d6b047585fac15b61d3b0b4d85a1c1722)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9fb767cb86e417121755221e7b3e618020a896cbc87a85d3e217910baa82d2415d9e4f9d5bca63e413f228413bbb823ac3ef69338cc7cf43e43b9217c90676857ec15d60c1b380e743e618020b89064d82a6c2d361d6b0bb5823ac17d617eb0b7d8786c3ed60ced0576aede417020ba10f50ba7c417ea17910f7cb0ee376f30c01063885504159a432cd5bcc5a4c10aa1e550eaa85d5410a617ff0412b95e43ad617eb05bd8314414a2e9f10ee4a55e417120a9b0bb58786c19f6d978cabcc79252671e5798ab58586c147608fb44bca65e5b2f3ef010638665e618021da10462bbc0414e189798ee485f2418a21feb040d85dac11d6083b05adab9e42f620bb10edf82f0c11ddae798600855043f32ea793e77876fc2ce2082d758882314125e0a590bbcaae04170a0baef53ceaae41801aa798600874f570f21e550eaa85d55b8f20a890ee4b86e418a2c6b97cdca6083b8f3ac790b5db44e41375ac798600b1ae5f37215410ab5b34e4e3ba1d6b062d8556c3fb685b905ac6e1e618028fb90544b3ee42fea0ba1503c875ac2fd616fb057682d255f71a0798b0d9507418e20acd0676857ec15d60c1b57dcc27e414a1cfb9fd1c826eb1f73b7b904fcb86e36f730c010ffa85fd41742cbb90eb585bec19da17c9056682e2418e252c1054d72ee61802156b064d8550417124b0f0be0894c3477309f941dc70ee63c1a0d10c1dcfd6e42ad61d6b0bf582dec14a253ed05a4879242a99f5b98600a2ae410aab6b954dc85504d61e681cc2dcc5e1417d1f9b98600874f43fea17c10410931db53736b0f0600829442f821dc10ea69e4ac16f5e1b9860085aec3d7609bb0eb585dac11d6177b040d8314414a2c0910be0a6ce36d7350bd0ff585dac2ef6b001045f71ae618021d3d0bfa856842f420c51155b8756355731ff5041082d6315732841047582d6c3c7609bb0fbd82bed2172bcb93bbba4ce379730c015800bb30418a20a517a5c874d53671f4b9860085505812209a1054885a443ad60ac50b2c82e24c7ba0beb049c8344351731ff50bfa8756416b217a104108550321731ec505caa2ce419361d6b0bf58314414a2a1390e9e874942ffe15930fcc87894175eeb390600820b43b7e1dcd053a857d42a829b398ee087533d673cee9049797b0c117d8b39d19c875adc6723723499cc2ab4831de339bbbb8dc8b467317eb0b7d8fe03067315255f1c85d551272c5390ef8a9a059a73156b0fb5875ac11d617eb0b4d8314549b20a50e29cc346c2e361d6b04758206c18a20a5174f887724a83989398af88346c2e36d1398eb5823ac2ad6e788d09cc30043fea17f50be0b32037c739e3904fc9163b3c73ca39431c877c5b4721df104fc9f3f4eeee0c1b05c482bac2f927b86c31cc5c6df47308eb04fc8a103b4730c9b0eb585fac13f27cfce51cc55ac40c2df00f91cc5c1c110e6c8f047587bac13f6089b2d87608e62dda156b0b7599cbc3ad61eeb0b5d8201cb43e1ff50bfa878d43c7a1f9cf21cc214d9db2d8390616a17646cc20cbeec1cc29dca8ee36610f5b6a0e63ace0c2d068b620e7007209550a92a7764185a1fcd492ca2645a7b18039f3eca3f642e46c3d90bca8295527b2c6510eb363f676dd21d67068b91f3c2f9ac580f3ecc30b43f9afbd95b748345bf7b37c3f397f823ac3ff6170745ecb2f6613f272cec5ecfa0043c7df3d9d5a0acf6612aacdd8e9ecdcb3c3c7d93d9a54f8345d7ca20cbee1ece7764993e0b25068ba2644197d9dd9d5a08759bdbb3152f44c8b74439bb37b1f047585c6dadd1b5d984d19beddef22fe21067685ab4ac3985d9ecec830b43f9a0bbeececc58fc105a15def4ecc755458025e9d3af76276780020c010b7687dac13761ffb7f7485fd43fea15350e9a9a7fbbdb3765f05ac67b679db21d66f76cc5d54ddbdaed98eaa9817b9db31d553dcf63b67b6b216930f2a875542eaa2c01042982e4c3f260c870b438261c3ad608eb0f758346c2ab61ffb04cdb9d6545b20897281768b67c9b217790fbc85a54152a97597bacacba42dce1767068b8285c3fce2a710f0bb7d63c9b39501626c693663c924f76e26cffd6551b2bf593a638285d1eb20971646c6a36768420d16e46cc2094ebbe74c70b73a2a443bce0be71c04b77046cc217e6ffacdd31c3c2dbf59ba6387f9bbeb31f672c7f8339d1dd2d68947acd767c3acdf7598ee7877dc876e1de6cbacdf674ebbde759860085bb42baa1dd50af3acba50fd1db59ee0cb2d6546b1eb59b147bd16356b38f010acf72d66e5fe08eb0b8db4d6366b31525264f74d662bce17670a92b5ba346b3fc590f62825543c2e080150ac823e42d2a1e95068a85b9c12ce1d670ff38285c144a1d250f1282b9c1a2e0ce7712ca3ba4bc8ed68974e0a27a43c4209210fb8affa41a0a08a2d0acdcbfc11d61f6b04dd87fec3ace0a1704b385b9c2bce17670ff3b4965d4b21d250f128345c19ce8a915d88b59a417ce6dff0ef37a9663a4a0d1745488e02417ced7010ef3749662b2692598e928345bc4b317330fa985eadf93208a2fe2cc5d9c2dce1fe7762c67166102656fef62cc259d7f32f8590eb363166fdfef4598b9d827ec48220ced04d196bfc4ea20c932c817e166104a15c505e28579c1a2e0ae7067382f9cda3ec7011be0823ac2e0ea0598f5185a8c1686154322ce6fe663c2e0a170eb3a56642bcefa19068b8564d17320b790fbc8a9c43ece66ff05ad87fecbdfe1de71c04a3ba419ce1e652c7f62e67152238090ef39cbfc11d609bb0ffdb7664e93efee9059a87fd3bb330c010fb582d6c13761ffb38ef85505fdd2bd110aac65667b9320b790fbc85a543d2a2a71537487d9c2bcec999550c8345b9333e9c1067382ba43ccaca99694c82bc419e20cd15b4c8594c135608a30fc18211418764425047583054b5fdb699840082fc414a61f330ec09f8fc2a6217310bf38322415ce178905f2ae06395330c010ea0855041532bc98e94cc5ccc3ea617ab0451bf264d31e0ae6fe4cc770cbcf5bc9995709ec7bb9330c01430cad4643a82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x527ec052f7c95b50aeed94eec77c963ace15254f6c9327b5e4bab2504a3831dc2a8e1fb70b9b85c5c156e8ed95d92951db0e4b09f94c58ad763764b1d670f5b822b5c6c2cbd8d592c3005ba4ac92505a885d44186e09375e9285f3415ae1fad0a929b7b37a4bf2490ab37749618020ae10b7085e9c14ceb52579248291b6a4b17cd0f938291d862209f904288268c2fd60c1b0eb582bac190e15fb5f74724972c4aa12505a38289c3b4e0c47676cbcf63424bae250baf82e7d7302c7014202823ac2a4a8624d712fd894111ecb410bb37d897f80a8ed9676ca20e32c4b16ed0ece82e742a4afe04c312c5c6ce85dfa258b5b820fc2eae1df70acf828fc3bde15270554b3b6567b2b358c912c5aa41a2de225b967a1763444b0d070f83875ac15d60bfb0bad9707cf61dec25fda285cfb584bf6c50bf7730963ffee425060b7d0962d36173b0b43b7415eb91e4258fffacba43a7e1d256c12827e5fb91d8258fff87d54195299c905db85a6c3f9a08eb249f87afb204be7c5634085fac698268aec012ea0e5830a17e7045687eb5da89efc58fffaaf143a7dcfc58b5d826ec3ad608eb064d8206ca18de7c586008314414a250c70f488326c2a821d6b0ee0b7303578b99c545e272f1619f2da48c5e2fe7143ffea3c52f7f823ac2d36d9c4d1e2c7ffc182e5eff04758206d7d8ad0910b75875ac3dd6155b0b5d8201dab8b16ed7f7487fd42fea1d590f1aa07a3f38b1fff04fc8305bb38b99c9060b6671612aa155550e2855ac2dd61d6b0f7585aec100efee97b80687163ffea70104758305d7d8b081b0b4daaa041801eec5c762afd159d8b1eef7b6263b1619eebf44fb62efd143b12e2c50eaa85d543eaa08530f4fae5143a7ab28104758206c3dce0c510528830450c8a1d6b0b5dbdc03c58bd8c50f4fae5143a7a1635660087fd42aaa0b550b5d826ec3b761d6b047587bac2ad60bfb04fd87d6dbdb2086f05e1a1c13b18b087d0e92a08e5118a0b556600623171e8a16bb0add876ec3ad60aeb0f7582fec3e0e1f5b36376fd173e8a0b55464067d175e8a85016b806bd162eaa8c80e7a2d27fc2d458f458600ac9143fea17f50eb5824d42ab615410bd087563f68b16ed04d187ffc2afa0b7d04718338c11fe968151a285d5502221616f1a2c75ace539a3458456b5fe3868b156b32e7857c43be2ca390baab34e3da8b176d0faa82db39a8b9545066a8555c13ee1eef7ca265517728a1ea9064b833dc3deef945d700b5c03728bf1450eaba651613deb305490c87d54ae3ad180f8a2e89142cae16f750a285aa43dcda1458f73827e50a221d552f7f823ac103609fb052883144182286450eb585aec115a16350bb68263417e986458600855ac17f6b2450aa0bfba43b7609a10f7587d6c3ab1b2458ab582fecdbfd92458f08ba765b6e1a245860085bb5508a17a90fd482d1c152e16356a2287d542aaa0b553147b4603a88bc701476cbcc0411d60b5b0bb3827e42cb215250b9b820b5d821a845f8228559c2d52ba10f822eb80513b1b0458600829042c820ae104f0b0116115a1635068687eec10f60c7b0eb585dac11d6157b05fd87aec3ef65bff0ffa79e170f0a169ad3c2c5d5d8f0bba11046b61e1611d675eefdc2f5c043b3dbb858bbaa6e13b70bb2e90af366e163ffef3850b878757d480a08fef9c2c7ffdfb0a0cd504fb8317c3cbe09e741c2d7adc3b3dfd85840087ffde30a1ea904d487bdc141e090f05b382fddc662d985160085ddc3b8a7b7f0a9294bfc166dd985f1988b005130a0b37041294bfb130b16252c137c6163ffeb2e9060bacba4102e0c47476c706163ace082545488e025bb81de858b5187a8c144608235e0073a16d1bee2050fce8288d8209d68584fc9b1bb2d0b1ef90f9c79a16190e09870eb587bac2df6099b2bea76a179db28a04cd42c2c9d5e0208eb04dd87fedfdd217f50ffa821d5fa09e2858b8d823ad5e0208d6c142c7ffc145a08a705538275c2c1e0a1f042f8297c2f7e0c7f0f3f825fd510ad8850eef7121611d6d181397f7e216ae3ac704dc42c5aa515d1d885c4ec8555416aa8300d442c5dd57e0a15b70554b02143fcdd0858ab585bac3ad61eeb301f70217140a0853576cac8137e0b1fe70b54abc159e0a0b7ed782c5af5b7f1cf058429a8c431e0b1d257b82f1c1411d61ffb0b83955fc6442e800e382f46058e018705b36f8207bf60b085305518341c2e0e1d6b04758326c13f6d1811b106cc16180216ed0aea877542cbe175f55ac60c16c4ee0c00fe82c78d43f39bd05baefa3163ba0b15290b9482e23da0b0ba50aca8279419ca09632aa382bf418863ddd0f82694163ffe1d5905acb7b642fd25c1f05b7826bc19ca15951cc082e94ea223cc0e882c3005020a54af1260b1d43820b0c3d0ee66041619f2b020ff02c268c3ffe1763057f822fdac0a6aff045685db43f5ab004eb02c214de4727c8ef302f181491de37c0e302d73bc91de445f396f6e8162e7678ef047587f448005aa058b7d906fc13f58a058a92827e4993db20585bf8a4842d7a8ed8f102c5bb43a8662ef0ea66081613f2710efe02c5cfc115a94050fd685db42df609fb0eb5823ac19361525393f650162b7e17cd5202fc9242c2dc405f92487b9b080b0cd5051387bdc13de165f0baf87e7c3dbe16bd0be6a3b63600b16ed04d187674173a1e830ac182e0c151e08df0f7f876fc2ffe8ff96440828fb1ff317750b5ea1fe36ff3419d0efa75fe62dda09a30abe82df54a22083ec3fcc5f35e4920916ddfce6fe4122ddbf98616b13a337f316ed04d187a0c2b061d8305c185e0c10ce163705478227c11be097f0f7f87c7575f20a3f6f7cb97e413f286f90bff85af565d217cd39df797e618021d550baa8214c2ffe16bd5974830b42f9a0c770edf857c4ad5e467f068d831b418a20a510eb5823eca83a15a10ee677be613f2c539437c85ffc2d7ab2e9061685f3418ee1dbf396787554c45e6beec37cc214c3a4aa008dd7cc5dd506720c7751dcaa9e5c9f216bb04dd875ac11d6161b064d823ec1036) (ReplayFast.packedGroup 6 0xd555047285b9415ca0963064485b443f1208e9178082f0dc6aadd550eceaefe3c6ab16ed04d1875f42efa162f7f408585bbaabed55225b8579bdaab8d554380a9ec43bcd8d5585f3bbb64e14e3a60eaaae1554b8b995558672bb155e2aab15542aaf1b94a76e1dcb0be58594c3aa6088b06358e604e205f155d0aabf95362ab17ff0f6f877fd13b2163ed0aac31ac3aa617cb7a2a7f95610020bf16372ad154a76e1dcb05e585f2c3f96082b0b298254c3aa60b530fa9824cc111615f30485832cc3ee60c0b0ba9856542bf29c550632829942eb20c893e6e874c43c321f7125f7833c338abc6e538817b1578dca0895049498d7de8ab53b75a2ac5ffc3dbe1dff522a79157244aa455c4ecba15388ab637f397f823ac13761ffb7f74bf063d0ab163f67caab85413f29055476cb90e5568190558e9e98e743b960bcb0be58594c12a61d530679857cc18d6b794e7cac2de42ef2f8e50a976de575c2a09f91920823ac3ed60b5b0ffda7b958dca1d551600b2f1496ee0c870a97b8d14119db3958600ae6542dd99395860085bb58dca1693254e831ac3aa617cb68ca877fc2ffe1edf068b85aa5d32a1d3d31ce858fc13f23241047587dad732b0b5b04dd87fedcbd1e995c76cac65413f2c5e57112aefa3632b09f94df4746562dda9a9504ce874950329c195f612820fb032b16170b54827e59d2a083f31cea9a54e21dce958600821f45082b695847587dac16b609bb545c69a562eeaa4050fe69cb3c2b7dba958456bde4415d99a958b76af2543b3a09170b548749413f2fe5156608341bc52b16a92d2eb2853852b1d25784a60a562bce1d25518a6f2563a4af0950af3bcc53d92b0c010b7687ffc2f521fa90fa382a5c2dee1e0f06878223c3d1eb0950e9ea025412aa15550bb38c90465c20958f84ac5aa50a29b095d04a8563d75cab7150efb6825610a61d25538a602574e2a175504298b0042b1e0c875d72875ac3bee155b6b8a6dc57728a17f6eb8ac5fdd728a1d3d0f2c69c562ece16a904fcbad63f62b0d070f83875ac15d60bfb0bad856edab898b15bd2e89043e62be3150523bf4542d52bd14f18add5fd462bbd1504fca3c1417cdfd1584fc8291b7a2bca1552f88291b3a2b0c0105a885d459ee21716c68ae7424160eeb090bb5820eda621e5158bab8779c13f2e614c28ac27e59429f9158b288791c12ce16a951887a45614a20c5127e3b53054271f115868d85c6c3ad608eb064385cedeb91c11584cd97a7c3dd609874800778563ffe17df6612b38535c2bbae5068b738563ffe17df5d7285bfb6c2bc6e50fd28310cbe2de615e2f285c8d942a1e177d0ac7cfd8e026d1f047582d6c2e0ed684e50aff595182a0cd504fb94d7c13cd9215d60a94d7c180216ed0bd487ea410d217f70abbad9c43cedac158bb3b9d93982b1fcd5ef263056180216ed76f2a0f942baa1dd50bea85e74144e095705af87e04113affe5476ca0055e8b290150475a18042b3d9015fa2c823ac3ef60afb4e726005767ca0ab6fff2c74f5e8b2475d04758596c13761f7b057d85c1c3bea1ea30acf98e743b9617cb04158594c3aa61f530499832cc2ea617430457b4f9587c9b3e5abdf8579ba7cbc6e54e728e0247f12ab64e1f2e8b942bcd83e5f5aca7793fbcb1759243e6f7978dcabdc1490867796d17ef458f6f2c2bdc2dde16e72abfa9503ebcb08010b40aeb94124d95e584008260575ca0b56e2f2fad65adca8ee54f7282bbc2abe1f5f04f385b7c133e15930b5eb7b94185abee50bbc87de4139e7e7f06276fb978dcabb84ef72e2814196d9ee5e772aeb9556821de6e772ead041a2d8ee5866a8567d75ca1edeeb72c5dd5cdc996e5dc428a9c3cdcbb3055e8269b97dd8a1d26e372c303d050986e5dd72bf593f5cb88e55d72c5dd572c9dae5bdd7a5a1411d616db05ad85dac2cb21feb059d82e4418f208d4d172c2adcb83a5d0f05ac82b642b0a0be8ce72c268c3f9a1f9f309fb939415da1e4d0b7d8250cc939e4e584d1832b4155ae68505717e3963ffe88e50aaa875543a4a16ff76ec8345b11cb1fff6fb285bfc1a2e16a97fb27839765d2639d04159597de401ff65865fad0850441df658fffadd943eaa757f060ba0414a20699c8dbb2e1d954eca085373b2fdc1417cda7658fff8305b8ecb8f8905b761d97020a08eb040d85a6c2d0e900165b26ad96178a7f3ee5b2d2dbcfdf98b6585c483004b4dee6050ef8857c4e15e1e493d3760d963b82776efeb2c7ffc3d521747064b833dc3dee0a0f048785c3c151e098f042987495f2c9a565860090a7c13627e02fcb2fdc1417edb9658fff85c8c2b2616bd573287aa42e8e0c97067b87bdc141e090f0b8782a3d7cca16a905b36f99616ce0bf740f89cc0d1321ae658fffa0a1564ca1e830fd38319c3c6e168f064f8337c2afe09ff067fb299410ee0aa96d428785b94cb0c2d476c85aa43c2db2658fffad19414fa0ba7041b87c3c163e0b5f053f87bfc3efe8c650bdbabc14142d8c658554b6a14142db4658fffa9e95af4a84650f44a9a9417ad846584d187ffd20ca092d0a9685a9c3c1e165f0fdf82aa4102e09f95c60641963ffea6a504d38343c3c3e095f060bacba4195217cd0f5f827e42a4a622f4812993bbaf4b1fff05db876dd4d49a7a584b882094185aaf050fff8259c188e0c17040b87b9c122e0a470b738585c2acebda5476c82f9c644279eb40126f6963ffe0b790bbc87de42d2aaf056dc28305c102e2a710fb387b9c122e1567052385b9c2c2e1767735282f9c19ce1e250f3282ba4134608ad5b52ad3a4580279472b6782f94182a0911051882b8c3e9208c305cd823ac9f3db6a599108326d29d2169af352e3ba5ad11a6a5fd12aea950d4b16a905548759b754baf2504138595c2dee09ef045bb0a942eaa0955620285f34103eaa05171070a963dcef2490be68207d194a1d550bf787eb4115a547ec652c5495740a62beda52c30042dda80a5057085b843dc21547052385b1c198e152505c885fac3fd6081b0eb585dac11d609db05fd85b6c16b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e0d84d187ffd841a092d0a968283c2cbe1fbf0ebf85aa56deabae50bbf8214c3eda16fb04fd875ac11d60bfb05ad85c1c3a4ad684e106ff035041b1ef75bba7f037701a16a97606a27c43a4dec0dfc06a6dd575ca917504d1a90342d4a1ea5054fb7f53481bbad50429aefe54621f80d8bbab4dd3701b1fff057f8787dd3e9e80df806b00343dee880d8b87addd3e01b17c705138769d07eabae57d3abd793801b9ff504ab827bc2ebe89f541fa67fd7efea1fd752faaeb95f4eac9f4fbfac268c3ffe89f54dfa8338c11fe1dff0b548214d77eb09f95d4a85cfb37ebabf50f54b3dd357eb09a30fffa0fd42d4a1ea504f78787c153e1e9f61fac5aa55ba983f58fffb77d415fed9f4eefac5aa59bea0adf6f3a87b7b9bebbbf95afab79d42ccdb5f5cafab79d42dbd95f5feb2b97d7bceabad4d2fac7ffc18ae1dd70b1bb79d42a6dd9f584878797dd3eb095f54fafbdd5bc29c9f5caf2a27d63ffe9ef5066a8555c3dde0c5f0f2f8757c11be09e70b54827e507099ef5dd72bdbd55eeacef5f07a85d5dade9f6f58bafafdd36deb1d7f587a75bd63ffebaf506538283c2cbe1fbf053fb99d375eb1fff457a858743dfe1f7f7dea87f7b15ebb2f50f7bb5dd365eb1fff517a8257d69ea17ded17ae73d42f8e0a2704338249df28a1d26ce7ac5bb546ea1d9d573a733d78dcaed055b0abf79369eb09a35dba87ffdf4ea0ca70f6b8307c18bedb74dc7ae23d413460b630433858dc113ee0f4c47afb095f4eab0f5865387b5c183e8f74f07aefdd5feeafa75062fa7dd3feeb15897d3a6fdd63c4e1d5743ba67dd63afe8f74f7bac5dd5f4e9af75861bb06539eeb09f7764a63dd63ffe15d76dba6ddd70dcad775fd3a857db2eeb0853423a79dd6117e1d257d8271dd7f4ea0926c3bac2b7d2869fb75fd3a82d5b76eb17637d3a76dd7926a1fbecdbac7ffc2fbe159f041f82f7c2eae0a3f671a74dd62ddaa3750ecebe9d346eb9435671a70dd618020c417ebac56242f4ecd74eebac2de42ef2f8e515386b5d75c2a1de6e6bac30043ffe0a410b2082624134e0c670533b25d38aeb0a470b54b0c45d2eabae5663a8549bd2eb1e670e92a97c392ebb1750a93ac114164db175dd72a09d43ccd91758f138755c13de165f056fa3b957ceb15e76f3ac214d85299e758bbf8214cb97dae75e49abe9d4147d8e758fff823fc15fe1fbf593a85f7bcceb1d7f649a699d61802732767e2aa2e3f4eb09a30fffac9d43ec60a67049b82bfc122e16a94dfc6c9d63ffefc750b9287f1c14aee4750b0f609d63a4abab4fe3ac7ffd98ea0c670f1b8327dc8ea0cfee63ac7ffd70ea0ba7041b82c7c3efee475a6efb1215a169c475fc3aa11d63a4af314fc3ac799d75a9b8758fffa02d5dd6a17790fbca7ed4134e0bd70f0f8305c3a9e0c2f685a823ac1036169b4ce4ba924bf5d9fb58600ab6d50f6a0ae10b70826242d8e0cc7052387e45d3b216a94b5a61ed7c76a9bb50b548559da7a99bb5c4ec8565c3d2e156774ecb7443e76b09a304fd85a1dbdd22410f1dac268c2d4a1ea50ad28595c3dce1ecf042785aa4fb7dadb5dada8209c2cae0cf767626d6d74b6a16a905238559d17a9a5b5ecdabbb142b2e1e9749228559bb36b0c01057085b843dc216c706638291cdd7a17eb0ff58206c3ad6176b04758276c17f616db05ada75c3dd6b0c016d5a8310416c21e470ba38589dda6996b58bf58306c3ad60aeb0643857eda091bab58b91a1f53b56b1fff605ab2ad417aea534e55ac3005116a0b51046885a24192e1557046bbf2d42aaaba10fe5afb2d4580216870475a32d3d96bc4b55ca2874f5a9698cb585ad826ec3ff6d5c4ea5ac22b42c6a094d5f8087fd3896b1d375600823ac13f61687043ebec54115af80176a2622d7216ad7d54beaaf413a16b1f6b4d9a642d618ae0cf7505ac7bbd9269c0b58fffa5cd3016b0b7905aa85d543ffeb735539a859443c8e0c57622a8775b6e6b1fff05b0a5cd62c8ea6e50f5369cd63ffeab350ba38325c19eec455048766cd613761ffb7f1a6acd63ffe93350b138555c3ddefb850f2f64cd63ffe83350b44b1e1417ad83358b7687ffd2a6a09894d428269bda6b0c010fffa54d415c209e104d3b0114164d95358fffb24d54a6b1e1f77e2714d618021d6505089aefc917dd9358fb58256c16b61ffb6882724d79c6a0bdf5eea85bec13f61d6b0475855ac17f609bb7f1affba5672a1ff504aab7664166a749ee71aed8d51c6bac250ef77d8d62d52c650db1af2f552c69d6358e9ea97532c6b82357deaa88d42e46082504ef8779c2d5209f94392a1765c6628ed91600874f54baae5150512859bb446bbad50e92b1f53046b9c350aaa82aa5cfaa16b6ce1ae27642d6e15250ef3b945413f2c345360eaa603286b0c010b7687ffc2baa1dd504f78597c12be159f05cfb00d43dbecd450e9e877d4115a09bb5bfc823addba9c0358429be215f401ffd58af385aa50fd1dfd5d6ea87a7b3fab09a30496854b4102e16a966eaa6f542ed9d7d58aaab9f532fab1d55622a79f5616aa7eff76ea71f5775aa87d58429bcc53f7ab99455deaeb09557aad884cdeac5becaf9efee8d5eafdb142a7dcbd58ac9a4e5317ab0b790fbca2765a7ab15550b548c8852dcae7850fb360f561a2e1d25460a6f7561346092d0a96bb513dbab1f5568c06b75610a6c650e6eac27e5da8a16fb04fd875ac11d6156b59ca697570baa1f235d6a6175610020bf16372bcb542c52155505aa85aa46442169b047587dadd5aa0ce55d6a94edd0aaa1dcb0be58594c3aa6083304998222c19660c6b0acaa715414ca0c890e98833c43ee2174104e86eb562ffe1edf0effb9153d5ab1617048b8239c2bceddc8f96af53558dcab45529db8772c2f9616530ea98222c19660c6b1fc496a7c19ca15954e2a8319413f26d9eea6ac2fc58dca955558aa87af4a76e08bd0ee585f2c105616530ea987d4c126617b306798222c19660c6b0ba98fe255eaa1d310644855142b2a0a654e2a6bd5610020bf10b76b1b9419e21f710ba0876041242) (ReplayFast.packedGroup 6 0x8f6dcbb687a0dfc0aed6d063b65db7b09a17790fbcaedb5b25aeed9490a6edb775cacf950429a4853d6db1fff05b08591c168e17c705138329c3d4e1da70433b613416f217790563bbdd5ebcaf8e4f6b6c7ffdc2da0cd50b138555c13ee1eef062f8797c3abe08df46c682de42ef21f7904e78279c2d52d16d776cb17942e46e294e8b6c7555e9d21d9ef0b6c7ffd4f5a1ec504aa855543aaa0b95764ab99b42d121e8905eb830dc3a4a1d375d72a9e13ccdbfd7579368585d4eca0817048b8579c3dce1d2541eaab5d575cabbd4f936c7ffc3a4a0a254e368597c3f7e167f0ebfa7f542efebae505ef671b6180216ed0fffa11b42baa1dd504f78257c2ebe0adf477285dd5ffa9846dffd6aa1b42e3e0a9f0f4faeb951c69a86defd6829f43bfe1f6f0ac9aeb9500da162f0bbcb58d5d019806d845cb8d53ff5b8e750bbab3853bf5bafad5d72857fdf0e9afadfd3a87f7c147ea18d0bbc87de43b9e7e7f0b2769eb6180216ed0fffaf8b416f217790fbc85a54152afdad0bd487ea43e8e0a970b7b8783c1a1e088f0f47a0253fb5b16ed04d187ffd455a099d0abe875f42efa08e3067185e9c186e08ff0b0b858bc2e9e70bf0b54823ac3ed60b5b4182901dcb50617eb0ff5875ac2ed60c9b04ed85b6ddd5a08550f2a859e414b21d38f756edab4b0ee09790eb28de044ca1b6ad8eca820550a928aad0eb585fac15b6c5350e9c82e2414b20a9b24c785dac2bb58aad864d8276c1712498f050882965b5c9a2ad8fffad2b42d4e15d70b2f87efc3afe08170b54a7f55195b0bdf5d72a79d3695b1fff6496a62b415fe09a705eb8787c12be0c2f7d72a39d3315b0c017b968250416a21f510b44824dc3d2e15670b54a783575ca1d370429ac2358dca1fcd5974b83943a7af64d05cb7dcb61802872d0b2082b842dc209890533b15d30e5b0c010b76b8cb42baa1dd504f782b7c2bceffd50bbaaeb951dca0853784a78cb61346d52d5d72bc23410a6cd2d0b5287a94153ef6350f73734b7ea5a09176eba7d4b62d52a009714a754b7f4ea0a3f0ef78779db25a16a90b918214d1829d92d851f8779c2d52eed962f2724b63ffe0ba7041b82c7c16be1eff0fbf828bc142eb8857d7287f7b7c5b1fff764ab58b5ec5a0a7d05d3820dd9599f62dc346874f52c59d62d8b3fa05332c5b0c010fffb28b412820b510ba887d442d120bd7061b824ddbe99ca2d8b768268c3ffec6e561e68267419c617a7047fb2f55479a1dff5d7282094a76e083f52ea8772c179617cb0fe587dbc2ca609530ea982d4c19e60a0b0445879ac2be60cb30fb9831ac18163f897fe6ab3342c2e09f96be68b2cc5081ffcd842a85d543eaa16176be6855ac3ad6155b0eac85fa5b799d7cd8600ba454103608eb05ad826ec3ab2ea791d8076f378dcae355533a9cc9d99ea156b05ac876bc3ad60ae9394e85d3b479b0853556670f3613461fff6372adb35559a16930baa8214c2f261d93057f8269c3c3e095f05718321c2d0e1e870eb5823ac15d6155b0fb587fed1cea639d065e8772c179617cb0b298254c3aa6df650445857cc19661f7306178fe254a0a1fff0ae2b1d936d9b1fff63668269c2dfebae5457a71b37f59a1e6778467eb361802bae5517a8549c2c82fa74d566c5c8d6599cacd858f87bfd4b1a1f7ed966c5bb413461fff7a668267411c60ce30bd3830dc11fe16170b54aefd3599b0c0105aaada55dba9f4cd84d187ffd029ac8cd0fb18299c126e0aff7f288341c3ad60c9b1910b8024122dc8cd860087ffd3e9a094105a885d443ea2168905eb820dd0d1a1d3d6fa6f99353c199f4d8fffb1b95c29a1f7f04d38787c12be868d0e9ea4534c73a0cbd0ee582f2c2f96082b0b298254c3aa61f5304998222c2be60cb30fb9831ac2ea63f89254e8e024182e1fff6372827e5beca0c2f54a6b30543d7e68df6f42823ac1a0e1f070b43875ac15d6d08505fd85d6d4a09a94d8fff82f142b8a09af05b7a889540b1914d8fffb3933c29b0c016c2685905dc99814d8fff85a9c2bae1fbf0ebfb6133dc9b838d04c4a09d39c9bfa750bef63937f4ea1526fb26df2bc2e86083b718887a8bcc9bc6e55d7298e743a6e1dcb0be5820ac10a61d250b298754c3ea60933065985d4d089a38091fc48559c2d5209f9722682f142b8a0b970fcbbde35f21208eb0b9d85a1d1a2a8b14f226f305415ae6eff79da611362e2e0aa97142a7453b09bfb8d065387b5c141e0c5f0b2f829fc2afec9355d7285dfc10a61d255eea85bec13f61d6b047582fec16b617076b428205bef1b16ed0b7d827ec3ad608eb05fd85c1d9e8aca18fdc6c2005371a1581410666e37071a1e1d064f8337ddeea0c3f5d7282ffc10a61d250f0b85aa5f429838d8400a36342d0217c70513b1dd575ca82750b3363637b31a0a1d058f82d7d8b1afa750fef69637adeac58ddd72857fc10a6c295050b766361346a18d0b5287a9418ae1eef04f7a82d575ca1e9f61fa87b9b431bf68d0bbab3a35bd1a0cd5534677a3775caae8d5f3a87b7b5d1b82757c3a73a3612ae95e557867da37ad1a09577dba75a37286afa7504cfa73d34d1b827544fa85b7b0d1bc37570468559d551a9a8d8f7b8283d1019aa8d8b0b87ffdc51a0aff0f0f8257c3f7ea9f4f146c205c17e2b48d06848315c12ae16374646854dd75cafa754af2632362e460853623a6d2362dda09a30623b3bd575caf08d0429ba2342b061d830fb1b9dd3d11b1ee70af3aead42aaa8294f846c7a7d75a9b08d856b924fc11d6f3b4f046c7ffd6e1a0c5704ab87b5c3bae1fd70b1bb3c35f6e9af0dc13a854db9e1bbae50a9b8214df229b70d860087ffddc1a094105a885d443ea208d10b4487a24192e0bd7061b824dc2d529e0d0bbaaeb95e4921d370429ac4342e2e9d1505928346c1636171b044d875ac2ed608eb0f75828ec17f609070bbd827ec110ec90d0576833b45c4209a34e2c9d23b921b16ed23b7b88143f39b10d8fe682b5c2ddaf3b5047587dec15f61ffb0b83874959d099e0dfd3a85d5bdc1b09a347068238dd019)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16376c2682de42ef20997770ebedd3d23b1fff570e85c9414ae0af7057785bbc183e161f068f87c7c113eef750af7aeb952eea169ef70eeeb95f1c9ae1d8b768268c3ffeeb6d560e826742b3a0a7d04718338c2f4e0c370eaf827fc11fee16d0fdb82aa42c2e9c1d041f8549413f2c3455c7a85de43ef2162f0ba7919fcb5059c1ddd72aefa50409ac1d8fffb20742d4e15d70f078317c2cbe1fbf0abf875fd029ae16d05bc876dd0d4a9fd50a92a32b3903bcf75060087ffddfda09410b448555c17ae1e37049bb85b53c1abae54226874dbdfdb1fff72f6833fc15fe09a70f0f8797c12bee16d05db8305c19528e750bbab3854164a09f9608aa0fb410aa1e55788abd0943be215f1047596abdb26983ed86009e5bc96de5a6f0475877c42be2081b52b2a2d943b920ab141b29bcfbcbdba1ed05238279c122ed84d05bc85de43ef20a950f0b8579c3dcee1ed0554a1bb5f4ea1de6f0f6fb5b43acda1ed860085aa5d5da1641057085b842c4e0c670533b1bb412e28e4d5d728799dfa2abbe904299bcfb8ddbed6d0aa361bb775cabb6d0eaa82e55ccdabbe8f576c30042dda09f95e76833542baa1dd504f782d7c19be0adf7feaaeb95cbe9bcedf7baa93b43dde1f5f046fb61342ef209cf68b6bbb658bca1723614a693b6134688ed0b5287a94163e0c9f054f877bd5baabae57846623b71eda1ec50eaa82e542a4a1d2557b6b61342ef21f7977b6830fd75ca0bfef7b6f99b56949af6d8f41b99b418ed) (ReplayFast.packedGroup 1 0x8017e8e856043d529a8cfe8ec200417e21fff748e826042ca20b090f238225c18ae09570f6b8775c3fae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 59 ||| neg 61 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| pos 108) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 84 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 119 ||| 2 ^ 123 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213 ||| 2 ^ 216).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h119 : (2 ^ 119 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h216 : (2 ^ 216 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h76, h84, h99, h113, h119, h123, h136, h155, h169, h193, h207, h208, h213, h216]
      rfl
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b59 : CertH5.Sinz.extAssign p w 59 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (59 : Nat) = CertH5.slot 58 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (58, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 58 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, false, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b38 b42 b49 b56 b59 b61 b68 b77 b84 b96 b103 b104 b106 b108

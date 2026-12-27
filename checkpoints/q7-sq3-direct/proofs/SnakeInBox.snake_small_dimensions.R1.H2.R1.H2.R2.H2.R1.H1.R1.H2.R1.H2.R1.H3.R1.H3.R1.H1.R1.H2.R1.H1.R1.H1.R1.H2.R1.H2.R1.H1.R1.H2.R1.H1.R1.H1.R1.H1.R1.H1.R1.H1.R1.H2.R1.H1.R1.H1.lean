import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42334217805837))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 79724190736521) (leaf 97316511015053)))))) (.fork (.fork (.fork (.fork (leaf 97316511015049) (leaf 97316510998665)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782210711)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119309428007061))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547)))))) (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628540137479))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 33538124898317)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739076749))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 105015105904783) (leaf 131404458746027))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 64324987412501) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841239))) (.fork (leaf 135802505322675) (.fork (leaf 135802505322647) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125705) (leaf 119310502109321)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132727140421)))) (.fork (.fork (leaf 44535388872717) (.fork (leaf 59929625468997) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939107644646129676) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 61029271347279) (leaf 61029271330887))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 122609573945547)) (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 131406606491847) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843418185) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594038632592) (leaf 46734814781461))))) (.fork (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 1761367))) (.fork (leaf 47834326425623) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976533143))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418591)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345474265)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 15772442787) (leaf 16309313731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627415068771))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257))) (.fork (leaf 70926084202577) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332411))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))))) (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4555173) (.fork (leaf 4407719) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4473273) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4538821) (leaf 4407751)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4538831)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4456921)))))) (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4473319) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))))) (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 14698086424) (leaf 123155503644696))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 15033172027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 37716295688)) (.fork (leaf 38387613732) (.fork (leaf 38924746820) (leaf 39193231434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 39730249820) (leaf 39998783592))) (.fork (leaf 40133034092) (.fork (leaf 40535769206) (leaf 4964915))))) (.fork (.fork (.fork (leaf 5046879) (leaf 5128809)) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 44162933309)))) (.fork (.fork (leaf 5472915) (.fork (leaf 5554845) (leaf 5636775))) (.fork (leaf 46981849669) (.fork (leaf 5817021) (leaf 5898951)))))) (.fork (.fork (.fork (.fork (leaf 48458424905) (leaf 5980881)) (.fork (leaf 5997267) (.fork (leaf 6062811) (leaf 6079197)))) (.fork (.fork (leaf 50471936591) (.fork (leaf 50606170703) (leaf 6243057))) (.fork (leaf 51277341265) (.fork (leaf 6259443) (leaf 6324987))))) (.fork (.fork (.fork (leaf 6341373) (.fork (leaf 6406917) (leaf 52619682389))) (.fork (leaf 6423303) (.fork (leaf 6349397) (leaf 53290852951)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcb01a84b6073781d800f100790479303caeb6bc242d1ffe5803422b012300e680ebf076fa1dc81dd55b5e12168fff2ba6a14600a340a36073d839f81d9c078a03dc81ee81efc0f7f43e081f081f0e07c4294aa159809d80cde05ff81448aea088ee0755342a812d6538e05ab91c79ae9cca302bb415ea0135489ab44c795f4c1ecc8a272bd12bb6014bc100d2bde07712be8cb33911aeac120800848643cc2b6b0097c097e07b32206914bc4eb142120ec3c1b1e0c8646f5818c8142e96ef4254822a92612db6a60468ad6056b81b111b168d8e46c501b181b1e0dd606f98376c0e120dba037483828aec8b5b542988225a519434691a3c8674067781ac80d7caa820f4497e00b1683d99aeaa0798452515df4af02578a17efac08d15ac06c446c5a36391b1406c606c7837580e120dba03748382abb2412190da08da66bbc236280d92044206db837dd651c15000ce0100d6570b631844395de03d62b0236581d76e85cf21b4124628d8a04bd013100e32102142f0217ba39ccc08d15ae06c45adaa362814be677e304089db03d1258b6baac15c4aec28450aeb504865e418bde809308a4b2baca11300c2816260f44962d2baa01e618e4af2f6088404de44bd11c94810c3bd90b65333288a63d5aae2c8b4f2ba4a39bab8641219ae8a892e03a0d6cc8200a12191ffe572f4415824ac1cce076a03b823b981dd6573142b3016c40b64075e466f0289809d80bffa91f076c43004f0087ff95c48ae548c3f2b6b87de87ff95c981f7407caad9556ea2b8d15c7dae420780ad9156c842765683827615ae11f568f0642d8d65f82d913c8c1f560bffa5410b9e6b6f15c3d177c0c0a03e601f82b6555c351e3f5b1eae14878c03cb56c5ab8321da81dcc0eebad950fff2b7c83ee80fbc07ca07cb15b101dfe875a6b6403ffca4a4886a1f4d56f52b7b03aeab6bc1d06b65c1005add6882a03a083a68a4fed6ec43001521c743d5b58735d5ba51f3d5b5e173cd6d745df830fc1f7e04ec2b3d218001f56d4872b6b0f0687ff810d81cce0e6e074721d240e9804ecad710fff2b6221d040ed4078c03e401f290f980f9e0276568d874b02ffe93fc2ffc09d959ea09d95a021f6c04ecad7b04ecad7d04ec2b5f159f11814074a077356838793cf6987ff81d181dbc07d943ee15ab91d16076e078f01f200f9207da07db959e90c01598a0800d6a9420601e481e5559f2ad228bae0310018841d2e077407cf95a809e463eaa0acc0cde028902ffc0c8086bc46bf219d00cf20ce703420341c9e7007826a43875c820035a3508140748acf9567f45d581dc41f0c0f9a2b4181e0112d44f2329a10fa7ab40831fab2fd280075b41802b3d41001acf6881705ffd67a85ffd65eab2e159641d3c0fff2b30a3af80f120f17078f01e411e4c0f2b279183c69acd085b102d91597c7775492d18fc0cde2a0d03bb912d54d0219bd58ba0e9c0732acbd0cdea8350512066f55ff8243224b81cdf4cda19bc040047ff95925102c045603b481db81dbe87722b2583b5da90e1e31ac550566144a4a6e8200a12191ffe56394415824ac1cce076003b823b9cac7a85669dfd076c6a4381d790a2357fe0c92d636432b562b87ff958ad1d160f1e03e481f650fb84f2303e935071a4b1506a0a240fff2b0f1584d1d7c0f1703c823c989e460f1a6a43831f8a8343bba08008fff020401d001d1c8749063f13c8ca8344f326a438e6aab08a1da6affc3ffcac148b4f2aff357fd1dbe85b27a150fff2affa1d981dbe8772077513c8cabfcd24b44351497475dc31faafe431f89e5e040047ff9526d0a92054a054b02a5c0a98076a07bb01f200f9487cc07cf02028101e05d203ab225acab4e856605938a8745434858e07c7356cc0ef8ca8f4bd1a13b80f34d5d854baa132034e2b326ab9c8c560643a1af11af486740675834a81a5e1b5664a1090b658d956ed1afe86c0433a033ac19f60d5706af01af019fe0c864633956f5121c08db258b0fff05bb2ff18cd2219390d788c67033a033f81ab64ef2167f08ee2ad593ac9950288872ad52dbb02cb6d9a26dd85e8e6dd80f474bd1c3b387c5b521c0b2c538e03be22d5cab1ab0235b7601b111b168d8e47a3a5e8c1b1406c606c78bb601be60ddb06dd01ba4201a4b0665822289e99c52c1133544b064901813c8144e54db2a8fa2a3814fc05420bd1a13b80f34d52a46bfa1b010ce80ceb069d835381aae06bc034a01ab80d620c864643a18c80c4c0c4f2aa783e3912168fff02bf02c7860448609030a15550aabc091b55f6a1264a9da88ce3409048644a3011a425de849842d021170110c05bc05bf5345836e24c110d8c0b870398066c8485a12190ae40c1b18128246d2a04861404a3011a425de8a5a02d02166016fc094e0577221e809b204e444c7954bd1b1406d00715822991734844a0b77a363c1b742c9f94b90dab037a0b931142e844a08e90fff0cd2235e919d60d87030c15481163c8c1b192911df9506b02287ff953541f1cbd2d1e33840340c2854eb07a3a1860185e0b1e18112d5990c1206d04368a36280d8c0db70397154103348864e46bd2313c196d28a61216848646bfa19d019ec0d3b06ab835bc0d78199306432321d0c1c86320313153b41236843e04a312ca009309b9545bd8cc682910c112597c29789d589c8a46c7829281b1c36284368236991b1406c906db81ba01bb40df70b3019198355235590ce80cee06bf835eccd2415f80c28090b424331c8437721b872a55a35fd0d808674067581a701a760d4e06ab81af00d5c06b1181283219190e891b43190319c189e0946023484bbd372a859802d022df836a88b9a429222de8183604984577236dd10f4532a121699a4435e235e90ce80ceb06ad81ab0604a091b44a3011a40b44863206338fa4cdcad3c8ca9268fff076b03e591f3607c66a0d5349aa47a3b781f6c541aa8390fff2a42a1dc11dce076c474f3521c9c161d7a0b64086aa4970fff2a4001f501f4cd41a9ddd0b9e4324b382ca8e086060607018200b523acf1d7021af10d7c8674067781ac81a3d3deaa8ca8bff02d4951aca4ab4cde0b640f06077b92c481d3ecf08a66b0fff07df01f001dfe8bff279f22d3c759e3ae0658901af11af486be43ad219d019d60cef025a021a80d640d16068f151290a280a2b03db2c6847af51d9c1ffe5343251c826ad1354a901166703d391e76897a04c783d790f6c8a4a2a1c0261d105f50d2173e05e1259321092a14c10051ffe0f3b5f4914935105c8d8f0224811c0158e0d9a10bf04014324a29787d241c8a6926a20b91b1e046406f38391c09f88cbb18bf07dc29a607d2847702898a8288e8b078f01f6a6bcc302c0800d40e44b702ffc16af2b961ffe540b07474f2c85ff9382d0800890b4437010e00e7c074003a603a19942e858c0399225ac16ae455729ee26d0575c086bc46bd219d019d60d2a069b01ac81afe0d2f29f1229aca7c88460062b0130068f685d94dab2235c132eac8a13bc536835d153e00c0d9ae882300315868f6cb1c8b2b53b21d7021af11af48d7b433a033ac19dc0d2a069b01ac80d700d7f034901a78a76853c11780a13c8a77a09de073d2235c0c6c442c67be12c81558c60b513b60e7667c194a7a9dd856b473b4192538a40a5e0806872290a4c4b1f846d0a6b0537d38c9811adbb00d888d8e473b236281b1e09db06f98395c201a3ae0435e235e90d7c86740675833bc1a540d360359034bc1a3c09aa44c794d9c0e7889de29c9039e914bc19299d6308d7031b0606d14d6281a0b5c4a34a4973ae0435e235e91af686be433a033ac19dc0cef0695034d80d640d7f0349034bc1b0e0d56068f14d481cec89db176c04034a6c4b02344d521b111b140df329b381cf113bc535702a4229781cf488d7206d0460062b0d1ed58ec89fe36ad2f01427902778a6ae1c8a4e69a2978195e0e7a4327218da59042928963e07394df4a25f84db43ffc261e94a7430c030ec5fb62c7a1d16076e07bf533c82a481d081dac07d0a67f0b9a4837528582d4d33d82d91492da4b6ae129f4485b21df54a30a6730fff076f1495c3eccecb1d704297a7a553e8a84bc3a5a93fc33780a2404ec25180eb810d788d7a46bda1af90ce80ceb0677033bc1a5406b206bf819f81a5e06ac06c3835581a3c53184be3a60a5317086182522219288efc3ffca554100d296c215c8a618530e458f34bf80c303bca317052fe1de53023456b928e4599c290103622d6d50ef0877a622583bcd1b140a5f052519df87ff906a51b1e0d8e037b067110da286c606eb94ba41de6857e058f0c3bc6044877843048221c14944a3a44bd102182790d21838928778429f01504145e888704fd06d58089836f842f08184037d2ca3a44bd190d83bf34ad9089829010779b4b356046ca39166701de18896bdd60c92c74e436821b451b1406c606db81c100e100dbf02b886fe4195c8caf029314af1599d112e090c99ae0dff012616ece887f2f210ef248efb0b308e769bd3062782dbc148e106a42aa0ad8109825f8a0e548e57472d236281b1e0d960368036380dbc30239c614f2303ea03de80fa40e860757a25ac8e3c8b2705a794a519e461ef209d84f2307bd03e9c1d0c5281447703abd12d60b3b063f016d1144c0e1e583537d0824321b701b7e104d6b4b16f5066f4f0a8200a3ffc0828082a021b01cd01cfc0e8f43a503a68a4ce8b4f279183a1d0b640e6b466f0289875c099aa2518035f90cf20d079e7104ec292f03a1da4968cde02890399910d44e0b1cd7476c1ccd074e44b5cce086c72363c1caf3e0a0b63425e1dfc85b2a12f524b4783221a875d43ffc1f760fbe03ec949047d341b481b7464620c928fff2920a32ac1d36077607df23ae90b2c096b94290fff2853948d50a300e7b073f03b380f1007b907bfb3c9d12d63aaa1ffe522a45d702ebc1d2e0e9a077583e280fbccf2744b5875c87ff9487d175605d603a401d281dcc0f8607dd33c9d12d63ada19bc515f027601005090c8fff28de2209c086c043a043b021dc08780496039a039bc0e820e8f420701044123e049228fa2143015144f2c0735a28ac0a280e664453a1b410da286d246c501b181b1e0dab038401b500db24b3002334e0fa7d2839ad12d451ed47332229d6cd0f7321ccc88a75b3401b410da286d246d3236280d8c0d8f0364836ac0da80dca06eb837981bf60712071f81b641c0c0df7071782429090885ce45cdb472108cccf5a14888152146da51c904fb2282d669cc4b05cf42e7915bc856e45a58156908cccf5a1488811d917b60548450589f687ff945b0a36c0edf03b801e42888c1005090cd178422b01168116c08b7049501d800ed4091e28d493e8c76dc15c866fe51a04545840350e548d8a06d793e967a7c3a790a240bff28c3135e40c92875e651f2615d0db086d945b701b181b1e05a906f301c480da430185d702a4449e440cbe0763227dc6a021d9296fa075e4241228ac0db2876446c781b48603085a92791032bc75c0b4fb1d8d4f2828b7945c0a2e6c72c0ea14f2768b091cc03ab425ae85341d980f120f76a12f040047ff8102408140e67039f03a399e50516244b5d0a0a8b031c8685351cc2853410011ffe04ea02a302a3814fc054202a21450d0812040a021b0399c1d1c982d68532276c1cec8c7e028902ffca2904cca0e890c1b0617816a469ea50f237d30401424322e791ffe5119422b022d80928092a03b001da80ee0881e048f031f80a240bff074f2276c09dc0ec643b1344690ae4504603af328f92c5c86d8436ca1b690d8c0d8f0364836781bf606d2070381118114c8b0f51534cca1db7040068589445112dc096f9e530fff288783a3c0f8007caa13904014243343bd08740876024b01d04123e50f007452399913b604ee0453239dd0e7486d146d321b180d92071207178144817fe05ce42df216a4195e139d42aa025f97b1cf73473341001a12e854a02a603dd8a1d04d721f1d05720200a242d173c97a368532138809dc079a460d91cd460a0454545ff90a141b1e077c42890372c1bce0e06071b114f1a17405a92583266a8185e34f50327235fd0d80867406758355c0d7830250643a246d0c4c12ef422e013f10bd24bad442304c68901a30bc0d088686433a019e41b0c06c21929064e820023ffc102c0817039a01d989e4e3b7e1ffe0f7f42cb0eaa82c9509d83a801d580e64074e03ae03ada84bc1d380eb80732a12f0fff51490512066f03ffc0eb48bff9e810401424321925a0ba8b6a05b5816d80922092703e9341800b244f804715a1c591c5c8e2f46c501b181b1e06c90362036ac0e100d9e036c8369819bc506142b901d6512d6051205ff93cb01dfcd06842a201450115688aa4e63011190840044a041f1328a707c1005121484846513020b908c8479c0f5d4d680fad505e42cb0759a68f4f808243219259f4e851c051d028ec0a3c0490049301944194e0f7a67d721630a09a4d650f7d05720755a25aca08a0ef742888337a6bcd3cde7c7421a8a07a850c028a028ac1ece8f57466f4d7ca80522a3813b604ee07a321e6517fe05122817024290db086d943630363c0e253ea608b8501e423203d5d18ac3432469721a610d3286740677033bc0d640d7f0693035ba12b41005a02087014381238191b1406c606c781b101b3c06d20417211180894229a9f548d8f06c701b640dfc2938090904015e28233989f8a4fe446c781b481c4c0e2e0455a22a908944fed041721b111b140da706d781bc81bf40701039102429173c85be02333348197ec8b0f6c790401441f01080121486da43648381c15b48b0f9f5f040146c7036b80db20dcf06f5838181c6c0e4b229e2242909089912436821b451b1406c6038201c200e40071202b893f1c617a082e4211016f8311c4ca297ad0b9e461d35da85cf31d39663e86d04368a1b491b4c8c3606c501b181b1e06c9036201c640e240e060717914f10bc085e8056d22c380b7d348219bc0c7e05ff81449a17438981c5c05be0b9d0cde27d22144679653c22793c31fa6aa41005173c8fff054d02a6c1eee07c907cb210400f8c8cde27c783be912d42d31075733c9510d40a8e2d7905119af345f60b708f2f51a348d1b4617819d019d6064e435901a48148d3aae201a059260a104864324a2da816d7348211ae06362135176716670a404135689aa47a7a3db90f60897a04c793da814bc079e44ed02928215426fa946c10021ffe073803b083c581e3e079143ca03cb89e4c8bff0289033789e460f1b42d94f2a8243219250da28da6436301b240e240e2f02e7232f8127e16fa08028486422d022d8120e1d7a090c864942a42292c14940526024c226bc195c889b3909057e0a304ea587ff8a2901ffe075a4435015fa752c480e795c29bc2406895f169c85d48bb9c100108144f231d0d0400440b93c8c76bc2ffe705c2d5d7ecd382c777c2ffe679415ca6b942ffe511c2ffe5d1c1f195a6311c20acd3c8208980b2711550400463f0337817fc23b2278c21d71543908129e2a8eb6550dc204a78813c498ed81d661ffe4f0a8edb08ee251501d380e640eaa02764ea6a77733c1912d6096a1d3f4f0442d64a20827613bfc9dfa8b561f468e9e873322d59f46d28649dea4ef847552a269f46d3bd194dc8b4f9de105a995554ef045a7ca4885bf8236c2d15287d0b59288a1d0c0efb43ea01db01e3607c607d583de81d0e07bc04b503abd09d84ed145470276c09dc0f4a479ba14480b520fff238f32c4875c0b0ef5e18a35ed0ae4ad629d784eca4806a395d1b1e0d8e16e8c721a761814489d8a8b4f0593cebaa38f32c4a5204143014560f5a42d48d4b965f24b12947f058c02d4ceb897902bbd22c951c790a244a404806a395d5de8b2be96021e6a1b7406e90377037d82cc0d49616546fb614f48a5b0327230682fc841aa8e7529820acc4e9b274f335c89446896a2705877e87ff83eb918fd38160ae40b3b271512cf81ffe4e5842a202a280a7c054103ad3382c1ffe0eff428a028ac0f6c8f5e431b139790da086d14369236280d8c0d8f06e701ba01bb40704038401c641bae0e0602b8914f19ce80f4e5a1e4e6e85cf211309450474842f0217a23a64100108028fff02710132009b0472423928269d12f4097b04bf83ced103484de42122e7f87ff91d381e9c84c804d531c92392c3ffc9c00075a47ff9382c1dfec772271ca1b410da48d8a06c7836dc0db205a91d7027c249b263acf035e235e90f6c8f5e433a033ac821c0d3606ad81ac00d6406b6697304014455222ad9c60844a06dba20b91b14083e6a4904014243222a9115688970225168f83622362d1b1c8d8a03630363c0da00daf036b13879151e332f9c014a23270721510090c8fff270583bfd0a28075a4455222ad2c6a889702250127808ec120a1ffe4e0b2705075aa6c6cdfb87ff83bfd0908890a63b9480782b91361017fe476726f8212b81ffe4dfb077fa12d03ad42d5c8b1045571d678321d190cb0134633831a81a34867435b70fff26d99379c1dfe8b5722ab8dbb011ec88d66f774db4024222429119c045c07ff81d699b26480707af335e132248d8f03682d0b91c0c0d8a06db816a418ac1f090cd50eb8181f82a1003db21af11af48d7b431b019d019d60cee069b01ac81a5e06ac06af8361c0d3c0d5622e302c79975ab4da054f0269d09f08b3a4d92014805bb43ffe6d743ffc9b1a0eff66ccb36a11b5e86d946c50363c0d884d780eb50fff0242224290eb4c80726bc264491b1e06d046c5036dc0b521f09207e1109c3db43ffc1ebc875a66c9a36bd2044c3420908890a42320231c900e1cc38ec9120345ab81a110ce806bc0643a321918ce0c6a340304ec07ff935e41dfe8514051581ed91ebc8bff2213a16a608742ffe5bec1b481b7404014243222a9618ca3069ade4d6247bb4d6883c483c789aa88ce626a9b289d15151cb6090ccd624497831f819bc0bff99d14d4726aaa2a28665e8d8f06c7038181c6c0e4f15580c15d0bf40cde9a894d53066f4d458243219258b548b6a02e7238ad1c5c8d8a06c781b100e320e066c6b0cda067302ffc090c8649668d22da816d605b6074581db81dbc0f1e078f83df80f9007c903ed03edc0ca00ca62690238ad0e2ccd1e06c501b180d8807080390038381c7e04ec028912df41dfc896a03acaf5d9e84c2e5d151e2e5a1c568d8a03620c08c3acd33e50a9205d8073f81da00ed4078c03dc83dd81f2e07ce2686b2d1c3ab533e860ce309e46c7836a80db20e060276014489a0287565a7d4b5c83be22d680eaccb5c4bd1a66a82406569612d61d5a0800cce844b7025bc0f1007920795013b00a2409a7468d234790ce80cef06bf81af80b5266921216ccd7428c014640a340e7b076583b3a66fc2d6a38f5337499983bda144c4a234257013b014f48b5a63114ccb43a001da41dac0f7707cd03e7c99980efa4513013b25bec25aa511c1448996c8e9703ba03bac1f14289d435e21af91afc86740677819e419ce0684068f0341c9446896a03c1213b1884c12190c92cba7428e028e81476051e039f01d981d9e0f1607c301240124c065106539329112d63aae09d84c9e1d5705c102b102e5d60ee2b6a9932886a19d6a2d5c0afd2d2e08028b9e662422a380a8804ee04ed83d1996fa0ef7662e931c498ee8d8a036201bd00e32082e582bb31f80bc08aab056d210b810bc050802d4cc7985cf22fac0be805a902848d13452ea3d9e1b4e0daf037201bc80e444bfa12150b9e42ab0110415bc8ada65d6a2f3898ca8d8a037901c8897ed31420e324c62261308a688cda3839161e06c6038b0b9b8380a1c091c0e8d8a036301b240d8806d4036d024290908cc4f423211e707abc100508cc882e4279011c01ece85a952eb4c09454592df41dee8514051583d9d1eaecbb30200a2e79983c0ade456d32eb5179c4c2a46c501b401b4e0daf07158a30511548b9b42208216808cc048245a5a709836212879088228c14368a36990d8c06c90707038bc0af88b071737040145cf215581556323246c501b101bb4071904172178160ae842402f702fac17ce26bc02d482738821c34401e8d4c0725be8ef7a5f9236280da00da706d781b900de40701039107ac45182890a42208119997ec8aab062fbc3e85cf22b79975ac6fa38e904014362036ac1b9c0dda037a01c640e484bd4041721558088228c14368a1b490d8c0d8f070701b641c0c04844c4702b693126057c42b101610663e063c1b52047685cf210909774305765df02b69155605e042f702fac0be80be704e7014240b520f4647b3b043829d284c814baa25fcd394100510b4042e089c08aa87032381d1b1e06c9036901b687cd212120e028e0646c50363c0d8806d279a90b9e461d0623815bc85e04dcd8c06827612e851cdc07612511a25ac3a8c1005090c864965ac12dd908ac045a045b0399c1dcc0e9e44b592df40ebc848246d7a1b651b140d8f039501b4821668b6e05bb832b90b520cc71d7021af10ce80d7f032732df80ec484ee3d630a462d950b5a22ab8eb3c0800c3ba1b1392d1840d52d7c944684ae0547829fc1514096b04b50ccbd1b1e0deb071b0302c0e9c0e9f649682d681d4cc5571d678c04d821c46960ea90748250ba16a65ad4f4b4201b10d61ffe057e89714b55473392d1c39952d491dcc4b471d6d057e25a4a11581d3c886a03af22d68759e361c855b4b4703a74b3e84b5b3a6a2a7a257c12bc12035ad081a11254a067423a704006511a12b812d6096a074fa2d686c4e45571d67823d911ee881a422f35a182e0b63a8243229e960428a5a024c85b216b56126214944b110f3506bc435f219d019de0d17068f2ca1846baca0851f0292856461ce611ae6d5a189e0c8746bd233ac0cfc06ac0da6a16690b72118a0b18d0ae090c8649451f0292c0a4c049846572251817140b9a45b719b483d621181498cc1203da415000ce12b8608008fff02b312a950c944ad9425b025b81e2e0f1e03c823c980ea0cae342c6016380f1c9021468d219d0294e0f0a422612b957ccebdee5b3422218cc7c3bb9144c67c60a24196d600d06494362236391b140d8f06f98395c201a64a208008fff2556a15240a940a96073f81da00f1807c803e521f30080287566510a16300b1c0f8e654781df1144c4a8142b42dbb00d48965b07a3a33bc876686be02a002a2c201ab66846432395d110c04410319018d01b1e07b446c70f9c041743ffc8ebacaa6650baef590b183e740e654a6e94910fff255023c980f984a221f77040047ff929f50a92054a054b01da00f1807c803e5217509518858c03ab216381f1cca886545af99d6a5eb746948d291e0b1c0f8e5ef73e6783be22898604e8b1b02b42dbb060b41a8a7a5a3c6723908df40ccb4100194e8064e46bfa19d01a3406bc252b225b8810c3068148c04006536a25b812de665684081d3a840807320627929590d788d7a433a033ac0d6406b606c38c94894bf295681e83a7e20d4855204bf05e68324a395c0e620cae45c3814c0ea341449d7041af11af48674067581a4019ee069206c3826b81974b571026e216e421f41449dddc727020041a892d3a351e1ffe064e460d0c94858f4f99de1b4f99c3e8c1005090c845a0485075e827704e18200240851354897e025f2abc84b586819811c152131d4139a19ce8678433a019e40d780d6a55410bfe942b117e0b3540f8173d332f613d04014216010b82c4416a638f4fa3475bc144950d4fa34755c2d5a38f41005105cbcd4456385aec36942d587d1a3aea0e900e975e3d0b5b83510b9e4324a30fc188e062406250312c0ca8074c077503cac0f880f9e07df82ed817740c9f0329127fc1f568bfe8ed9048642b3121981e0cc934446702ffc93c287014703236281b1e0dab06db838680da40e2e24f5123b109308a8e311f040142432123892ea842c1f34a2299151c04a00b9d048664cf12731091c49d724e8040b51b1e0dae038749758200a206c93a0102d46c7836380dfd221e09d409db03d4a289a496c12191874494a64dda12a412ac0b9b4717238bd1b1e06c9038f0393c1b4c08aa42a20323860341005090c849846dba1b711b748d8a03630363c0d9c06d00388838ac0dac0d8e05cda17399344881b0217010b07cd28ada4453213ba4974100508e8882e45a5c8688243233680a800a8b054703398144c497b46c501b401bf40e2b0455222ad7cd204a924c4012610db886c6036b0386e4bac1005090c84a0043f82218172e882e46c5a15680d8c0ada436b02d2c23a41b101b5606f4070d125c092e830a808e90401442d81424615023aa0800890b424322518091c04a904ab022a90da286d246d321b181b1e06c9038901c781c5e0b9764a7a109011cc07b845ab862d98b4606bc433a0339c0d08081a49018246d117411e608028c3a04172301890ce2b7a08028486456f215b9085c493c46c5038ac1736895605a58126108e893670db90401424321b101b6e082e424c321e008404526925484ea04ed81ea50a220bff925b057a088d0c7e066f02d5db7641219920c86c446c5a36391b1406c606c781b400de40dfa0380837a8205a88ab466d01500150e0a8b028501ee13ac61635443f81108110c049e079fa1f6113ee09d702ad01ec916b40ade42fd35238200b228919b40540054382a2c19cc0a26246d123b091f2082e4e7a168d896c873d0080288aa4455a108015b492cb4ddc82c3c1b140b97438885be824321c050e048e0646c501b181b1e0db7038901b481c5c04984455222ad6e8884ac0220816f85cbd235d1c0c8d8f7cef04016467820b9320e86d246c781c781874d91e105e087f0455a1b410da28da646c501b180d9206f406eb837981c7e0e2f028501ee191760b5a05ff9168e45b416f00aac16cc45cba2c1c56d41001187407d84309122a413ee07b26207011806a46881a453b8235823cc1005084208ca027081ec91e7e89d76a4704864816a363c1bce06fe070301c7890e83e72066f0289817fe0b57243d27380910e887f0455a36990d920e2f02e72128413ee07b2462b0d4b4643c1005105cc8800455222ad10b408863ee10da64364838bc0b9c85bc02ad1466861d121dd39d8121a115488ab460347da828602ffc0b5404ec1b228ad51144e07b2607e110388aae19aa68050ada42ab05be8200a30e890908544054581450145c102d46c7836381b5c06d9070301c78180c0ade42b732148090484223cf304014243210b8105c84200455a36990d920e2f21158b9b87ff91f5919b40a8e067311f818fd4090a422e1201c3224c7fe436821b450da48da646c501b181b1e06c906db837ec0e240e060f84838bc60b007b843d92287818ac05a9031b019050d788d7a46bda19d019d60cee0342034bc1a7e06ac06ab1205d118c293842b91bee8485a12190930c76444a302558105e091b45cba148016dc05be427c22ce90ae40bcb155504864362236391b140d8f0368036e81154c6e911571912436821b491b140d8f06db87c2460b007b843d92287818ac05a9031b019050d78867403590715409d8d0ba090c8daf436ca36281b1e06d20455222ad7cd204a92d27048446d7a1b651b140d8f03623e778200a2b790adc84206187477a0647033788fa20bff8f9b06d946c7840b513b71e62090c8c3a0242224298f4047aa23d991edd1b140704038401c800ae247bb430e2276c39c02bab3b370401424327cf0617a7b420da00dfa038091dad49c436dd1b140dfa038081c441c56293842e7223182df430e88f468db746c501c041c760c066605479b42750144a3cf41b1120fec2f260b007b242d4b44d82432f19c39c07396090c8c3a06d7a1b650db48d8a06c781b241b6e0704039001b481c5c0e07071f01870173685ce460302b790adcc77f42de015e8227812620ae21f3c056385a4c161e229a090c8e4f4394a75091b1e0d960717036d8e7dc3ffc1d1c0edf02890337a3b3c1d690b510812080284864463020f88a543ffc8eb847601e9d0401424321b101b6eb1520b523ae05d67bb2ca102075a87ff827681e76840042d48eb81759e06be467783478135684be04bf0ec3c40d4113028c022aa15b4988e056382c38e8341005173cae4c42c422fb8158e442a04d301781105c98931b6d226297b64183239342d6c74fc34690ce806b2060585d9a2a2ac1401b1e0e06071b44238f592363c1b1d1c821b1ec1e2595e1eb248068363c60a00e06888d0b6f235313101a3504c0031504614d3942a3977f4381838c9111a8c4e8cda02a002a1c15160a8e0806a33980e548e56472ba39691b1406c606c7836580da00daf06df01c041c7606e206f5036381c6c06de2343a16308dfe8eae610245b9a37da3afc0e9cc660595f04ec8df3465b173d0486637421e280f2c0751610203c6d6c600f0b6326022ad11548512232525a590908849e39c746b9637111b7d0eb8c20418118faa875b3081060463e9e8da4c20418118b7440f780efb42890d8c9759e455721dd110b48d3a3dae08028eaa235d83a7d57080eaf551521448759e40fd0753b1b00105c883b020e01190201892b92c9b04014243210a4085445af120d08ee051346a4a3440b2bc1d540eb62359a23ba353c3a7d3e12305803aa23a9d1434410e0c5b310380d788674035932db85130b2bc1d543acf22ab8dbb087740ea6621681d518d2c92034342260010ce80d1a035e45be85cf3162011ecb01346432321d119c0d1a4319019d0142e8d7f04cf8a701fb5cb2bc3ae519c10c400621064d81dd00f2c0f9f063fa1af10ce8068403ae308100a240faa5811918dc0b2c1c5203c121ea1240609d68b1104004485b1975115c08af022c0116409180ebf03b481dc4100e0406048781228593c874e61020c08c76bc302c09d9196a179e317e8c6646554757308105a6316e68c928751610203c6d0b2c36300785a62e00a24c30610d405121b760eefa31fb191160462b84231a0e9fa3212144979dc3abd5ba246341df7463644770c1608c72c204231bc62e8753a1441a1741659a1fd18d0595e3a7e144d16ba0f1407ba0755308106c621ef21e360efb4f848c1601ed68f5a450d342ea29d1166911dc075c22eb83ab80ea245a40276118251d6c0eaa03a7118281d5ec60b453b05b895a940d7f433a034680d4409ab4f7a815a90ad28bcb8b3305125e733050570945f74286028b814560eb6075501d381d4e8cde11442eb3c65f20758607e8c2791d5e8d8f070331f8875545f4869db0b4034f517bc1d6c0eaf57800c41977fc3ad88bd08a1b050f819250ea8b4f91d4f04004485b1785115c08af022c011662d45177c5fae1d62613c8d8f036c8bce52dc4c5b11a1b0c16c3aa416308a8a8d8f06c7013b01d54074e075701d441d6c45ca0757a1449dee4ae105e000cde028934f482f081765132e09a74282278f9187604f48a8509aa4643a3219179405f20bb3040145cf230e815340a9b05db82eec6c661f1a1afeacdf0d8308c72d0f3acf0cb69155c608ed00a60ecab705551080702030243c0914b27a1d6d167a1a0e867906bf032198afa321e0b2405900757ad8083ac43aaa2cb417655f428be620f7074e8b270a2622ab84798289458986fb038b821668b9b424321925602e910e466b996f83ae4580835e21af91afc86740677819e419ce0d1e61bf0eb6074fa13b22be431acd86431f88af28cde6c4f0400466f0dbb0759e081a62ab915a1240686844685a1a190ce80cee033c81af01ace06c234bb090b447ba23d9119e046a1809ad6851a34868e468f224d80ce80cee0677834e80d3c06be334306804683a6d280ce8067906bf0321d24de6b6e121688f7447b21178119e091b4342219d00d7813d337c3048646dd038b969ec242d0a680a5702960246d3e60193a15bcc42a0add040145cf3081089308416025d025d812ee04bc075f81e281e4e0796040f810480bb805de078da16580a2404ec225a83bbd10d444d7154107ac938c80d8f06d5036b81bce0e4f228583c2d8a1844a24b4b275cd14f60531052f0113039c004764ce4b01f829f44af82711140d0a280a2b0787a3c3919bc40fc7f0f16964eb9a7380119c04664279113d189d086b246b3a19d019dc06bc036085b89d70412190c9287844e5e815213a0a18a104fb226f90930865e0ae118558b76012191e1cc4de0787a23782d5804984c7b8828a266c2958099017ae433a0346834e4897e20d5054202a20276c09dc0f0b43c2231f819bc44cd625b0d77861d015f860288d8f06f381bf81c0c071e060302b79897886b2433a01af0190ea9f703133c3f87ff8b5310ab48572058f23559233eeb8211dc364522562276c1e16b63b6cf9044c0273262c0455431f8759e36ec21dd03c2d885a0f0f452f1126c0898d9aa5504054842260cc7d186e2d1c0e5888aa8da0a289c88643c3a1216c48e424601da40ee20774076ba16580a2404ec78c3040145cf308d088b08a9a054d815380f740f9a020802edc17762d3103e3311c01df48511061d013b06c8a4472180a2363c1c0c071e02b6230196ccb11c613b636ed0f490486443502b692d7887014381238191c0e85440277036280d8c0d8f0364836dc0e540d9e0369038b8216686da05cda2429127e5baa8820850c02a2110710b2d114a08c086aa85e61eb24e320363c1b1c0e06221ac446a22401de9144e3bce0a280a2b0f550401424321925607a9d9b42e202e1c195c8b7a024c236dd1b1406ce0368022ad11549cc664ab04015e42b08edaecc100181f8097f02600aaf04d550439667462d90c6caa0e08028b9e45632b1984d5226ad132c09974d79040145cf2d8d955500ac605638ae6056f41ef01f4e0cde027601001759e4314077da145014560f6b605b8f5a8289013b2206419d92108f69a8634c3a761d401ef01f4e43b207a52276c8804b645846b42354200251805fca301442260363c1b9e0deb21e710ee887cc8d1a468f219d019de068406830480c11ec88f74467106d01ed6846802350aa1d1174206a080289aa56670263c1ed68a5e20da2d96108540d8a0417236dc0dc20dda03950397c6db484400274afac908a88c37168c072c5f5cc242d19ce86764bdb219d019dc08ce0340034681a760d0b20da026a924060f6b4280023dd08d00a7a449b2a8783592359d0ce80cee0340034681a16d00a78aaf69e876036ed846b16e246bfa1b050ce80cee068d019d81ace5d9e0b2cabd286ba8cdb0337014e08742c32d0f79435e0327235fd0d848674033c81a000d0c43932197a276c601a14601f4133ae827110cb4090c86495b2283bed28c030144f318b3047d048d8f02a1013b80db2070007278f3241e6e890a424221f4508b843300467012611b6e86dc46dda1b791b1406c60364836580e220e2b038481c841c160e5a02e722e6d0ae216a242df22df86c2a0cbe15142c2f44e8c088e05658589a1968fa7a195a150813b604ee060590cf50b18433e2197ac0ac60288d8f036c90d386dda3bee090c86495e648242959824330024c236dd1b1407110715817390b7c8caf065f090b48584c0ac3de4242d86628519051b81224122e0c97064d01e890f30c2d20b57314fa197432f9a3e8486a1968f4aa19621659815cc35079bcc0340f780fa72193106a877dc121928c01d9b42e202e1c2d7036bf5697812616dda20a216510f4aa17a81ef01f4e0cde059390c4d11dcdcfe1df6c30003e8ac19c613cadd106c78b1a50a8409db0277045cd1e948f374220840c81ed6c10e1a20a97597f28b74475c086bc46bd219d019d606b206bf81ad877cebc820b2c42f257f2b023a166a1f0419bc42e703d12276c8358044c1b6e0c0a856a90a360afc2fe5180a2363c0dfc0e06216a10b5c08028b9e4b16841a976d8882f041722b1d454c3ffc0ae40b1e62c706aa61680d56835d235dd0ce80cee0673b430866f42cb830611df860583ffc759e429902bf0bf946028b61c06c7836a80db20e06215690ac4851a877e5e232150862048b1e46ab233b81af60c8743148313c9cecbbfd14fc09db214fc28587ff90698135689aa615282c78187c8bc75dc506aa46ab219d019dc06840341340298338c2791b1e0daa036c83819a1f415c884ccc28721492bbfd14fc09db850b428d4200218a46c4e3b1010350ef24be3811303868b03d4e3308aa831486f05d70410050c92afe5180a2798c59820d8f036c8373c0dfc0e060725812111214b462149c2d201103608c60211020f83e12988e181e236dd09a40d8a0cf121c440c788c9e0b7d0c87435e21af91afc86740677819e40d0806b206bf834781a0e340221262276c2ecf093a18360c2f08352193956c4897e0523015d04dd43bc95fcad3ce090cb02a0e320766d607a8b8702e20f475195e0b7a0327212611b6e8d8a061781b402d723bca0b78057a0220845e061882b6a3394193a5fcc3bee0c400621064d83e7c1f548596210b2143009d908a612ac0b4b08ed0400466f031fd0d7886be46bf219d019de0679067381a101a3c0d071a0101e091456051403d8b069c7b7c13b083e02ef1066f031fd0a2406bc435f235f90ce80cef033c8339c0d080d1e06838d00860181e0a1ffe056620d4230fc0c400621064d83a5c1d340774077581e581f140f9f07db81f800fbc896b20f1a13a809dc17a5479f2100119bc0512063fa1af10d7c867406778339c1a3c5d0a0a2404ec20dfa33681516100d43952395d1b140d8f0643a36bc1b1c06bc435f235f90ce80cef033c8339c0d080d1e03520341c838a41c81a01078296e88cd7d0b18a4320b9437d203c12b7447a4a41b51f5f0cde0643a1af919de06a41be901e09836a0faf4595be6782c727cf8226029782efe36584f3fa36280c742d1e25970b2b1833b28e8593be8285959bed8605c1a1a05a89ab835d235dd0ce80cee0673b64a87ff8fa341f760fbe074703a3c1dbe077003c883dfc0f800f9603ec813b0831a89db027703d391e76851279a5040147ff8fe9881680cde20609058d095c0a7f0543012d07d2c8eff46dba1b711b748dbb4513036280d8c0d8f03648eb3c0da00ddb06c701ba86a7c36021b7603d791f5c8f4e42c881130114e84410443820b9135e04e644cf41178324a3ffc82628a7b20a403bfd144c36021b7603eb91e9c85911e968d5990da08d8a03741052c1ebc85260525032b9135e0c37663f352d0643a4a39e2a43ffc82860f5e42880eb3e07ec3ffc0a4c0a4a052583ced827207b6450f10438759eb6b21ffe360207d7212190c928512179da163200fc3ffc81e68540207b3029d0a243acf02c88dd346acc86d04369236281b1e06c40366036dc0de806d9207e83d7960b0c1176082a263c34c826aa1ffe07b66087040855998097a1d8d8b34d0c4c321e1a348d1e433a033bc0d7c0c874643231ac0c686b6e8204192f42390b678225011c0142e885f42d20b679ef3a3479358c8cef0314188b861b02fac274c3ffc1dfe8a266a9940f14513355d87ff83bfd1ffe360207d723ffc0a242f3b5d67816306acc86d04368a36280d8c0db70374036fc1bae40cd07a72136079a23b311d8d8321d190cbf6b0810a26a920de097a02650e8081e76888709bd048647ff866b839a68498444302dec777204a24643a231c45143d7a08008fff02860eb3c6a980eff4515814501ebc87b64d3884085601c26aa1ffe4033205721430145c3ea31dff0fff201a83bfd096840a65838300d01fff00b61ffe360207d7301e81e9cc09f02c89c8a8200a1219173c85310299016446acc844c0df6a71f439a686d04368a363c1b1406c606c7036680db20e3606db81c201b7e0e0e0397100e1093085b004430fbe016f605c602f02128911f408c608e0082e8271016446accbd03036821b457d728d8a0363014a81b6e06e8038c836fc1bae04d820338f3442dc50182090c864947ff8287c14360f5e5f6c07b68485a2e790c928fff1e690f3441e7688870270213790c22061004bd032b939a085e04c00026ad198e0530024c817b820a68d1a468da1a390c9c87b65f93219d019d60cee0264011b009480d36069781a780a089eaa2f61048642422a441b1a41445b75c1645e96c3ffc0a820a860543829ec805836021f5d04864324a3ffc802a8511050f8286c1dfe8f5e43db21498149605911ab32f40c0da08cae46c5036dc0dc20498444b82379f694fea10b223d2d07ff8d5990da086d14369236991b1406c606c781b240d880db70370837380dd00dda038c81c901cbe06d406eb838380db20df71ff10ffd01e9c844c1f59026bd91441219173c864947ff8138879a404d8079da221c149c0a4f024c232b9112e0b8b0c55a19b1234c5dde0800848647ff818c87f962910149907c2412148484424c23d790f6c846644670237c6878082f1fdd820691e9c84c9052b251485cf219251ffe05b01fdd83d3909b03cd2079da221c149c0a4f0657243c00c701cbe7771040145cf2192508983eb21b6d226bc17e404e842f0230dc195c863e433101984133c082e4dcc82abc57dc3ffc7d743bfe1ffe360207d72fb441e9c859102890fd981ffe3cd10b710dbb41dfe84b416e8a1b111b168d8e46c501b181b1e06f206f9837a87f003f864515814501ebc87b64d38813204d543ffc0a90bf821e690f3b84438293885343ffc150e0a8b1d678ecc476360c874643218984514063207af2fdac135689aa44bd0263c099004fc43db211f050bc34690ce806b20d2d06e9c2ecc3ffc0a540a7b029f029fc0a803cd10b710fbdc7eb636ed1dff048647ff8b7450d888d8b46c721b210d948d8a03630363c0d920d960368036f80de40706039101c981cb60dea037c0395c214c86f1071b81151091c049904470fcd0759e3b311d8d8321d45140f5e446388e8c25142e790c92bf0302f0217b87e4c0cae4533a2dec094488fe0463811f009e0a0620800890b47ff8331c0a60064e43db2132013548d1a468da1a390ce80ceb067701a100d200d270359060ad19ee0692035b01a781236b01102eca3068148c10154da6010f9083217ae431605e68324a3ffc7df00cae429801ed9099009aa468d2f3480ce860ae16f6db5a0802848647ff821e808380887044303ced7dc4add146c72363c1b740498452f87d6d0f6c8caf0264026a92950346a6da08424030b0e80813568c2f068da193919d60692202b0a5f029801261195c88860463a29185c5895b828903ffc089805911f64a12d01dfeb6456abb0fff1f5d03bfd5ba286c446c7236281b1e06d0037481151110e088604d78185166ccd915aa641b411b4c8d8a036481ca81bee30700a9104864324ac1c00a908a4e052781261195c8b8b061b8256d0cd884e94c8e0283ce84c3ffc1454051603db23d7959c2343c09018c204599c8d1e4677834197a34121912cc04b109310caf0c9d048646c7261251b1e048e3265096b05938f9d077ac36db076d03dec09d80cde02890d531dedc121916cc29100eb9a5a592068aa8146c7812a81b1c2b57093104864369036e8dbec15c80a24f9963a889ce6205b040142150f9b15bf65a2a0802842a042b0a178200a10b0896ceec060cef11e0800890b5ef621020086c091a0733839b80e7c0740074581d240e982f1e458d813b07ca60cde761108ee1f24ae7c10b9205c802a002a1c0ce006721e7ebdee8200a1219613cb0671a1b0363c1b5c06fe07278f89519b40540054382a3819cc06700339040357bdc872a472b2dbb01b1406c61e72239d90da006e202de02e3c08980498422a2256d0882042a105d35f85849038ad0e2c8e2f46c501b180d9206e803950397c1b7e0dd7071f836980c3c040142432f80078cebc55073b213603080b95a444f010a4112e082e424c210781074083b02de0f2180944bcd360db04014243229f80a84054404ed813b81cec97a14c202f220794c3c92422082218105c8498447312cb85470f40c806cf7907b508456076703379ef2c6f707636d4ba09d8eeee080284864415010e810ec043c024b024b80e680e7e074b03a6c081c04111b340f71509d409db0277039dd0e74bcd10b713dc6845321b411b4c8d8a036481ca81c5e665a759ef1ba0c928454436821b451b4c8d8a036301b241bfe07080395037ec1c1c0e2f1b06a2e7909d819964dfc82e1c1cee858842c52f34417dc16e20565a2d7c6aba39ae09d8f67a71c4d7e219ce8678433a019e40d780d6a0643a715898541005090c86495eb422da816d605b603b703c7c1efc07c907db01940194c3d6905cd238ad0e2c8e2f46c501b180d9206c4038401c801c1c0e3f06d30f5d87a12add1077f2f5e00f4c844c02c42115110ae582279a216e26ddb0b9e461d0276c09dc3d6e057ba2be917ac309a08028c3a02208227c6c3020ba19b4eeee0802890b42432f4c90a300a37076581e280f7407c203e20f4f57a700ef65ea1233680a800a8e0806a1ca91cac8e57472d2ea951b1406c606c783658089806d00371036380dbc0454422082218105c911509313ac11afc23378754a89db78ab3d3744ed833787a703aa51ded08ee758d3c671e8184034332cbac1758d3c81466d02a380ce006727a3504864395239692c208d8a06cb01b400dbcd7420e548e5a4b08236281b2c06d006d781b797b5c19251e0c0781195d06495ddda3afc0ecc076903b903ba8195c872a472ba36281b1e06d006c70d5995ba236ea1d770e2b4717a36280d9206c406d33cd48395239691b140d96036801b79e2441005090c8649465721ca91cac8e5a46c501b181b2c0dbe037101b7879d436d04225010a86cd0895b244f040142432110410743668425110118200a12190c92b43606572420d0e5485c406c5012611b7c08861b34212890894083a6da13ad10803054179113cc246bfa1b050ce80cee068d01a881ace36092349048658338d0d822e6add104430b30424c4f2d076d83cb9433a03468135489ab483781329d014100119ce081a5da62154883542a98097c09ab468d2346d1a3e86740675819e40d6406b606a50eb702e3615a208028649422881140792c306945bb816f058d60cae4965a472008541e7f431c818e8475c1005173c841e145905598200a1219114c8897022501261105c85bc025121089836c41dc22fa42c2149c137a115696116bb3089702e205888200a2e7918fc0cde1d678f14478a63c6f1e3522a6c0a9c076907cd81f40104c0efa4b57a276db0cceb05dde4ecc476360c865e1e8c879e3123afc6a983bbe1c568e2f46c501b241b4cdd22777484004485a22b8115e0458022c81dc81dd4080702030243c0914b1120898e23e0c506fa60ecc354c1def08ee77b52f4e5e26237cd2044b7465e9c8df346fb2bdcc6fbc4d982434b744090cb03d5ab32766d0b7806d042e2111084fb0f0e826309f686350319c0bb29adb5db6219d0097c4ce678583c31474581f496c041f5a77be0efb47bd01f5016bef0a61cce076c5b010edb9def83a181dae0fab078d81f180fa28cde1d678eb810d788d7a435f219d019d60cef0359035fc0d6c0d1e1df38f0115ba2848006c5a36391354976603630363c131e0f4a46ed81ba408982f7a030a09cf8ddc8b2bc0802864944d5a26a92ecc0f4a4226022a90da08d8a06ff81c100e1005710dfc832b977d83b1205cd2ddb116f4081b77a904c0166603d691ed68a2b6db909db027703d291e6e8c1b08352ad811796eb7277ac3602076d03379dddc337877783bd61b0103b69dddcbc790b1c1d12080284864324a30e839589635064f020b9089408aa4368236280d980db7038201c200e40049842b88171008dc058a48e00ddb8c55c15c9da54eb3c75c0bb3f763704864368273411b140a7b06db8dd10315612620802848645cf2192576ca35664ddc8b2bc0da086d146d3236280d8c06c9036201b301b6e06e806f7837fc0e100719072f8365c1b7e0dd706f7038380e5c0df71c270edfc1734bada05c3817100bc08cae424c214a0110c3b54447d023fc118c1ba202a4220b9326c299e090c8b9e4324a2e3816ee05bc1c45032b9093084d8053304b2d239018ab423f023e80bc084411d8a0548820021ac91ad48674033c834680cf04686090cadd1447f023ec0d888d8e46c50363c0da00dbe0715836e81cae3b52444b82278093085bc1b3f84a282432192508a88886024c27304b45441bd0abc50060800890b5d678bced16363b081d93aecfd115c045902a92b758200215480c520c87435e21af90ce80cef0359034780d48360904d525e042b44b53919dc06c108ea8321d0d7886be433a033bc0d645da20800890b5d8e222bc08b23ae0435e219d01ab606b215f005d99d70210010d7886be5d87819d019de3610103511a60b3205298324a2e1d078ceb810d7886be433a033bc0d640d1e1b3585d982002242d1ffe0408040301220122c3ae0435e235e91af686be433a033ac19dc0cef035901ae00cfc06ac06af81a240d3c0d1e0258026ad1354baeb02f805d987ff82e7c0aa4062902600118816748b76432501970273c1866190e8c8655502313d4f9cad8918ae477e090c864945cd22e1c0b880cae424c222186cfedb5a115499b311570ce7433c219d00cf206bc06b503219190e9a5a24fd2f77433a033780d641ba65541090b44770e7c10a30051a051b028dc1cf60ecb076701e200f1407b903dd03df80f8207c207c381f100912091703de2ea5c19bc360207bdaea9513b6ea8e0f44962d7531044c1c71022a96e9a1c7f0e2901b411b140db703840397dadb44e4c9acc2d780afc3a8a44ed860810f44978d1b010e921099404c91d01050fdd2b410056c040f7b5d1dae3880f44978d0bf003d9914543a4844c78132809923a56433a01a281a3406a204d5a25e84d783a0207ab21e61110e0a4a091881151089436d04417820e8083c09874851217840aa40c8b062f032280ad08614055b0e9651b140df302a42dce4ae142e790e32071c6d010400467381ac810349766445f8346d1a3e88f74675819e40d580d5f06a535a384d5234691a3e8674033c819f01a4e0d5b035803528280688d61ab1847a8200a6ee4595e3566436821b450da48da646c501b181b1e06c9036201b301b560db706e701ba01bb40ddf037a037bc1bfe0708038c8397c1b2e0dbf06eb837b81bf60e0e03970393c1bee380f1c2701e8909b0178d1d07020b96d7a8a2a0bf00f6682120e7fd0ce80d1a04d5a26a912f404ca135e03d597404356c0f310400425f025f881e41001173c8ce7033e0349c10349403445f84c3d09902c7642f083d99119c168c0bc139ed479503379802c302c0800890b5bf3a10200814086e0437810e01cce0e6e039f01d001d160749074b81d305e3c8e8642c701d11738489db0c16a39d9739209ab44d5225f8099405d946b3a33b80d8216e2063f1840868d2346d0ce80ceb0a53a1a48148cac8e08028486430f0e1e171c40e764c2022d7872de88970225022786da0883a020f0e6791c56871646c501b181b6e0dbf0707012610b7804a245270292c15f68a3e039ca1cf10c1204dc44bd84cec3494121973248b8e02c302bdd0e0c8e0f46c501b241b6e072a03701d8782432192517348b7702de01261214c86dc436f2363c0d8c0d9606d7037ac0e600e5a023a032b972e6397c04d525e55cbbc263c09900e7a4515018e850bc139114ac06140b6c0e7a8295014c01cf484c82f2f040142432e5687294872a472b239691b1406c606cb01b400e1206de022a21104110c36d0424c2215c0b88391c173504014243238ad1c5e8d8a0364836dc0e100da6022a21104110c36d0424c2215c0b88e416090c86495c9f236281b6e390445c702ddc0b780cae424c22999c86c10050c9286d006d381bc808a8844104430221c119636d0439ca215c0854391a436e21b180e12391c05cd22e1c195c8caf0a53a19d01a3409ab44d5225e812f604c8039e26ba00a4ca016171c0aef0b1104864324ae41109308b8e05bb82bbc0b108cae470b229980d920dc712b7040146ff81c201cbe12cb48e4010a815960614162d04864324a2e69170e05c4065721261195e088602940529d08a88674036821b450d000d1a0348836280d8c06e806df8375c09b01668422e026ad11ee897a0537813780e7284dc44bf15f7824321130711e38d346c5036dc1bfe070803950397c71140b9a5c4c01710244ed66a08028486436801c181cb60454422082218110e36d0442b82158717a8e564396239690d8c06c906cb0376c0dd406de6b9b048645cf2192571460b9a45c381710195c8498436e236e91b7686c606c781b241bb60e360375026bc139e84e64585830d814f605e048de35c58324a2e3816ee0aef0657216210a640c37070ba13a51b2c377a1b6e06e806ed037fc0e10071903950397c7114e21e1c5eb5ca4364811041b4c1152090c864945c73585824322e690b8804984443011510da286d243630363c1b7e0dfb070701cb81c9ee00e37722caf1ba68d5990da086d14369236991b1406c606c781b240d8806cc06d5836dc1b9c06e806ed0377c0de80def06ff81c200e320e5f06cb836fc1bae0dee06fd838380e5c0e4f06fb8e13870a4b80f6b6d0e76426c0610116bce10a08028486444b811286ac804984417216f06cfe04a24211048a05cd41219173c86495c1382e69170e05c4065721261195e0528044301289294eb6d6022e019d00bc08680023d21005119c08d7073d228a82d1836bd105d0401424322e790c928b8e05bb816f0195c849845330472025b285e042f08e04c105c88e6073d2132020f64c3e0802881b1b5f228a8475c12190c92844c1c01a2e3816ee05bc06572126114cc11c808d792d98200a1219173c864945cd22e1c0b880cae424c214a0110c04a25b6b01781186c37f1057da10882acc2e790c92865e0308826bc6db084e845f582fc80a7c191a6fa08bae0310018840c44077407d5210016adc37d7040d223580abc05a246adadb50357422fc154c059c567924e186abc33786a96a27618fc372307c583b5c1ef407d203ea03eac1e36076c03e3033786ea237521bbb2d8c96dd8044c1bca8dee908483779080104014243219256f4c848e1bd3a36280d880704038401ca82d26082e42b886fe4195c8454441d014a0986cde8c200c10056f408d8a0368011510838db42090c8db706ff81c100e10049842b8817100a6205885b92376c8200a12190c928b8e1bc0236281b6e0dff038201c200e542e4c42b886fe4186c058846572215c15968b7a05a535bb8200210050da00454420e0db41084835601b1c8dd4040d46ee46ed28b8e1bb7a36280da0376d1155376d52af05310c39044c6c650b9e57262d5782c442e690b82dd6208028b9e4226022a90da08d8a036201c100e1007190417215c439c405e042f09be99b1921130115486d246c781c402da415c9ba14276db194339d19d492a86df90e1e4388236281b1e06d20455222ad088208860200a72782434d8c96dd836276e6d19aa09018ceb92f080d074c0baaa0836801c181c56d6aa0800840142bf011306b34b61c02208dc946bea082e42120206919d492a80bdb233ac2f7adbe66b946ee616944b2e0800890b5b87a205c115c08af02030b1dc271c2c764340234191a0e9b4a033a033bc0cf20d17068f035f9b7ec10016dd6854a054b0203c0ba80568466f0dbb00d4486a446a5219d019de0679068b81af81a3e18b6594306740675834680d18b286173cb5664df6a1b411b1e0d8a071b037680bc0899f061b04e99b27367c82711607866f354c82002242d102e08ae04578b1dc58ec86804683a6d280ce806790359035f88d942979b67c16397ee41ba01bb4d4960dd00dda514b11bc060f0afb833a033ac0d000d0a674b1616080304864324a6ee4595e08aa4e4521b411b140db7038201c200ae21bf90657214a00cc4511e6ac03dae09b0040145cf21925103604411b47ada8c0a90b6825b3f811d1112e05c405cd22ddc195c863a08e401781155e11a808d30211d0a5289f2026905098200a1219173c8649452f814c0093084740657216f02cd088ca0211013c025f4865e060f0178118ee28150c8d048644758da0914f63686024c273410b880b77173504864247016f02de6299e0a90b67f25970bf30bc1048642de024f8b344242d2348978d06770342c0d3c1203047b223dd08d22f40448da339d126c0674053d23468965413304d5413992150d962151c100d57af845482260d5801ed48a2a052f012196cb08d8a06db81c2037f20588568f1050824321b401be60e2b022a215210b9c8b9b4250082888284d78914de095f169c9776834201a080d1cd00a158e0c060add053c0b71235fd0d828674067701a001a340676602728a70add0cde6c7305620b1135b90643ad894643416c55a3caaa182bc12a824c430182b64581c7a54c08d657c1005173c8e56576c21b1812ec097706edae3784ed99c4845f84e65860c100118d40c670d6da68040ce81203034003468a30c3ffc0d1c961932db044c6c03058a42c422b2830e42e790c928c3a05f38d7e4f3fc1ac81a3c06a46c130cae45bb82be96bc62bde0800935c04d5a26a90bb2883605f3056882c730039afc2c279612435c446c7816211b5c05c42e2106680c39048642e726675849c12190c9286c446c7236281b1e06d006dd01ba41cae0454578382218135e0498566ca1710186e72fe183c15660800890b4bc6823d911ee8469020d022e984142f9c30e412190b9c93784715a38bd1b1406c906db83698115488ab4224122784d7812610a62139a08028e2b5ae223628085441b6183c2bda090c8e2b4717a36280d920db706d301151110c0498429892cb820024e6508346b7a6afc16d2090c86c446c7236281b1e06d00383038ac1b7435aa09310b6e288d088602de05af508a885861735049842de1416845f85d8423d410011216884e0467826a9123697111a3504864324a113008a886d04369236991b140d8f0364836dc1bfe070803950397c0e200e2f0ccb216d10b820b9a42de02ddc09308cae429884720235e4b2e090c8649422601704173485bc05bb81261195c853109be030dc23906dee080084dc420c09b78673ad5a833b4221c1494137a0ce80cee03400342d9d2c22ad1154844a3733055e15f6a2cbc2b44abc159c2480e17dc2b2e0800890b58600321d0d788d7e49cca19d00cf208bf022f0339c0d080d07040d2246d24065c026a8486bc46bf24e650ce80679067381a101a0e2f40253b0c874643231a8251c49126a5a30810643a67e80c50064e4de1a1b050d8486740677019e40d00067603432f4697bc0d8e91450c87835e235f933728674033c8257819ce0d07384509af09cd0daf12151a9c0d35a242d0d788d7a46bda35f90ce80ceb0677019e40d080d2a069b0361c0d3c0d0709018d41c0c9c852c031a029e90a40091b4234011e559c4281a12168628029081830197485ba3e070d7a46758361c69f686280290a9168ddd1bc182a2343e880eab2b11b1e0c9e60310b6f691134451a498d27069b2b09e46c781b6469d60ec768b10c5614fba1af11af486be433a033ac19de0ce70359034bc1a3c290142002242d115c045868f704c02ff334a4462b0a7dd0d788d7a435f219d019d60cef0673834a81a6c0d5b035801ac81a5e06b6068f0d28c0afc34aa43a70d2e40ea89b56028a0d1ed5dfe845c0c2ba2429171e412a08008fff031b0d2a512fe04c0040d2176511b4099b02b001411168c8cce052b85c0876d29018d392265c0bb28c1602aa1da48753a7ac91b1e0daa036c83818370e335f64cd0a2b177fa40350e548e5a46c5036581b5e06de60b1048645470151064d8348546d7a1b6520948d8a06c7836dd69e4313c148c551a12f64086121484845a2e0d188689ad1de090cacc11495a73e8127ec0f213de89ee4260089242ecc1005090c8ea75663ab30452ea07aa4238020b9107c08c60211012611b6e8d8a036801c041c5608a6456d22c3c5cdc1190118e293246c5037e80e02a4e2613c8d8f1a268c6d4686c305b03d5262d90d7886be433a033bc19ce06b2068f2cce94fba1af10d7c867406778339c0d640d1e52030d8e46c78395c201ac14212f604c834e5335f60550a8e02a130ff8673a19e10ce80679068d035a8ea4c1b79333a8d96072d100d851f825ec27c41ac80d1c5d9e5e3c342342d48c30565f2342642c901641978c3ffc1f5c85910eb50fff19f583a3c1dbe077003c881f001f2c07d91877816a460448f3b5860a65b4608e2f61035e21af91afc98b807d7219d019de067907a72339c0d480d0704ed0cfc468020eff4901b01387ff81d691ffe044c025a022a937da86d046c7836280db20db7182d81ed959982e433c5d0fff0b958ce940eb48fa644350eff82002242d6722b39819e9222bc08b2040602d48a6810d7886be4eb08a54c3d320674067781a801ab606b206bf81a900b44973f05ef856182d48c305608e06bc46bda1af91afc98b8197c819d019dc0cef033c81ac81aee06a40683830f93ace33a459d9221a80ed80e8703e303c6c0fa28f7a03e901f501f5630675ba333ae59d2839ac0ebcceb6674a3bee1df40eef077b81e041e0c0efe03bf2c19d811c480cbc7c39981d3c0eba075701d441d560759075b83abd0eb0b06715c233288257025ac12d405a91860a35f93170ccce090cb37519b0224a812560ee703bb0c3bc0b52302243b12c3055ec218b8076da3b1913b4337e44b58e9e874f21130115486d046d3236280d92072a0717b09f8200a121908740876043b8c3bc0b523022439d2c3050c1218b8030a039dd13b40e6644b5822a9663e86d1453d98ac9883b35a8545840352d2c84844e61872a8200a2e7966868a9a054d815381eee07c903d22c3bc0b523022479b218245ec209da07c7a3ab912d60887022604be90b88bd8a66768f0b587781e1113b4061403a8a25acdfb4c3c0664e84ae04b5825a80b5230c146bf2cbe40cf20d070e29b3288243219251b740e2e0826a2da816d62e5a61d43a7e090c8649598f228e80a3c0f46430a03aad089862ca173c8649461d0cbf919540bb605dd01ea50b5230225860abd840d7886be43ec219d019de06b2035203ae937da8d8f06c7038180e3c0c0619810759c7d5c100515bc856e42ab1e79996581d641d6e32e902d4b2f7835e2bca46bdcc3051af68cee06bb830f95ec21d620b5230c146bda33b81aee0c3e57b0862ec3e8cc27960ce0d8f0703038d865b205a91860a1af10d7c8674067781ac80d48cb6a52023a9e2e3c3abe649ab09d42a0040351cac86c606ed83a99173c85a9030a0c7280bc085e15dc9040145cf21925656032a3430303038181e060807a7ac3bc0f3caf4a46c783638089819b24368236281bb407080ead213a10b128a7b042f062bc417412190c928b6a05b581e99172eb0ef0715a38bd1e748d8a036481b10d01440d11b1e0d8e07030ca240b5230c1435e235ed0d7c86740677033bc0d640d770352030f9595e100d0f1a0bd859454c5bd383a19c4585f1cb18b8f07d182432192564e0327708068c9341e969c1d1877817391736879c4cd921b411b1405c405c3836dcc1b41ca95db00d8a07a5a1b4061de1eb11e5f2953061f230580c18a59a0800890b4457022bc08b0045964850401424321925607a9d9b42e202e1c195c8b7a024c236dd1b1406ce0368073cc115488ab45878111908402b6a189e0a4637890c56051f825ec27b4100112168572191ea22b8115e0458022c812300ecc076e040381018121e048a02d4ac44824321925632e3222428c028e80a3c0eab59138c8b8620e3d1a0da00e2b1460a15e82e74276c338886d046c5037680898061409d106c446c501b40620e2cae1e8d04864324ac70c63f0b1fa190c21b1160ce8d8a05b51c17990a83bf86320c402620e04864324ac83516d407a642e725b34ce24c64060548541028a028ac62de07a143d023cbd18ac097b1851228fc0d748d765830a19d019d60c1a5965054202a2313f874fa1d6460ce309d58458adc0620e0ea6587901001173cb028429f01450145607544753ac7110ce80ce706ad81ac00d6405a90f4c8c3056044996d06bda75840c280cee034f0c7280bc085e10df4abb880bb29be0065b869c917be1b5404bf85f145a341005173c8beb08bd013a5113420ba0d78a68212168519028d028d81efc0ef658338c2791b1e06d918da0242908b829154cceb058828a028ac1ecc8f56462b0c6ad18d609970be2050298cf8c6851a348d1b433a033ac0d640d2f02eca130027b426a9132ca25e19ce8678433a019e41a3406ba06b505fdc4d5cc6506326b19260cf0f7e6323318b428c02d698b641219110e04ee1460abb798b842d6863020eaa62d90d3b434f219d019dc0ce7034101a39809c242d090cb16c428c828dc09120917064b8326862c6854402a08c5bc0f44b14f03cc27ac562a245e233889b354e70117898612bf9c608e06bc46bf219d00cf20ce70683b1098485a1464146e0489048b8325c1934315758a781e8913b61c73386904864c1001e61110e2ede08752123839c04bb65df80fff083521ac91acc8d67433a033ac19dc061806af01ac40d4c05c005bb02b7d6b5cc49d1cfe076803e403e5c0f9807ce18338c2791b1e06d9066f014486256077c45ad0c11c240615a52f4705e9098d090a422e0667460b0a4c661bc310a4310018841d2e077407db8c19c613c8d8f06d501b641c0c0cde0289019010d7886be46bf219d019de0679067381a101a3c0d07188481e0961fe1d721816c41a24060b5a602718b8534130f24c5c033780a24a68209dc30ff187787788200a121112149173444301104105c846642170a4c915b48d8a02bd1c17866f014482f98a95302d4830f918340c1737d30a26185c8480c61848b5a035e235f95fce0674033c8339c1a0ec04e1814074903b901f800a240eb742770276c0f3c8f4f4ba505b842dc42cc420d504014243236bd0db28d8a06c7836dc0da408ab445522218088240421154885a105d0b5a0643a313c0c526fa60b78173a598a1006090c8b9b44ab18638342234291a168686433a033ac19dc067906b781ae80d7806b906b381b08187cb08c0ea6b0a782e0a8a69782018390bb2865805ef0640861f23068182ea28e201a665a1caec25260ecb0670806a1ca91cae8d8a06c781c041c6cc15e201ac106209e2e6e0e10870946c501b181c560e56332d30842b330dda46eda36280d8c0e2b036e0395972fc30f918545d4e3000246e0d648d6746b5219d019dc067903400342c0cf0bd1a1c0cadca2d7438ba0b282b701820ac19c1b1e0e0660af064943388337c65742bed60d287064add100d82e72422057dc363928e08d8f06dd0395c58d642ce0d748d77433a033b81afe0d7b526905143e130674035c06198515acc88200a2e7915bc856e455581558588a1782090c8d8e4a382363c0b880dba180c27bfc24c4235d48f41a1133a686743327090b449d0126859b436e81c5c0e57172f10b385939dc785938173921669e630715a38bd1b1e0d8a0364836b80db20db706d3012113e1208a6422504768c05301682cb0b3694d64bbfd7834289817fca86a08bc05b8166d2af2080318f7187d0a7a4a81119382b10170417368e2b46c501c100e1073b62de4192659c6443a56e48d8f06dd2f4f84d52c02c4d5c139120d4897e09ad097f55f305965dc3086a5dff0400447b223dd109c041a10352ca50801040044b719f182002bfc10a940a9602a601ee40ad486a2433a0356c1afe16e20276058690c18064e43330199059fc118859b410015fb8896e04b7813b009a88d1f433c835293e7c1448cb6cb7450d888d8e46c50363c1c560dba5a7f1cc644552225cc24c13b17ebc2dbc18ae32ea11ecaf4011ef04004485abf11115e045902460bf3d14ecbcee5efc2f2b177d030f90c181db80eb3a410d1acc86660332172e8200233785efc2f7d17dd0bccc5e56056a42b4a1544b97c10011216851a051b8245c19342f9e02b5215a50aa22fa1433a01ae8187c9d6745ef835991ad48ceb033c81a500d720678030ca4c5040d4100119ce06b25e7b040047ff81a891a8c8d4746a5219d019d60cee033c833f81ab606b00359034581aee0d1f02e001765187c8c1b05ef82f780be009aa426a2144414360a1f04c3a100811b62d1a0aa050e25e7086a24e2e8d47826c2bdd44d7c5bfc806c1a201a766d72164e044c5ebd0d8a06c781b240d8806d906d30739048541100270c1005090c88ab44552112008580498424f0481860b2f608a248588860b29c1831494658add06d0824321b111b168d8e46c501b181b1e06d00384836e81c14045442b88110837f2b3421c5cb4fe090c8649428e028e82a441bb059b28a4e022104e0847b223dd0800890b445d822f894dc1001121688d6252305d9455f081a866f0ba31741cba31798c10010ad4856942a801545790c768d0c18bcbe5d042d4a0bb306764bfaa33b81854772e0d448d47433a033b80d640d7f06bb830f9182c060c3acb0aba5e3f291054c1055c207904004485a3ffc081004090205010d810dc086f021c824681cce0e6e039f01d001d160e8e43a481d30100c0488048b013b177ec221d782ca44150f4113022a42e7c0bc42e8f0c331c490e790a2e576f2910533d2caf201b05125de50c1704bf19bb835d235dd0ce80cee03590351ceccc363c1b1cb74619bcbbc20b62bb865d1c0e865772abbad169ebb4a5d340c3e46bba33b80d1c0d7b266b05a90cb6826a90be078ba55e8180a15b9902d8200a2938149e10d048800363d759410051cae9c5246c78219c08624d8a0802acc4039caba68187c8d7646bba33ac19dc07324c168353c0d1c096b0a2e826ad12f40bcb0260015d80e78874445250221c5d5c2eac4806a1ca91cae8d8a06c781b401b1c04544455a10a5578c28ac16b439aa21d485bc02e7238ad0e2c8e2f438c236280d8c06c906cb01ba01bae0da6037e0137908a8a3670a91060a02f102f1c13568d1a468f219d019de0d7f035f019390cc819025d0885a81743830f928668d7745e5952b85e302f1c259015aa5c6cba023c5c8bdf02f810f4973f2e788220082e85ef817c013548d1f433c835296e5417650d648d66435a219d019d60cef034001a200d140d1a0697034ec0d440d6f035d01aa40d6206b9034b026a913568c3e44c3ab97572cc173958d62e6e1ffe066602e022bfd6e5416a00ad4ae55054f860e865b819605c9c846004f72b1d913fc277e1ffe04b05c9307040384015c42c541928196e0a7a44e381865156e16020be00c2a05ef026a91a348d1e433a033bc1afe06be032721960320411302734b8c15c0a0c3e56bc830680ccc63ca0800890b47ff8b7e90810091a074b8202c091009161702830f95af20c1a09ce817650d648d6646b3a1ad10ce80ceb0677033bc0d100d1a069d81a301a6e06c1034b026a91356864e4267225ec09b4066406670277814f48a06446b84b0835d235dd0ce80cee035901a381a8e05d944d522f996e54363c6f5cb6805b508620031081888188c0c9b05d3819305b602dba04d5226ad097c2dc802002b724187c84da16e78206919ce8cea433b219d019d60cee0340034ec0d440cff035701ae41a1605a802b4a720c156e06194bed86d3c2d0c10050860b6c60800842816df219d00d4405a80ad32dc508010400460d830f90d74867406738356c1034884e02140b4786a581aa00d700adf5aab0d1a468fa19d00cf20ce706a5016a00ad48aa652150866105d097b051f826ad522613da080089aa44d5a2658ba04b688187c85a816a50176558b0759e0d74ad75232b04004485a22bc08b00459024601dd0080c2d844359235991ace974a033a033ac19dc0d1a035d01a301a6e06c104d5230f95af20c1a02672410d0cc8b2820bb2ad79435d235dd0ce80cee06ad81a38135485f205f30b47861f230680be00c2a2e1f0400435d235dd0ce80cee067381a38135489ab42661740820021ac91acc8d6a433a033ac0cf20d1a06a7035bc0d7406a9035c819e0135489ab461f217c05aaa081a425f0b544307410011096042802649a9d8200220d808302bae0d1c135c23490c3e460b906a820021ac91ad48674033c834680d44067804d5215a53dea5e06090c8b2705cda2e1c0b882ce30931090b43592359d0ce80cee069d8342c240653221d5c85960f8d2ce346c7836380de00deb0703038d81c9e2d2416878adc8757c1005173c8a9a054d83ab92da01f1a5a3005484243219250a5004a12ba1064946f9a1bf11b140d96039501c60195c8b7a0b9d040145cf2192539c01c641677a32b916f4052802e7238ad0e2c8e2f46c501b180d920dbf0397036980944a840045525a4d2dfc05e042160134409e00c77142d059c447ba665c356419252d701c64065722de80a5005ce42a4238ad383a0d8a06f78a678cb9064984f309de83422342d0ce80cee068d019d81aceb33a39c05a5a090c8dba0377012610a62089609d106f006f3813c44fb467990a62126213549d474200226a926b8abe612f6269e5960242a1d4e89db0f41042c3a8b0c17061f225f8d7c41710112e162e4825011b812148401459382e6d28e00e2f441721b24107c0da6114d069003491c8f8f83848685939b8782260276c45541925203a963e44638363c30ae8e572cc3096e04b789a788118548852f0548826709aa82960a0685bd049882760b2481d76ac9645470403558f41e971daf051116222164858f43b5e591c2c6802890b19962243368201a9ea243952395d1cb48b9f0289036281b1e0d960ee627a641b5e06de0667032193e1206bc4dff8eca875dab1d958e88a76572d0478429d047a834021a091a0c86740677033bc0d640d770352235382432ad94324ca4414e6429d858a4b11258b41e535630235dd19dc0d4758910c3e482082f18182c0bc7099d930893c1a76211a94867902f80347c4d54126108dc20ba2dc48d7f4360a19d019dc06a206b38b1200bb29d884f070592076ba15482b54159041743ffc57062b9415ceab0c919b616e2436021b0519d60cee035701ac41ace05d955f22ad540be2791e5808ac245615aaf950ce80d1a02f809aa876baae1128e08b7e063504a65207e16860bb286b246b3219d019d60d3e06ab835780d7806a103570b0481daeab844a3822df80b40aba30ac31e2e4200a12190b1c074e476d221980860199d041723639226a0d8f0b27049887ff8af7857be0ed755f1817650d648d6646b3a19d019d60cee06ab835780d7406ae035881b0457d28b1b02c70afb5159c5d661ffe05a242d0233282e0430f93c84104343321e4686adabe0863505a286350af812c2e321a18d478ca0accaf4a14560ec7462b0321d0d788d7a433a033ac0d640d2f02eca89244f74af040bb2abaa0359235991ace86740675833b80d7806a1035701ac40d820c8642b08319cda344a650ce80d3606ad81ac01ffe0c6a15aa816853d2a1702090c98150c050adc91214848446c7836e81c5c10b345cda24fc12ac12620bb286b2433a034f81aae0d5e035e03ffc3c5c8c87458d0313c15544c161d76ab96023d21a01369446560bc08aae105d053c15c316e28257025a838a686804683219d019de0d5b0359034780bb289aa42f902f982d1435fd26b4714e56ee100656f08bcb02f2026ad1a348d1e433a033bc1afe06be0b710c87866f2b758219010d0417418a456ac321e1b1e0e360727aab08243219250e328e3646c50363c1c560dba072b842cd173685bc05bb8433424c425f8182e179a1ffe18f703148aa8128ca8c3e46bda15500c305866398636de2304588e18d47a120800890b557b214f014d6095f04af0302c567088ae045781164568c3b2a555015ba304e847a44cb81a010d028d06433a033ac19de06b20356034780bb2aa891357090b558ba24681cf488d715920acb408f48d07433c835f8c5b411802f60899702eca4f4d0ce80d2a069b0277881b4648c3594306826e45eb9347e8c6f1553a17651a5e84c006758346cd3941781155c79e61216ab05451b032681ecc88d702002ac10304284c804cb826580bb2aaf8040d233a919d606b936431751559304004359235a90ce806790340034680cf0047a44d5222fc132c206a117e1e4026b92a9d0605aae38200a5fac08620867105d0400446b823d90d008d06433a033bc19ce06b2068f026a9132c09972ec704004485aab390a340a36073d83d9911ae08f64340234190ce80cef0673834d80d640d1e0503278d518de09962ec72aba073d05e10558884690485a337833542aa04a97091b847b21a011a0e8674033c835fc1afc16e25541081a426605d9846b823d90d008d07433a019e41afe0d7e0b7118b684cb9b2185cf2aaa03d60864842b722b790bf005ec0bc11779173d0c6f0637017650c9c84c0062d8148427c43219190e8c6a2cc504004485a22b808b207710e29a3b290d0086814683219d019d60cef035901ab01a3c152d44d52265c0bb28bca05e5859c8485a1ef01dae0e86123711803c7d05962d7104864ea1044391b1e0d8e06d501b641c96090a42422a945080284864324a7e2554c488df0c808237812ac046645cda20f80e2c86c606f70a98d193c0cbf13a3063e8e96852982432828824c4a678543c858c08872363c1b1c0daa036c8242909088cde1519813b0090caa4f02a426284cea472d8090c85a9152083c681f4e0f8b07d503b5c1d0c20a2024c27c24128ca73a090c8eb603ae01d580e64074e03a80828809309f0904a30640408cc882f31b50486453d812a809308db74896036280da019120757a16383ac4336c0a6c053c0b712a4251afe85b8043d819d01a1c24ee19bca83216ac3e2e16ac3eaa16ac3e9e0800854a054b01ee41f2e0f8b4567a1a891a8e996a0d490d7f433a01af14fbc30bcaccca6e853fe8620031083ea951360c7f435f233bc0d48075c54e609f3c7d7c10010a2429f844b7025bc0f100792332b04ec53e50c8746432715d0c500c672737040054df816a453be854a054b03e5c1f168acf4c7b81a890d488c3e433a033bc1afe06be0643a571864341219538ea9cc075b078641d0c05900cce8443909308d8f04a3044d41b5406d90f84824293202205408cd0b2b0887275cd2d2c91783dfb1df507d381f4531ee21a2061f21830df4c17842f0439ec0f7207c103de2a268c734100112168816040b822b8115e0459024601dc40ee80ed742d60144809d878ae090c85960f5925a593ae68d8f06c701b6432249cb6036826284888416a43d32321a5304862003108188819bc040142c9044391b1e05a906c701b640dfc0e06071b0392c18fe890a42422a5480d7888ce149c219d008440d5b056d22ad82d141648221c8d8f06c701b640dfc0e06071b0392c12148484422e0a5494b9c2958099060d608028b9e549c21190084405120c470798c0bc0a91502f0813b019bca5960b526fa652620c0b0dd50a5793e0aa0a202d4a09882432a4ad12ac04a90c50aa4811b1407040384015c40c28162a0b5263de080284864f318667409309f0904ab012a808dc18a145cda20b91c568716441f0108822f40d8a03630624c15b48c7b0707015f1233c05843439040145cf220b9085ca2a60c9c86340c811f29090d040042a5015300f588c5602d4a1e28200a121909308db7436e236280d8c0da7036b01199103611da0e220e2b52250400454b015300f6885a9031b062d92c2e168a0c1832ea19bc05a94355191d1a3705cc4f64864982432123809320cde51f9056a454fa3568c6e84008485a19390d8086c24675819e41a1e06863ad3289744d521330135684c00bb304864324a3ffc5154893e02508292c149c05280485236bd0db28d8a06c781ca80da40e2e06572331c5180a8e344eb83ced0ea485963eff28e042c607dfd1d24a37051a48fff14688f7f87ff81f791e7c87b14fbfa16501f5e8c1b0288016a4e4aca3410b247dfe1ffe0fba03c801f281e768f5e4288016a445109dcc46bda2e7c19dc1be946bb9698859508ab87ff8a2ac1f7407de03c803dfc0f940f3b47af23e9913ae28b342c6227f82d428b082f6017a0324414403b988b9f0efda3068df4c2e1c2e6416a5449c15b915b485e80ab50562169d09af139f0b260eb5289f032021af10ce8a2660c681ebf0c9d06200310864082d60faa82d607bc8359035fceb2c10011034897f135705a81daf07e451e4a977909d8040153fca206c118c090a46d7a1b610db28db646c501b181b1e0d9606cf837380dd00dda06ef81bd01bde0704038401c640e540dbf06f3038fc0e5c0df6071701ca40a909fb442c60a05050d427d050b70b9e4324a32784c3a8638066b833580a641efb4647a16f017d4057105938113858bc2e790c928c3a0657232bc16f405cc425122df8111416930222026bc508005e0461385c5c3dfe04f00583016081d6c281d540c223384f380732507d062e083b8cc682002242d0bdc2746462f07bfc4f3e282e44570116008b21ea24763a3b5d09800a1f4ef528240f7f82c180b0407d1540ea754c14bc064e46178f4a82b309e7c160c0582140ea31dc4f32814e173c8a6744e7a2fc83902323e173c8c770647a2fac50b410010802864944b7012e00f10079207950a010195c8b7a02512656c107e0786462f04fc85cf21925193c261d429907bed0bb418890785216f033d03c1e090c86495307216304c9c27d7464f098750c701f1e0fb7a1521118e05300299024291b5e86d8436ca36280d8c0d8f03740377c1b940dd706f3038fc3df684d80278812800b78236d2fbb266942f709a01119c19480a5109f39164e1d72153e15aa080084014485a12190c92a7964819231dc08e00d8f041721ba40dd80df607170395c0d889eba02a4232b91b140a5e05bd036bc0dc804d802e62242916fc045c0463812780b200b2704c7013781d6c279c13cf89e6d08b004590f5123b1d1dae84c0050fa78287bda1ef12db41e622cb43e2e3fb48eaf42a9050e02e301e724e602513465789e45164e3ada0800890b53ba2205c115c0458022c812303d448ec74765228680980278202c90ed793bd042c11b1e0e5e02c806fdd1db486093aa9062604f7a1a690aa4067906ad059c8485a9d210a320a3703dc83d991eac8a1a13ae89c25084826bc0b0ea10010b200f7b499ca19d019ce06b2040d217650aa250e2080284864324a11c4105c86c446c5036bc0dc80dd6039302429131c2746424f019780b2004e107bda1e6112f666fe4e8aa6f50f6910ac173d27320200a9ce90848082e5384a1b111b142513471582de8b81c10054e468c76023887dbd105c8b7a0b8606c4850d8287c3d541925118e090a46d7a1b611b1406c606ef81ca81bcc04f10657231784fbc9c84164e1d524dda090a446389c450acc0b27138c29af00b209afe0b200758454f84ce50ce806b20a1c05d982c903d694d78171f4ea98193918dc143f4e0d0401441724da023b4242d0d080d36137fa246d132c0a570a09090b434201a801ab60d7f048da193916fe0b4646170561820021528152c14a34567a73790d44866628cf04004200a19251b5e86d8436ca36d91b1406c606c7836580d8807240395037281bf606d2071701ca4105c8cae421202de83dfe05cc45bf074fd0afc190702c80160418bc065e02ac026384d8e854a054b2650935fa9af04d720fd603f501fa40fd00fcf0fc30f5a47ada6381327c10010980097f207907e247eba1fb11fb48fdb535501f453aa6064e463704ce50ce806a006ad815845a341d61153e1d5307e3219390fdc8c6e07ef23f7d0fe28fe643fa23fad1fde8ff25346a3fed0ffc8ffe07e7219101f968ff607f9a1fe01ff40fee03fb09a183f341ff01fee07fa03f321fe01fdc07f607f503f291fce0ae603f901fc07e3c10050c92848446d7a1b651b140d8f036201b301bde072a06fb038b8105c8cae42a422de80b988aca05830217d2d1804d014cf040145cf230e80bc08719438d238d91c6e8d8a03630363c1b2c0daf071d81c981c940dba03650242909089ecf0f69820b908e0063e409f1cde1f171d550bb30b9e42ed098744a12862e05bd098900a90a633064727b883cfe872642422363c1b140dba037481bb81be40e2e072f0173137ee8582060f826bcfdf494dc20ee0cc64b850396d0e5c8e5e46c501b181b1e0db7039201b603e122539121506fa46fb21b181b1e072e0727841dcdfbc12190c928c9e0faa219a80cd2054846fb21bf11b1e0d96036c81c601214893f0b990401424322e790c929cfa0fc80618c0a90882e4fda02429090888c7049f810b008e004710859a17391b1e0e2b438b2372c1c6c0e470725836280d8c06e806ed037bc1bae25ea42ed079fd0cd418fa173c864942f0242c1131c18a2432f01384193c09af0fe1217d8fd641005090c8fff07dd01f781d1c0edf03c803dfc0f9404ec12e2015211be68df646fba36281b1e06c9036201b641b4c090a424222318093c96c60a540401424323ffc48ee88c60463824fc093c0f5e52d7a1c651c6e8d8a06cb01b401b5e06ca0242220b908589066173c8649527d89455193c254b42f7017684b180fff12d0a18041f4c8a1f4a9f040147ff8323d0e4c8e4e439421ca51b1406c60364836580d880dfb0703836d8105c84844238010b80f6c8a1a4aab040145cf23ffc18ee0c7602fc017d00bec07b6450d095e8105c86c446c5a36280d8c0daf036b204e92aba363c0dd206ec0377037c81c14070a0715039784ad00484436c21b690d8c06c906fd8381d2aac100508581fc244d7a958422f6057148110649432f01385131c8dca437321b181b2c070206ff2555837f038181ffe254f07d3215b915b68b1f0ab518e002eca5c7921e46f72173c85e04317094ad4a6e1077066325c281cb6872e472f236280d8c0d8f06db81c900db01032024227b4c31f410050e4c872946c5036580d88072406db020b9090884710238063e8200a2e791ffe1e7f4f7107b6c191c8d8f0242220b90e508e5e021701b2423780cc6470381824179c0adb061f263a47d348fad289c5f1028242e790c928cae5284a1ca91cae85da06c50363c0e44628a08028649465721ca91cac8e5746c501b181b1e0daf072503638206424d23cff0b9e4324a3ffc0b1824c6127683e9944fea4b54369219a81b1e1f2042ed1e7f85cf2192549c886011268219a80bf00cae4b81056e8200a2e790c9285e04301093410cd40cae4395239591cae8d8a03630363c1b5e0e4a06c7040c809089e830c7d04014f670323d3d7404844394220b9085c06c90703856e8200a2e790c928fff064f092d41f4ca49c472da1cb91b1406c6036203938105ca40a124505e08200a3ffc44fe875a436821b491b140d8f0362037bc0e100e27039201b642064082e42422299d08940471021701718162c8c36031f1e7f8200a2e79492005e0430089228105c86c44f5d236280bf007010add06021205246f00e508ade43648e078200a2e790ac8060102b721c051c0e8d8a036481c201c4e06da039401211191e84710216017d80b8c2c5a173c864947ff824291b5e86d8436ca1b691b6c8d8a03630363c0d920d960362036dc1bbe0def038c81ca81b2e0dbf06f3037ec0e5c06d203860381c0e52244f42c6089fc1f4c9ece4335032b9481405e042fc017d02b7419251ffe23db07af28fac195c8caf07ff890b114bc0f4e521981289487e0fa6521e237e85cf27b3948145d8a1ffe075a422105a4d1e768424060d852950aa250ce173c8649465f0323918ee05e042f0939d8200a1219173c864947ff8299d09c424184250032f8191c864842fa017810bd005e90423820b9113404520eb5040145cf2128910f423fc4f67290280bc085f802fa015b915b6a4040210055a83170180832442e7918ec05f602e30b1785cf215e00af20cc64317019100bc085f815b70fff11be83ffc18740fae51f622cb908840f3b451f825ec183619bf44dd226b9261c1a461ffe8a021ffe0cc70298014c80f6c8f4e450d0132013548d1a4347219d019dc06b206bf835dc8364242d0c928fff027908f2d18bc0cae4298014c80f6c8f4e483c0246d143604c8023617b084fba5b58278c89ec12148daf436c21b651b1406c606c781ba01bbe072a06df8375c1bcc0e3f039701b481bec05484295014480800a3ad44b7025bc0f1007920795199587ff88d981f7407de076f83dfc0f9404ec11cd21631142c2e790c928b7b0657214c009e209f7427d22f6862fc19251ffe22b807af28df0195c8caf0df4a2e7c27061dcc51c2a8dcc16f60cbe07a723eb909f88629060b025e8b2843ffc094499e9443d019d01a96230307d7222183ad43ffc198e05300299077310f6c8f4e463582668c19c19250a640a5e0657213c4197c27de173c8649461d0138109bc866030b309ca09b11fb442c6013b00800a35b42a502a58152e07b907cb81f3917ac8d51392a860911aaa306c0b203ebe45a23cfa46a48c763ace30fa12168519051b81f04465804a24f7da21e8466c0f7b42ca015e4111607bc466321e610c4c0c87435e235e90d7c86740675833bc0d64069203520759c26e48b10190e8626062b033191eac84fc44bd026ec337e1e620c928b7a02de032b91ef68530029908b101ecc84d80643a321918d622fc0e4d079891638192546268b7a06572331c3b988b9f0f510786502b412893df6887a065786fa5173e13830ee6267a50ce80d4b1181816401db41e1902c907d182002242d182c22e2421c815c13ac246c6090c8b9e461d02de8094022ce4c2c84de8324a8b6c1f1ca2ea45bd032b9198e1c9143048306c459c1e6a09449efb443d08b890c120cc6431308b7c643c30f90aec942a1aed06be467781a90159e528e0b2805bc07c5a12893df68acf42bc832bc37ee86263ae322ce0251211083ae412190c928b7a0250032b909c0853209b107710f0c816487d3c1af11af686be433a033b819de06b206bb81a900b240c3e4eb387bc8324a3ffc1f7407de07bf81f28454a89d604eb83d391e76875a42990110808a48cae4251227280cc013820c928fff114421af11af68674067701ac81aee0c3e514822e7c182c0c170ee623eb91e768cc70445832b916f6128a0c928fff0df4a41a8195e10ec1e9d062803151be98643a32190c547c061ffe075a4455a22a908945a4e32301d6a1ffe058e07d726fac3ad4242d090c8fff022e02318118e093f024f087b01f7407de074703b7c0f200f7f03e503d790a200c560643a1af11af48d7b433a033ac19dc0ce7034201a401a4e0d2a069b0356c0d6006b206bf834bc1a7e06ac06af81ad80d3c0d77048da880d0b18224202eca13b044908521252f09ee4da60277d14ae0c6b02f8050482f0813b0173c864947ff8885c1f4ca2224290828fc0c9c8f3b466381d69115686d04368a1b491b1406c606c781c640e540dfb072301cb81c0c05e04657218c0311c917b0ab504004200a3ffc09f089860261020691e7684240417261243ad43ffc0b1c0552058d82ce90eb48b764325032bc0a42060a0da72734c13dc9b540da6026181e9c89df484c122b87ff887f109d80c3e49c184104182c5cb21ffe05d950fb03e9909d81dc1187d040042b3013b037d28c3e4ce686d390c181dc6441b0aaa82002872043968510060588780438a854a02a603158190e91820b390fff031001888188c0c960643a35e91af68ceb0677034bc0d580d5f06bb827b90b388b37453702dd915ce0aea187d07b107af81eb10e2c100112dc04b9328f215a1072815f8433e859002c9086e10a72051007ab03b1c1eb4873c3b9521a50753a3abd0eb08c56054f8321d0d7886be433a033bc0d6406a40f1605d98485a1464146c0f56462b1bbc85cf83abd0aa446ea3c3207d14c7b91128200a2e790c929f900c318173921669e6302a4220b91c56871646c787ed01b1406c606d701bf81c0c0e3607238392c206404844374037681bde0704038401ca81bae0e0e039707cf80858042e1077885b442d285e102f0218c020fa0a674657230d8139e858944d7a45ec2b8c14e4143c1e9d07b31f0090b2a39ec1d9618e60f790b9e4276083d53d441e1902ed084003e020e86063d826bd072410010802890b42c607e4030c605ce4859a73800a90882e4715a1c591c5e8d8f029507ed01b1406c6036481bf81c0c0e36071d01c781c8e0e4b0819012111b6e06e806ed037bc0e10072a039703698119c0471042d810b0085c21240f75228780c6c18b6435e219d01a6c0a06451b0116009d8846e173c85e102f0283bc1874107d0533a31e8186c755a0e64090b4f75228780c6c18b6435e235ed0ce80cee0342034a81a6c0d5b0359035fc0d3c091b4503214110bb289de45f302d1912940b7f080f864e85cf2421d0c9284d844e5814c80b128cae42b8a46f0183e2bee173c864942f0241f4195c8caf37d30b9e4324a2b690adca06942f401569135e84d842991d9d85939ce08200a2e791874208c0ea1044391b1e0d8e06d501b641c0c0e36038f02429090888ce105ca207c0bb805de105e878643ed28c06078da14480d788d7b42b726fa50ce80cee055b01928339a0d5b035801a7836a82d1a191ca0ba44f984668c509f7c8200a121941309cb61051012613e1209460c808255808cc8b9b4417820f80e2c98db4363014481bae0dee0df4a7ee0195e14a60c928db7436f236281b2c0e2b072d02e6d0b9c8b87220504864324a628409308db7436f236281b2c0e2b072d02e6d170e8166080284864247073e83efe1f900c31815213f68090a424222318118e093f0e700173921668e2b438b2363c1b1406c60703038d81bb40def03840375c40c4082e4fd6010b808581e190757a2e7915b4856e42f40178120fa0be73f85040145cf212e81e1c84de050f81e1112f6196d20430cae465781448df4c1648164e3abe105e636e090c848e1026a2c9c3a8c301c647c11d824241005090c8b9e4324a80191b5e86d8436ca36d93d9c1ee246c501b181b1e0d9602f7017681b3e0dda06ef81c100e10072a06e5037981c8c0df6071701ca40bb28c8e4647a1ac917d60be705f5019d00d740c3e430481640164e0571100c01731162ea012425082de8103605484657214c822741925170e0b0606572273c195e7f12090c864942e621284127e0b7a02a427d1c0c628cae4263014c0c0b4121912148484446301278127c08c7049f81005173c864942c901640164e1fda46c7836381c8e0e4f0f3fa20b9191c9f584647a17b817d60be7021601978195e05d94359219d00d740c3e49ce87f0d139e8dda46c50375809c00752460d87588200a19251b7406ee06f9037d81c5c1efb42a421731193c0caf02e082c180b041fc2041727bc53db68a5e02f701765273a18e01e95040142380216c139e299e080286c406d5820b908e01f4e14cf0401421101084312626fe0c928daf436ca41291b140d8f066b81ca8cb8c1005090c8b9e4324a2429090888c60463824fc105c85ce4859a11c01c568d8f06c5036b81c8e0e4f0f3fa36dc1bb40def0647a7d6117ce1f4e064f0a678243237d90df88d8f06cb01b640e3073ee08029f7f08872363c1b5406d90fb4224293e5e081b08cd0486449f01284c2bc12190c9284984ea1036dd22580c8e46c501c441c5605ce465f05be82ad0ada824327c811b1e1efb449f87c984854144864341005173c864946c701b641c8e0e4f0f3fa20b912148c8e42ed032fcf79419251bec0e5733ad0b9e4faa232390bb418c6090c9e7f4f710363c1214893f3df704014485212113da61ef14f9f010b04e7c12190db086d943630363c1bae0e2e0270212802e64100510b611da090c85c402c902e6d1c568e2e46c50363c0e1006d902c5212a4242416e465d41219121489f3064721c991b1406c406db8640424c41b611b6c86c606cb039180e52719e1c8e0e4f38cf04014243237cd0df48df646c501b181b1e06c406db839180db20e4f048521211191c9ef20417211b8093088c70c63090a4f8284848c808231c24c412193da840ca12368a57203f0c6a3ba31e191ed70b7a02c910b386c783638c89419251bec0e2e072b8152121b617320800856a441b09ab823206318200a121909308476446301b5938f620ba080284864216011b808e0049843aa2127822942e791b5e8db646c5036580e3207293cf90b9e436221b291b140d960393038dcf3e42378f55c1005090c84713d5b1eab105d05923d790db64f64236580c020729191f06620b7d0b9e46d7a36d91b140d96038c81ca40bc08602191f06c146770359cc79c1219302a7a0a173c86c44365236281b2c0726071b85de4647c165881a42ca8c854393c3cfe8601191f082e446f8231824c4242d0a42101f462d013f814ae09ee4230891b82002242d115c08af022c9e78850f014401d94901d1d8f0c6a06339dcc82c906e1c3a7410050b4485a1455b02f9816fc0ccf05cda412814140e2e448523b291b1e0e0608192108856d42afc2d1411c4417424292166893f221d0b9e471b0393c0bc08c8f45e78c8e8563882e8f38830f90d74867406ad81ac83c7e17663cb81e670f3421b010d828ceb067701ab81ace79763cc4193a1854066602eca5cb86b341704f1e479091aae867406ad81ac83c60176617bc066402eca1ac91ace867406770355c0d8279160bb286b246b32359d0ce80ceb06770355c0d7406ae03608791061f417002d0c78bc3c84193a3c841e250c9d0cb6032c0b378bc0047a85ef9d688505229a8503c69dc090c85c10b17211c411be19430931050e0a031c640ddc9996855d85a282888ebb85ef85a2833305a18ee621928df4c2aec567c788c3b9894c5435e219d01ab60666033205a185cf86fa53c348658065b0321d1af48ceb03560b378ec30c3e8243219253bea851c051d014780e7c0f8602a4233780df486c606eb814483c128b9f3c0b1dcc432506fa53b1876620a241be94efda18240c180c1a03df21e6509c088871d570c3e46bba33b81af60c8642f8961a8ee521d200e92074c066f07751173e1de7061f235dd19dc0d7b028904640df4c1cc90a241be94325032bc0c1806580cc9a1d11190e86740595835ed0d640d7f0677035dc20d81c341ced1dd14ec601548a19c17650d64867402890664cdf4c75ecec1c1b043274302c19bc1dc33b311bb90b9d0658065b0b3a85251c8a8ec6076e0ed942f7c17bc0c2a02b4a19390d488658067781af863fc35fd0d828674067701a881ace759e3b520569435121a910ce80cef035901af83b50176617be638618540bde03272313c63fc18a42f34339d0cec8674067701ae82ff030fa195c863022f70b270ddc8b9b8b8d8569820023378187c961a4a19a1ae90ce80ce7035902aec0bb28aa72e5f060a05e3017883ae215aa157615a62cd012621aee8cee06bd920483272664d0ce806b20d6d81765190e919220830d7f4360a19d019dc06ba035e0359c245430fa205a9136090906a24352219d019de0d7f035f019390cc831fe0950246e17bc168a0ad497250ad305d94615064e8513028783bd41af11af68674067701ac81afe0d773a9b0b9e4324a30380c10273e0c082fce182c055028670d7f4360a19d019dc06ba06b391138617030ac0c9c90410bb309aa4dee0265c2ecc1850336410b82c4c2e793a701926090c87264e9b111085cf219250c908c8e42fa018900cd218fa188e0624191d04864727a1ca51b1e0d960717036d81736895609090401424322e790c92910e46c7836a80db20dcf07238393c314604844485211b812ac08de025481199173684210715a1c591b1406c60374037680e540dd70657226fd09b09d0906472323d179e18c60c928638033402698274c12191bac8dd746c501b181b6e06d8037d0126131281212206a242a090c849e0250024290b9c90d10db3130925970401445526160105c84660216048282b885888368236991b1406c906db838bcce5c363c727c623c24c46448242412a424c42b28186c1626090c849e3759090b4567a1a890ce8068406ad835fc1236864e4236031b85a34192538a410ec391504864324a1b411b4c8d8a0364836dc0e540df70ceb04988200a22a930b04d8e1b1406d0322505c40533058bc5cd446982f041005103e07844777a2938149404662d2d04864b4b21211127c19124324a3699220086c903311174824321925370e1bb9065722e1c173485be4388a1c491b1406c606db81b4480941b101b6e40420a940a96159f0c1b0cdda30f9179411950d75062003108190919bc4e0219bc18f0187d04004485a26e9136e886e135d19ae02a425ce51bee844903649bb5861b84e88485a480ca7642e7917d6269a1c569022383b07144e3d21b186c5c389d0e288d8a036301b400db864620bd227da090c8b7702e7238ad1c5e8d8a0364836dc1b4c08aa4455a2258913c18c464741b41207a6ffa0e548e5a46c5036580da00e2b036f102a833a033b80d640d77061f23058bfcc7154e0b467e917f40bf60bb31b281d77072a472ba39691b140d8f06cb01b401b1c06de32311bdb0e11a32bc0a4206280643a1af11af48d7e433a033ac0cf20ce70342034bc1a0e1bc00e1a03bc91cec12033845040145cf21925089808aa4368236991b1406c906ed01c100e10072a072f837dc1c5e100d38271ac637d5040049cca23d9337288be2daf0e2b4717a36280d920db706d31918871585ce8643a32190c544646195c9c1042a71bf9824321925195c8b870299030dc37f28b9a4d0e2152109d291c80dfb06ded0ae28a0f025092d988bf8a0682432192516f406620cd7049885c3830dc2c5414a0cf5c1005173c897604bb83c2d089808aa4c5809cf82bf0b1e8369064c9110c22ae37b81be00327235fd0d828674067701af01ace18f3190d0c2a033201765372c321a098026ae09c4188a0de98529d0ce806bc0643a18a89cec14840c500c87435e235e90d7c86740675833bc0d640d2f068f06f002ece96071cd50b6f197506b206bf9a78898806bc82002242d115c045813dd0c874c8f09ee831514698717a6ed10d92044a06d308aa8715a38bd1b1406c906d3022a9115688972d27093f0c8488ab8200225b812de64aa18cc193a1af68cee034481a78dae422ad2d0c86d04238011281b1406cc2d19071946c50e3b8200a1104110c5a5223021aca090c86494657214c0170e066c4d0e21cc11b1406c603680362c0db819070931048643952395d1cb48d8a06c7836580da00d8e036f022a9320e4046089806494db4222a90b8206d046d3236280d92070803950397c1c5e0b164806832b9173685a40299066c8324a1130115486d046c501c900e540e5f063d84034195c85323245090b47ff81468091209170258181e8485a28d84efc242d1ffe05c044a50253c53d46d3046dc18a027c4313c2ce4242d128e4a721a0e867905ef035f864343ffc0c9c999342d022bf82e046b49365a8f970d9d0696509d80c56367104ec0d9b86b78643c6cb8365e62da338886d148bc21b180b78088632c115480d79063435bf1b200643a1af919de0d1e364504004485a22b8115e11e6203e89fb324d04ec2043057e0c3304004485a13b035f488ae0457811600ee21b060763a289c1d9489970d86011e514d61923069b06b6d0c68281a0d008d07433a019e435b68d7e33d506280d6c827ad14de047943402341d0ce806790359035fc1afc69e235c80c0b35ef152b1aef1ae60d7406ba435e49800240704004d77a2138a9646bb10ce80d1a20430d17026721388ad6c17c88c3c39e9144e1cf20c501ac62043099706058648c35b68634230f0c86435f233bc1a3c40860d640d7f33f70d2e4697a19d019d606b206bf835e8d3c4100112169aae440b822bc08b007710d5ba13b0357e1ab34d39234691a3c8674067781ac81afe06be34f119260d33a269d1a348674069b01ac834b4281e190e86be467783478d394699d134e99f6068d24a48821c1001350c840a03a406a5109d809a7468d234790ce80cef0359035fc0d7c0c87464326968cae4160030cc35fd0d828674067701af01ace0c874cf98c868d33a13b0134e8d1a468f219d019de0d2a0359035fc0d7c09df0cfd064983274302c34d29a7502760269d1a348d1e433a033bc1a540d7f035f0277c33dc321a33f4193a1736907f1b6f09fa0d2b86498ca7c13b04d3c34691a3c86740677835fc0d7c0c874d038c868d33a13b0c99c696409d809a7468d234790ce80cef0359035fc0d7c0c874643249dd189c63ce0f688a270f59090b4d098480c348c89e704f301480190e891b435e235f90ce8067906950341c13be846808f31a364d1f218d03432852c033a034d811ae14120f6809df469521a590ce80cef035e01ad0cfd468b413be8d2a4695a19d019dc06bc036084c28643c242d34328674069b035fc0c9c86280643a35e919d60d2f027c222ec12368a570234018d8282419250e540e5f333d0680035e0321d190c89ea04ff847983422342d0d0c86740677019e40d780d2b03610321d190c89df4314195c8c1fa2e18a38438ad1b144b2e1b4c66ca1a1686864677019e41ace06c208ea05d98643a32190c540c660bb3052c031a040e0cafc18a818d617660800896f03c919ed8c93120d8cf3813b0cef42de8663418d064341af09364670c3c7413b0cebc19251bec0e570cca05488378037ac09e014261be6152225800d7f03272269d1a3c8cef035f126c895811908657229982a4444406f9c1a110d0c8674033c81af00d8449e2196e065a2703105017370cc7195d04864896012610a621120313519be080319bf460d829182dd630fa183666ee115488ab42249608861f256604dbc242d0d789399433a022ecbf0c5b20b6541128b0441005115498580224882e8298822580a909896115506844343219d00cf206bc03610321d190c8c4f241b0a7a46432332c297419b0657436dd0dbc8d8a06cb038ac1cb4665a19d61a062d5a192609d864aa149e32ba0d7406bc061f21960643c1005090c858c0cb7065c0105c86c446c7236281b1e0e2b06dd0395c0930900d0b1b219250b6408fb078d216380ea0878e42e20225c1734968a45bb829986574395c2cc242ce08601d420942152210cc1d421a34868e468f219d019dc0cef06bf835dc0d7c0c3e4643a32190cc848021b7e128a1a6c0d7f0281218d0327423180944887a0445011100f1c8f07451f8403918360692481f0c3e831b062d90d788674069b035fc3016140a164e1d4208b808c703c321440c90c10050c928b5f0c1f820b9118c090a4c2ba36bd20948b7a06c501708b7b42b2809a0089a10bf12b0316d04864369036e8b67c10051b1c06d9041721190240c16a4c7ec29282a4415210a4c32ba0c50190d4c8f0c8788c098b685c3866c862b0321d13de8d7a46758d2f8200a216c085813a6135e13a2080284864455222ad089208962d1f04014455222ad0858083e105d051003140148427b4221c455c36992c24173a08028b270455222ad0894087f105d040142422242908dc405e0a2412b00643a3219189e06642e1f0d774c78233b818ce5a5e17bc17660c9c90850bb306ba46bba19d019dc0d7f06bd94ef852509af86bba33b81a8e5cae31680c864643a31a80c5205d94359219d00d445cae1034855e0ad30eaf420023ffc1d540ea743aa214400c6c18b6435e235ed0d7c86740677033bc19ce0d3606ad81ac00d640d7f06bb81a90103488da02af02d192e7e8b1b02e0214b0132c14120d788d7b4bc586be835e247146bdc28780c6c321a0d7897230d7d08aa4274242a036846161088006d1483804e08200a22a90da08d8a036201b84105c846e12b71077031890b08243244391b1e06d902422255809540b9b42a421c611b2c1bf21bee86c91b4d04aa0a910b9e456f26238179c178212ac2e6e173c8ada45f50ade835f0c87895411e88200a121918741874441f8108412148daf436c236280d8c0db70374036fc1bae0e3f024c21360094485bc030904e08200a121930d0049846dba36ed1b1406c906d7837580dd4184a121504440463024291b5e922f0db104864362236391b140d8f06d7838ac1b74090a4bee05ce85eb8612822008ab8485244d8859c19251b6e86dc46c501b181be60e2b037c0152117368cd714cf083e213704864362236391b140d8f0368036e811568442093108ee2c0f04864324a363928e08d8f02e1036e81cae10b34b308498866f018d8190c86bc433a034a81a6c09de0a0507324277073983480349ca3541de109dc3a7e0800890b4457811600ee207740be205018755213b83cc4242d0a320cde14f508d7031b023d92c38321a0cf235fa09e213ea1b5e86d946db236281b1e0d96038c81ca81c5c07292efd052c0c9d070147032381d1b140d8f036481c640e540e2e0394177e83422342d0ce80cee068d0359c2ea426ae185617660d825b8a0bb28bc7187d0ce7433b219e10ce80cee033c81ae80d820d6a0b71111385cf21b292faa8d960301018041c6e1782138c097e136f046216750684123704c80be20235c280c131827d424fc24c42958099017cd44d521884188c5e520d888d8e4a38236281b1e0726072b85a88859c5eac20045f240ea489da1d4d09db02770f2f874fa276c7794236840d434d91a6e86740675834681acc1752135504004235011a0103490734673a257cbc14339d0cec8674067701a001a164a761354935e0695034d813bc140613548d1a433a0339c1a540d362f27075c44ed87a883ab2276c7a3c10011216886f021c01cc91cf489db073b2132014ac09aa480b2489868d4462428142778103488da0a0308ca094508f7422f1756834024650bb6c19d019dc0cef0359035fc1aee06a42e7f06b24ba8a19d0a53410a040d45b5068f431dc8d042e790b6205ce45cda5a890c0206020bc1061a0bc1090b4bb685cc90d088d0b433a033b81a3406762ecf06804683219d019de0ce7068f026a9080084ca0837858902ecc31dc2f0410011ffe08d6047782069154c056842cf02cd90b38865916ed08f6447ba11a4b69c305c2ecc17f0b80c242d0d648d67433a033b80d000d0b2e6506b246b3a19d019dc06ba0360830bc2b32422a20de09ab425f081a8b8d05b880ad48569461f22f18b8dc15211be68df746c501b242d260da61157091b4901811a447b4157840d433ac0d5c168616ec2cea0800856a42b4a5c79154c055e20770bc605ef85d9833a033bc0d6406a42e3d05900fa3056a42b4a15481576176617f60bf70bb317160eb10c5e198d0a9f0b6d215a92dc492920d4506740d0905c108e909aa432724a4868d436281c565c0e0c9286c446c7236281b1e0e5b072b950482e085cc8add070182ff05d9846788f686c78e578324a42cd0b9c8d8f0715a42c11b140c5e03950cae85b3016c477dc2e1c5cd4395c195c8e2e2b870dae06f5811d050bc5b84b71452a035d412190c928498425602e28114c8cae45bb8446866d906b86bfa1b050ce80cee068d04691097c26ae0b1c0c1b2da3063a0cd908cf10350c8e428309f786778d06846b022fc839c2a7ca19c16c4b5e41261112c22aa2c24369a115692f015ef064e460d16be8485a35fd0d848674033c834380d0c091b49018117849dc313caa34221857bc40d115b48d8f1c0d044c11550df346fba1bf11b1406c906cb036dc1b4c0718205516070f490c1b187d113e173716a702a425709141c0c5e191d06494293027cc195c863a191d064943242323d197c0669195d06740677035fc1aee064e460d0c3e86bd8c868485244d881a458d441741005090c86c406db820b910fe1262089422aa09a20aca10bf048646dd0371822281262080284864455a1b410da28da646c501b180d9206c406db81b840e540dbf06fb838bc105c900d0b380126114be08de257704864324a23182cd084a105bd015210a6032ba0c9284a245cd214a0887c262c155e211e0c52176616f432ba090c8896052f012611496152208983d1e08008a9602a603e390f3485a0460d816381ab6939a187d05e64a540d6b82de10b38200a12190e548e57472d236281b1e0d9606d7836380dbc082e424c2119011bc241a090c901d46c7836e81c5c0e57024c240340b882e6e090c86c446c7236281b1e06d020270b77195d104a090904004b11046c50d7886be433a033bc19ce0d1e09ae081a8314859c83148321d0d7c8cef068f106f82c907bc86bf219e4683c446061f42c7919dc355a207e1af2105c86c446c50366c435c1b24717c16f08bc410050e548e5746c50363c0da00d8e0455a110441741001121695b34537856e42b9c840a0437010e00e9008060405857c92bee85e2030514698987a19d00d780c87432c139d861785798261e86740345034680d2206bc026e0321d273a8628299d0fff05cf817840c3013d3433a035fc0c9c91d50643a55191af686be4677033bc1aac0d77068f030f92116145a05b78b1e82e7242006574480d0d088686433a019e40d7806c20ae28c87832c120d86178302ca7742e1c5cdc12190c928a5f029801261195c86de46cb0e5a86c5072a8200225bc0970073604070186095c410012b5a8404040702e981754559a2b4a15aa0605959f820022018101614a1030b15668200215281014080f02e901750a7dc484811ec88f74acba22e80c2c56161834193a207c1a4a2b08958b0a81056410ce8130f430514a7869d81af014f48c87452d9200865b8529d0ce806bc0643a17889cec55aca74c242d2b0292e2240b15020617819392aec8c4e0987a19d01a761299053d22968a1f4321d0d788d7a46bda19d019d60cee03420361c0d3c12ad14f5040044070203c1816121226bb04004a9f215282ab814e944b7812e00f2415234a9415558200210240e9005d9490901ac926fe23de080094e944b7812e00f2415234a94a296c08bc1399047ba321d0d00867406bf94ee8643a1af11af486740675835fc1b0e0cba0c9d04004a7da25b812de04b8039b01e482a4695280a94a296c287e0d7f03272313c190e845e2733136b11ef136b11ed0cee034709ab8a668a7a8485a24d8148e08f74a5406808485a5454190e86bc46bf219d00cf2068406938341c123688f6452d0252c2724313c2a0685340a540242d0d0008f64617819390d8086c24675819e40d28068602722252c48dc33186574477d12168d7f4361219d00cf20d3b034314c88200253b50814074802eca30bc0d648d67433a033b80d7806c10643a313c32745398a74c23d911ee845e240b0400440d2302c8f4410011216854c07cb8531129928c4f0a53219d01afe064e452d8533414f4893602900148811ee86814683233ac19de0d16068f0261c4d5c1a7919dc068223d3130911570c4f298d091b452d0a7a8a58890b86338c868485a321d0d788d7a46bda4e650ce80ceb067701a101afe06ac034f0117812368a5a053d2477d0cb8166a294e86740340023d9185e064e4361219e40d0c48160ce80d7f23bf068023d30400483c881a82c90f8b8593873285cf817400ba205d205d301784271c11de08f4023d928f408d602002242d1034945a0437010e4185e062907ff8321d0d788d7a46bda19d019d60cee0359035fc1a9e0d5606bb841b10c9c860a030c02c7916de2bba1ffe05e409c1a321d1af68cee06ab018600aa80552163d06c446c7236281b1e0e2b072b9044826b10168643a30bc94a44a4832742b1c56d4321d0bcc8d7a467586b6883888f787ff82c9c164c3e9a1ffe0e8642cb0e8e8485a3ffc0acc14380a28224680e648e8e43a222c9c9fb450d92878144a02002206927a8339e11745116115493090e111050173505c417350fff0a1f23dfd1d548f7b45939424833a13398485a486c48dc242d122e121b08ef122582c703058a19c10012862142b1035056a488b8c3e8673a19d00d0006a2035e0492023d45000a14c33ac6a7c3219190e8bca0a0104dac23d41001121693f6428c81468146e0e7b024484ccc282a91b1435e219d019ce48ca1496128a2670040046738206928000c864643a178817941402023d21a0519d6067a067b81a48106e89b710fd131109c90b3e259310f20ad106be46bf233bc0cf20d1e03520341c0ad0935b0260918882002242d1ffe121b08ef04895086c086e0437810e01cdc073e074583a390e92074c0617825ac27ac047a49eb84754190e8d7a435f233ac19de06ac0352015a10b3c1672249635fe08b813d2433a01af08d8c349c1afe11d503272321d195e060a06bd235ed0d7c8ceb0677033bc0d2406b606c381a781a3c06a402f3215a112f40b3b023001cf127468a6b053784059197484dc05b701ce509dc08870525013201cf48a2708512317d1c8c8e4743630363c1c3e05b4216708f642cf04ded1354865c04e38a7a8617841a9210a193a0ce81aea0d788d7e433a019e40d080d072709090b49c7a1468146e4ca60c2c49120800890b440b022b8115e048c03b881dd0953419d00d08480e240623de0bc80bc60643a464861f419d00d780599190f0a5f26c306290643a46082cd4100521668d8f06c7020b9088208ab4368236991b1406c90395038bc858c341919de0d1e13570d8b436306d68455222ad112e489e089420ba1b1c20ba090c848e047392d9833a0d1a846b08f6826089ab899e8400833a068089a8229ac26a88ceb06b3106a8340835181af4124811ed04004987a19d00d000d1a035101af0253205684643217651acc8d6a4675819e40d280678098a02069167c107108f50ceb068d89ab868d09ab833a034680d780c8745e509ab89972349d0ce806a202af0568898a015a10d488cef035f11b182a901001261e8674034001af025320c8742eca35991ad48ceb033c81a500cf00aa6040d2166408f4884a042704e4820021098085013920c30223e0ce806b220d506740d2104a24368a1b186dfc18a03274362836843ffc0d580d5f05bb0b368324a36dd0dbc8d8a06cb0396c1cb4100d065722ddc66341219115686d04368a36280d8c0db70707012610b782bee21d61b460d02046908f3048642770221c115686d04368a36280d8c0db706df84ae424c41a110d0c8674033c81af00d840c8746178196832741005090c92cb46c501b40115688aa42208225c089404984417236e91b1e363a257c121a138e26aa0ad08d4a433c8347c4d5c3ffc0d5c06b1030c017002d0419d01a34269e1b6e06e1024c21710112e256e0b78128a14d6095e0901a342919d60cfa034a0223c80b41af919de0d1e134f090b452d014d01236893719750ce7433a12998909047a85ef032190d788d7e433a019e40d080d07090188f682530a7a840d2233c48dc1af017bc321a17bc0c2a0643219390d7886741aff081a4234822e848dc1001189c05e405e5049f824ec9262040d2213c0ad086a24352219d019de0d7f035f12788673a19d90ce80cee035e01b04190c86640c9d126b433a01a101afe12030327223d91a0e867906bf0199064341a000d7808f646432480d0cc806864327219e4361449542498895f045d023dd0d008682433a033b81afe069e03272333853d4242d14de124c449b0127011ee88374340a33ac33d449190ce806a2035e015a1167c321a12168684240b04004485a17650d648d6746b5219d019dc067903400342c0cf01203047b223dd08bc091b4467822fc40d41b410da28d8a036301ba01bae426e0c6c2d1a190e85e20bb3058615ef0886093106741a4f090b4901823d911ee9211433a01ac81afe05d94906121083422342d0d0c86740677019e40d780d67036111d7830b11de823491f886432321d189c0c670c9d0d7a46bda33ac19dc0d87034f047fc08d2246e18d4321a1216895f04af091b832c064e8485a24d8126e0a7a452d81939189c44060d0006a2035e03219190e91ed46770359c0bb285e4059f05688485a342c1236895f022f08f78673a19d90cf086740677019e40d7806c106b511d78617864e83402341d0ce806790359035fc1afc05d94643a30bc189c193a12168680035e023d9190e895f03148246d0bb28d0b46770d6785cf241f50c34462a0ce80cee0359035fc1aee41d2173c8aca042fa2fbc58b42e7917ac46c20b58056a435121a910ce80cef035901af80bb28629190f05ec198d0401461b82c590cd8842e02d30acb86278cba84c582628294c1840131426fe080086760347041bc40d4267c50bc33b86bdc192516ee066115f70b9e42ab02b7915b4918f05f505e082eca19d03594296c327444446bdc31a82ecc313c643c2e7915bc8ada45e702c282be417e0336445fc68d42d6c190c918413570640468f233bc35f445f86bd419d035e41af10ce834da19d61ab20c928c3a20fd0611198d055605630ada86d3244010d920b77071785ce8200a457d0b7810b342e72363c0e2c8e2f46c701b640d8c06c906df83698094488c60417210c0114c842c0909040142432455508600866041723639226a0d8f06dd049882432452020940b9b4242238ad1c5e8d8a0364836dc1b4c0498425488a68243219252278049846dba1b791b140d960715839680b9c8b77221f0486425602558114c848443692363c36cc19250d888d8e46c50363c1c560e57086790b3821508aa8324a36dd0dbc8d8a06cb037cc1c560e5a02a42173917368b7721b7048644ad043690a908b77037e217391b2c1c620ad28d7746770d478215017104adc1765182c30fa19dc35de207a1262170e32ba090c864946dd037d81c5c0e570859a12611736895a05c5015210cc432ba0c1432ea090c86494368236991b1406c906db81ca81c5e0498465722e285cdc15a513548d4a433c8d1f8243219250cd210ba195d0532195d06c61c1d04864324a43480b9c8b9b45bb8436809308db7436f236281b2c0df3072d0152119ae32ba090c864945c502568195c85484395236286f9c43182434363c7174433024342e6d16ee0b8a195d06d206dd038b808a8849842560b9b8715a38bd0e308d8a0364836581b6e0da6037e0126108a889570a91072a472d236281b2c06d0036f0429c22a438b81cae100d0b9d0b9e471b0393c0bc08c8e42fa064884e7237591b14376a09581262090c86d206dd0404422a413f10de48de746c50363c0dd006ec026c04de852b014385034100112168458040d2277913be84260214018b014ac05e6480b2130826b42f2c4d5c30bc20d630fa20dc383a09c08bd709bd0d67467706c1854784035172e872a46c50e2b832f0c2685c38186858b419d01a3426aa181641a618164182173c8bce02f506488617906c820024014485c10684d5c1b186ebc13244d541b1838b41b104174302c82b419b83274302c82a4339d0cec8678433a033b80cf206ba0360835a882bc1a111a168686433a033b80cf206ba06b381b08185e064e4820818582ecc242d1ffe0f7f123705c4093105c402de04988243212c812ce12621b5e86d946c50363c0e540e2e08068b9b8485a1230327419b80c1430fa0ce8356e19d635da1b1436de0bb2881a46b5219e433c419d00d78321a0c6c281a127e173a1cae100d205b040146c701b64105c8470090906d206dd038b8115688aa424322e6d0b9c84ac02500498852f849886c506c4828902ffc4d5c1484143429ea08028d8e036c81211121484700232082e84eb04e4860d029184dd436e811548897093104984224082e84eb89b6880086498200a36380de00de70417213c408c813ea1034891b433b233b8685c19c00ce432ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18455 22550 == pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18455 22550 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 36, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 17 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scIncC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩, ⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scPropC 11 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 2 (by decide))⟩, ⟨(sz.scPropC 12 3 (by decide)), ⟨(sz.scPropC 13 2 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩, ⟨(sz.scIncC 15 4 (by decide)), ⟨(sz.scPropC 15 4 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scIncC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scIncC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106)) (b4 : f 4 = false) (b8 : f 8 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b55 : f 55 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 16, 41, 65, 85, 87, 90, 99, 111, 113, 121, 123, 168, 193, 207, 212] := by
    by_contra hno
    have : (pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b42 b43 b45 b49 b55 b56 b60 b61 b84 b96 b103 b106

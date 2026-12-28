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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42334217805837))) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 79724190736521) (leaf 97316511015053)))))) (.fork (.fork (.fork (.fork (leaf 97316511015049) (leaf 97316510998665)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782210711)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119309428007061))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547)))))) (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))))) (.fork (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628540137479))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005875364007)))))) (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 33538124898317)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739076749))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 105015105904783) (leaf 131404458746027))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 64324987412501) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 65425170161715) (.fork (leaf 30239992635415) (leaf 65424633258007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841239))) (.fork (leaf 135802505322675) (.fork (leaf 135802505322647) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125705) (leaf 119310502109321)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132727140421)))) (.fork (.fork (leaf 44535388872717) (.fork (leaf 59929625468997) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939107644646129676) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 61029271347279) (leaf 61029271330887))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 122609573945547)) (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 131406606491847) (leaf 122609439662223))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))) (.fork (leaf 62127843418185) (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594038632592) (leaf 46734814781461))))) (.fork (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 1761367))) (.fork (leaf 47834326425623) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976533143))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418591)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345474265)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 15772442787) (leaf 16309313731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)))) (.fork (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627415068771))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257))) (.fork (leaf 70926084202577) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332411))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))))) (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227361) (leaf 4292897)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4309349) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424073))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4555173) (.fork (leaf 4407719) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4555183) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4473273) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4473285) (.fork (leaf 4538821) (leaf 4407751)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4506061))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4538831)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4456921)))))) (.fork (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))) (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4473319) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))))) (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 14698086424) (leaf 123155503644696))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 15033172027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 37716295688)) (.fork (leaf 38387613732) (.fork (leaf 38924746820) (leaf 39193231434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 39730249820) (leaf 39998783592))) (.fork (leaf 40133034092) (.fork (leaf 40535769206) (leaf 4964915))))) (.fork (.fork (.fork (leaf 5046879) (leaf 5128809)) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 44162933309)))) (.fork (.fork (leaf 5472915) (.fork (leaf 5554845) (leaf 5636775))) (.fork (leaf 46981849669) (.fork (leaf 5817021) (leaf 5898951)))))) (.fork (.fork (.fork (.fork (leaf 48458424905) (leaf 5980881)) (.fork (leaf 5997267) (.fork (leaf 6062811) (leaf 6079197)))) (.fork (.fork (leaf 50471936591) (.fork (leaf 50606170703) (leaf 6243057))) (.fork (leaf 51277341265) (.fork (leaf 6259443) (leaf 6324987))))) (.fork (.fork (.fork (leaf 6341373) (.fork (leaf 6406917) (leaf 52619682389))) (.fork (leaf 6423303) (.fork (leaf 6349397) (leaf 53290852951)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb10ae8876225c5308010b91824f42a7a2fc916e48a3242b021f21045a828ac125609730fb987fac17d623c897e4c79cc16e609730bb9827ac183623c98b098f72612660b9296e4ceb2412e6090b0ff58e024172616f11f64c782c19e617eb1364c24cc2c253ac98405827ac2de216131c04824cc16160b9306798286a51933549132487ea42ba21ef104058282c12e617730ff582f2c172617330af24d5263a121f65132485b2413921ef10f608302c3ae60af29324cb124749309730515827ac449308b50be68584a58931d0904858d022489308010e848337414d61e6b0ab5825cc2ee60cf304058742c11e638090b7887bc417a21d890f988a6263fa2158098c4c216c18b63e898a8d82c6c11761ebb1d904ea2616c6162c9544c784c147a0cdc9144c2c343de93c898b0882322591309730f254d2263a1238090b7887bc462120973053587fac19ba260910844ec2612161d0b0585825cc2ee60cf304f5879ac14363d709484c2d0c5ee13109865888fc2421316130f0985c8c6c131e6305c9498262bd61deb0eb985dcc3c360bcb1ff88d02619621d889204c558c2c2538098e8487ea42f521d889004c234c17253ff18e8485b243d9215e50ed282e4c2e46301091f8c202c145609eb0b098784c6de217730f3583374127a17cd045a4dbc63a121d0b0ec487ea465e30bd10f7848bc63ce60b730479825cc2ee60cf304f58306c2ad63d709fb8c7d0c17252f7184058782c12e60cf3053587fac2fd63d71866e8784c6ae31f4312b8c5c8c172539718e848202c13d616f10f0987ea419461d89066e8742c2ee61e6a9138c5e746f820ac315184d1c612e61773053587fac3dd625c09038c5e742a6a1fa10fbe85a324f63179d0b5e886c2576309ad055a828ac125609730fb9829ac17d629b1866e8c6c619461e1290d8c26f42c653eb1860087b0c2d1a09b305d082cb43a6932b18f918574a45631d190a8c83292596308430a8c87f624963080105b982e2c61633ec10ac0482c63f321e849f98c5dcc3bd52f31864987bb418661df49d98c5e7416aa17b50ada8f8c42afa083c9a98c33744a63097305354e4c63b4a0b929498cc4443bd531318ab18337242631f230f094f8c62f3a17b50ada85cf42a1a09f49518c23f4136532319fe88562a44631dad1e18c584c48621d589a18c204c4863178b0fb982faa50632fd10af54c0c612e609ea9018c27ac7fa309730b654bf463ae609aa9be8c324c2b862fc09de8c310c2c652bd185aa858d42b6923d18b2d8804419361eed12e8c7d1c173939d186008fd4413da39a105ce87c6c168e1f470b8d8336c16360c9b0fed8596c145216310ba0821842ca209a104844fd4618020b091aa8821842cc217410b8d8d6443e3615db04644d5461612225115208767412121d470fa38546c19361edb0b2d8a9461192325186548594244a30b09064989e4411921edb05ed8546c2d361d470ad38be46173a1eed1f0849e46161209a90b548594447230909052d8b6463e360cda9ac8c324c1236171b0a8d87c6c3a8e1ea71f308e6826d230aa10aa849a4619261edb05ed8546c2d361cfb0ea38569c112a0b9d0ece87bb476c120918584856a456c208950f76827ec173a169b046348c46196a3d118f7585dcc3c553511855089446123a1da89c88c3374522316830be14c4462ee61eea9088cde0411913e118f0e85d4a5c230b0906498576c2df617470f538e68411921d9d0ad485474112a2811851985d4a60230a830ae94804616120c93042d8596c2a360c9b0f6d82a9c3e8e08c90ba9854743b3925e1865a8556453c3152b067987e2a43c30b090649832cc574217529370c29942ea53ae1858d85c1a55c30b0906498a584173a1d9d0f768ad8411921edb05ed8546c2d361cfb0ad38225476c31eb30ba94ad8616120c930a8e856a42ea6089505538546c39f52961963082c2262c31f1b0ba3485864cc20b089f30c76743dda36618a8e85d4a4cc30a5b0aed85d1c12a208c904d48767258c31d470fa38231c2a360c9b0b4d87b6c2cb609fb0464825443d52089495d0c2a9c2b4e151b0b4d8216c17b63ca104a84e6862e8e1ea718d0cd804173921a18bce85b1c3e4e083d1350c5c4c12fa08929550c5ce42d7622a18a8d856ea794309a904644b28616120a5b0aed8c40412a128a184fc829ec3cf6151b0f8d822ec13763b21846c82f62564316a505c285812464308010e84823442b0217b90fdc82c84114209a30b5282cf45a020a1905ac4e8863a7a1d589510c7d0c758217c29110cbb042e0d3c21841c87af417b134218f35890862ee60c1a9c10c7c546c021e9d1010c2a9c7f83151b0ea34bf0617a616429be0c78741586168c9de0c25cc2b16155899e0c740c658123c18e81883027b83179d0b9e82af4112525c18fa189b02738308011a008742263830ac10eac4870616361eba9f60c32642ab12ec1858d82d1a6d83091b0ba049b063a062d409d60c2ecc17252ac18e818950265831e7305b9823cc12e61773067982bac1836156b1ea04830612161d0b0585825cc2ee60cf30575879ac14363d418fa18b5061726304112a0c2d0c19b939418e8487ffc3fde1d8890a0c247411913e41848e827b4119136418584829a43cd208c89520c7d6c19b6151b0f8d82a9c2e8e24419b008767270831d0904c482e4a60830bb3054185f0a7f0309730ed54be063ae616ea9bc0c546c3db52781866e8ee062b02156b0679823ca4703097304f58584a5b030b630b024d6063f920b9c92c0c7a9c6c02368094c0c30042e360cdb0ba0821c412113681852d8576c2e8e2a818ea88554416121d9d05ce826a4105208c89c40c7e94119128818a8d8246a61030a450ffe875627e030c250ac2857926e030c010b8d8336c1212150904388f406126217409680c5ae4127135018ac1858942bb139018aed8a4062aa231018f4882322420308c9044885d025c031eb90b6c4d80660020c929300c30042e36087b0f3d85d0418f20931057c4d0062b021d8905b985dcc3a1530018439829cc2ea5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cd584008be54152a2755197287da411d20a4f1c4a88a546aa92755840083204112e0cdd1484829ac7fb21ef09aaac200465ca1f6904748293c712a32950ed282f4466721ef10f098202c44ab09730ff58bb9258ab1e1304f5857ac12e61d730ff58786c2ba60b9297cac200477ca17690fb4823a416ce0a4f1c4a88a54652a1da51fc287fac17261f230f098ba5617a233389b4aceb643de126959d6c85bc2752b177305c587562652b36650af248a563a1216c90f1287bc4454a080a9c4ac74246a2a1e1304f585fac12e60cf304858792c3c161d890b78856943a5209389a8ac7c8c702a0965115287424101616f10fa182e4c10360a1b0eb9833cc12960b0b049c874a43b1124158b1985d4a702b3f71140ac74243fd60a1b04b9833cc3b960b0b11324ef96100236e505408225c19ba1f430535879ac12e6177304f58306c7dcb1e131772c7c8c172536e596728cb924dcb16f10f7882f44681132e58400856043a0622f09672c20043a1209950f4f8919464ca1f231652825cc3fd60b930ed28d9942bca16c90412828943de20c0b0b05875cc3ee6168b0bc58b9963c321d589b32c2f2c2ee60a0b19784a99664321d509932c7c8c58c922658ec4856942bc92c6598d28742268cb1e630b09491963a121e1304f5857ac3bd6333904b9875cc2ee6090b0ff5826ac17960bd10ec4856942bca3f7104e982b32634b3ca504b98202c2de21f4305c98286c19e60b0b1a0448a9612e63ca58ff58fdc2594b080b19784d296100233c10ac04e296149a1d1e9452c793414cd30a58fce8217418ba0a5d0b2e830f45c722f71117885bc4578a16b10400874242b022b450bb0833843e860ca30fff8784c13d615eb0ef5825cc3ae61773053587fac3e5616ab0f7589b0417260a83046185e343eda177495e2c7ffc127a38390f09877ac2ee616ab04618255414aa178c90e2c246c2e36151b0f8d8751c3d4e24409562c2d645a0132c58f0987d0c4a513cc5949482e4a598b1e350ada4d3163c260b3d0af5875cc16d530c598e087bc2418b1fff0f26859342cbd37458fff8585c169a171695a2c74243ffe0b3511c2885142b120a670b8b8245c3c9a2df890a2cb6144f0a2a450400856044af21e729522c5744688932458aa88c864110d3c4590a085672588b091d0ace4d1163ffe2f850ff78555c3bde1e4d12424fe1612e6339897c2c742476121d8893c2c74243d123b0917b88d222470b0b8d0b418e6125b0b080118c28ea142b013985855a8f4442f8531858f39825cc10160a2b04f58892415e13a8590028ca12550b1d730f954ca162c261e130a9e8a01475b20af09242c20043a122df9066282b143d8a1de706448e6646a0a31b104f5825cc3ce629889682c74941451350591cc820043ce6158110028584c3c260a3d0a9e8a01415e20c0b0eb982bcc3de60a4b0f6087b642fc13805988c824e2500b17cd19344c01653c208b49002c2fac2fd61f73067985e2c12561e0b045a8ed641832223096fcc20043a121fff1d848bdc469120b610bb087d8411c2176705f38745c2e2e0c9704cb87d0c3ad22d7905788f5e46ae21e130af582fac3ae61f7304d5824ac116a0bcd04e64f5e674921fea96bcc274452f2257984b98e5e613d631b094bcc792c3fd6357105c98784c3ea60a830af5877ac17d61d730bb987dcc14960b6b0f0d82f2c2f16092b059e822d42bd21dcd04188279c71721d650fb28b4042ba609d90bb68339c17721e110a92822642bce1e45145087e8c2c4e1e27058d87c6c3f0e096d1cd04e2e62de20bcd1dec8556413a62f398f1c857926e731f4315608ece668420b92959cc25cc15d5333984f585fac12e60cf304858782c487139398e848f8e4158a1ec5194c4f8e616862448971cc20043a1216810ba887d4413120c7704bb8b2a25873097304858e022487338090f784e0e6127a163d181cc784c407329310be14ff6612e609eb06668784a4fb31fa5186c4ef6619461e13141882b3247b30c011cd087c6c2e36174106088754410b6165b0a8d8326c154e1f4718d04eb662c161f730bc58756245b31d1b1e6cc2c6c16b52cd98aa8875443d223c889c6cc2a442e8128d98b8d85d0261b30b0905c4879c466d12f5984b98562a6eb316b10b7849d6618321d589daccde6410012b5984b98202a66b321590eb2895643ae6166b1560495661816162b0af5889242de1215984008f86412e6080b0ac5828ac13d63329045a8584c19ba166b0ab5875cc19e6094b0479894642b0237998be68c70415e13b998eb98762c3ab133998ac587562473309730ac5827ac6b331e130a9e8756273332e990f25825cc14560bd5045a4ba664a3208b5049587dcc17d631b0994cc295410023e1904b98202c13d633290f09833742cd6156b0eb9833cc129608f30b2a85604199a0af10a9085c8412712519840082c8411420938988cc230c3e21211984b98f86614d62ac0970cc25cc1095361985148316c16361fda950cc228c172532198a8d8216a44331fff04d587eac683316ed0b664906619261edb05ed8546c2d361da70ad38d8042ea61eed0b194afa616121d51042d8316c2a360b1b0f6d85c1c119209ed0efa487a675c20c5a9f74c302c19620cf09b74c2c2417721e110ea88216c18b6151b058d87b6c3fb633a904644a3a612160b0b04b9833cc13d60a1b0f0987d0c15a60b9299b4c300416123a690a8d8216c3aa21551060887a44152208c90ba08576c3e36171a9d34cbea416112a698f1c8556264d308b51134c54ac19e61f8b0eac4d1a63ffe0bab06358230c103a082c9034c25cc2b161e5897d4c7b6c187608c91dd4c24743d221da899d4c27b4145123a98eb285ea47012150b0eb9857cc12961f111680486a617d61f730bc5879626d531d090ad2825943b121ec90ae948aa63ce6097319944b2a652120af09a54c5ef42c2609eb0bf5825cc19e6090b0f058dca6701216f09394c2ca42bc93b298ac087cc43b11332984f585ef42c253d298bde8550c2c26252985c9827ac525309730ff54c4a62b02) (ReplayFast.packedGroup 6 0x1e6b14ae8756267fb1d43066e48ff6183628ec9efec33743c7a17c29afec79cc16e608f304b985dcc19e60aeb060d855ac51da39109d7ec5e741536357d0b4d8280c18061ec7041e493f62c7217e90f6c4a3f6146215cc987ec242c3b1120fd844c891f43d620c049bbec2c6415f1277d8fe48232276fb16a5044c8d9f42ab20c230b11894f26afb091b0b8d887142a361f1b059387a9c515a39a09b3eceaf41001267d993e8295c2b721656993ec76e417721f4e9e3ec7e5c3b7214f69a3ec56c42b01247d8b6587b2c12e61d730ac5859ac52ba15589bdec2004156208b10ac08e7043ce61fa9141e4b6f63ce60b7304b985dcc10161d0b1b94486f62ab22f59175ec552c2d9617b906024eaf62ab2158b04b9879cc2a9616cb1c9e4d2f613ae1db904574e2f616ae1db90f174c2f610021d090fb08238414ce15e70edc85b9c113216a51e9ec55645a02353d96448562a4a7b323105024e4f62f7215810ad883012427b153105144f8f63de20bd116ae4d8f6101625311b6e4e8f612e617730fb9829ac3fd61eeb04958fe72487b0a6b18ae8a0f612e62ca4981ec22842b01203d92b685e2a7fbb1ee310584bf762f3a0c6d05ce87674515a33dd86018280c10793ddd8561820f25bbb1d091b6e8a67473bb090b0e85825cc2ee6158b05b98f3726dbb080b0b05825cc3ee61e73116ec5e2c79bb1559166ec200415323ec11c6ec923419b928dd8f71820f261bb08010fff85ac43ee215810b2a822d4179a335d8b668273419a616ec96aec5bc43de20cb11cb64e5763d060cdc94aec27f46039315d8e84829ac3cd609730bb98202c3a16299c952ec29ac3cd609730bb982bac18361f43199a8a88250bb3ec10eac8817617d215809fcecac7451da0ab5065a85f0c2c7a3b1c99cec225439f61efb0a8d8326c725a165b0ea84a6763b123809065885bc27d3b0bd50ac04ba763ae60bab061649a762dda15cc9d4ec2004156a0cb5178e8595417aa3b809a4ec58f43f7a0cdc9c4ec25cc3ee60a6b04958bc727e3b084d062f4bc76156a0cb5052a8ec763baa0cdc958ec77f43dfa0cdc918ecb47411ad3d1d8bd1858ca5a3b1f9515b682ad451da292905154c47612e6090a908ec307412e13e1d8aac82e4c5252158a930ec546c3a8e381c950ec324c1236171b0a8d87c6c3b4e1ea7120a4e076183a099c940ecaed4180d301d85fe83372403b1f310b784ffb63e361ea697f6c324c73420b9d0f8d8751c4342151b0bd18b7b6154e17529af6c59b418da1df69cf6c78742b3929ed8f5385d4c2e8e38749f76c5d6c3af609710f4249bb661da28ec9d76c8a9415d52aed85848324c119209a90a8e859442ea61eed05884a3b63b663ac09876c7fac183609730bb98562c49620be90eac4adb6171a1d8318b648db615c609b29eb6c7cc42b012d6d8b8982c143df1256d8fb98582a72db16b10fe88e70262db1f951cc2485b618da27ac9f36c23242d2215509b36ca4342cb5266d8ea8887a43de92a6d85c98560c5f59226d8e8487fac14360973067985c2c16161d891c0482f443b912fad8f918b1526f5b16110f7a49eb64b023bad8ada8aeb63e36160699d6c26442aa123ad8e7d87bec13f6151b064d85a6c3db6165b04638aa027d5b3c0d04974bab63b0617c29b56cbe443b3926ad9e568225450ea17050bd185c4a795b0c930592873e42ea60ae30b894a2b6192608930f8985f4c196617529b96c25cc2ee61feb0f7582e4c465b15830be14f4b63bd616129696c54245b2225809296cd6342e81392d860082c2412361edb1f16c5d043fc208c89b16c2a442aa1262d862c854d43f412a2d85848576c2c763c2d928882322585b0c0105848754410b60c5b0b2d8546c16360c9b048d87b6c18760aa70fed87bec3e8e17411b008873411921fa50bd88eea2439b0b090649858c4459a0c290af68225410ca17529166c324c1452159d04528f842499b1d190faa87882519b0ca3066e4c3362bda17529066c2c242d2217a504648749411293b4d84c8878ba569b08010b4a826542e3e0acf04168760c171a1dab159c85f0a429b0b3d1152875aa5c9b09ed1cd04d93618020b09055387a9c2b4e151b0f8d85a6c3eb6171b05ed85d04119209310bd8858225f1b0b091b8087c6c2bb617470f53823246c022d8d848e876726b1b0b09048d85c6c2a361f1b042d8e4027d1b1eed0ba94ba36548209089b46c2004511a31b104f582fac12e61f730f3985e2c491b27590ac04e236194609cc9446c328c3c260beb0fb985e2c7d81370d8526827ba4e1b17eb06798782a561b23110be14cc362f1a17730b554f4367f0209ea9686c5d041236151b0ecd87582521b0c9b0fa34c43613da23d09086c3004154e1ea70a8d87c6c10b6171b0ea888836182217409e06c20043a1239b50fb28ced45cea0a810bb082384112e16010e808a7d47bea0a3d05418cb127beb3e1904b9827ac3c2608d31b9c4a7d63e862cf51f0c825cc1516158b0625827ac13b21e131b9c8228c5cc92cf58fff87e74187a08c31cbc825cc3fd60b931ab88784c58aa1deb05f585dcc3ee616ab0f7585e2c2f863a2115a287db42f19217585ce880842ea52e759c048242c161609730679827ac143634750f094b1d611a636089a3ac7d0c3a062ee49c3ac78743b39287585848324c3f4a0865046485d4c17b6169b0ad34aed62a360aa699dac20043ed208e905b385c04118623a89cdac20046d6a09010b80859742aba2cd49b5acd2d4556a1d031f9a4aad6100216010e808c29416862cd49a5ac2004152a15010f808297412ba3be49f9aca4242de21ef11e9a8574416863434999ac560c1725233597c08292a7a6b24351d1a8a054426a09731f0c82a0c794921358ee5827ac2bca1e130ed288022746b1ed31e52825cc13d61e13051e8dce2686b3ad51972490d63a12303514748d022606b28150fa182e4c5baa17231f0c825cc3b9633290af2856945f092dd58f09827ac2bd61deb04b9875cc2ee6090b0f0d82f2c6d5215e49d6ac20042e021f010e818a4246eb1))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39ab9e65879645be6158b14948e1025d570801161582a04112e252b04dc879642b16178b04b987dcc14d61feb05f58784c2c262b4b13a94dcae101a0cc29395c7fac183609730bb9827ac3cd61e131cf98584a4a573ccb04dc879642b16178b04b987dcc2a960a6b0ff582fac3f722bf3164982e4a58571d0319658d72c13721e590ac585e2c12e61f730aa587fac17d61fb917798584a47972bf305c94f72e3b3a3fc10f6d4d72e2bf23d4b16498f94a539709b90f2c4c72e2b16178b04b987dcc3fd60beb1d65c784c781616129965cf32c137239929e65ccd2c13721e591265c562c2f1609730fb9829ac3fd60beb1ba5c784c2c263dc915a5c5c8c73c5334b84b787914135d3d4b8e848e42c70122c4b0f3c859e4104a1e130ec4827ac2fd6097306798552c3c161fb90458833c258972d8b17c58258c661609a504b985b2c7f171eb104824be2e12de1fb90aa582d2c12e61f7304f5825ac57e52d8b9b4587ee42a961d4b04b985dcc13d60c1b150c8784a6d171d091985825cc2d961feb05c98228c3c2615eb0eb987d2c11f21dd10ec487a9411620b63048249c2e19260aa70fd38bcca6617080b04f58784c2c2615790ffc833c27217090b0e8582c2c12e617730679827ac3a960a1b0f098584c3f723c0b845189d4a58173f830b0e8871248171d470a8d8e9a25017165b14d94c02e3a160b0b0bb9833cc3cd60a1b1df9c95c419b92bf38f098584c15461663066e4b7ce134a096311c08fd4a73e70aa30eb18337263e708010fb48293c6de52ef396498d8226de73cf304dc8bdca75e715ed0b194abce12c616129979c27ac4d9122f39c3982e3a79e709b91eb94b3ce192616fb0f53894cc112928f3843d875ec10f20c849fb9c73ec11292f73903487fac17261e590bc587dcc17d626c89eb9c86a442612d738ba985994112925739088873ea72e7090b0585825cc19e609eb050d88f226ce71ed305698c0e274e721410ece4a9ce3c6617529939c2c244d2208c90632882445645247397d98300270e73fb30ec18589475da17c29fd9c760c77652fb38aa8875441922220c9dd9c5f0c466a1ed899d9c742413d6333904b98774461f925b391368a9b273670a9111064a6ce1802155111a1832442e812eb3863285a44112a2d230aa84aace12160b0b04b9833cc13d60a1b1259c784c2c261f231b044c2ce2bca16130e9982e925e6709b30ba94dcce3db60bdb0a8d85a6c3a8e15a716994f4ce3ae60c0a9699cdab41925353384dc8aa4a4a671f250ba94e4ce15d609eb0be18234c3c253e33860082c24131a2ed310e985d041236171b0a8d87c6c3a8e15db0f53823246c022d8d0649829b43be2158f05c68215c171e091d0f4885674545a1eed0b3285d4a53a71ea718e9cc334734121d384308215a7da70c29044a4bb4e2cc208569b69c562c1716178b1569c25cc2ee61f730ff587bac17d617c30f098584c126620089069c7f6c14513f538b6587fac140a275384b182e4a76a716310514857842a22091105c78783c3f8a2e010ec18292c5f0217c29f29c2d8c5b4609eb04b985b2c3fd63a0305024894e3c9a08569e29c27443c620b0f04228c24a70a70c01064987eb47f0617410b18854247a861f5b1520857b42a360a1d16f64b64e2a6a08590ac887e82732721a916d14a64e16120a5b0aed8f9b27d270c010b8d8336c2e82093106044aa4e195a37e29949c549411292293844a82c942ea52c9384518d84c5e261e129c49cc0c45b4528938f0e826ca612716a30f0987de45e2715eb1b89c75cc3e95271386008768413420cb89989c7d6411712313860082c242aa21d51064885a447c5929138600855443aa209a10be085d026c27084504518309416f12a138f08875426427165b148682e7278270c010f26855443aa20a910ff085d0260270c0104848542417623d009bf1c291443521e130b0987c8c12663e1c9ef1c7bac43c617730f318f4b273c717bd066e4a78e17263421066e4878e15d61eeb04b985dcc3fd61deb1f724ab8e2a4a1f589971c7bac2ee61e2b1d4e4b38e4b4616130f098558c194630e3866e8838e14d6097305158ea726ec7158105ea832d276c71f5715b1c20043ffe15570f2b8255c108a0b6316d1827ac3bd60beb04b985dcc3ee61e730b65876ac10d60a6b0ff587bac125615810ad882f542c5a3f9d0ec682074134a169904824ee8e13d61deb1d1e82faa474709eb1a38877aa5b47178505b18584a4b4709eb1c4e82faa53471551045c8868e4542085a9f51c8d0c10220c5b1351c870410713aa386008554410b6151b048d830ec2e820bb10ed44e28e7b8228a386318868261470b09170887c6c19b609090b5482aa456471d9d044a8231c2d3609fa9691c7bec1936165a9291c2aa4112939238bce85ed45c46173d041e4f88e2d521d9c9711c5e742b6a157d0bda4e88e17d61e129511c8aa445e13223860082c242b8625c30fe0830842a121f5b046d8546c16361edb045d87f6c3d761fc7046482364145209ed0521820e24b870c01058488b0c11921edb0eed8546c19361f5b0b5d82aec548615089161c24442c6215090fad8fa2411b538c385848246c2e36151b0f8d87d6c3a8e15db0a8489df4173933438f5e8290a468708110ea84f50e2a122d911cd04d50e19261edb04ed8546c16361cfb0ea3823ec112a1d9d0f5987992548717c11d904c90e1612091b0b8d8546c3e36085b0aed87544142208c89021c5dc478193f8385848324c2e3621c50f8d828742bb61ea71cd08b60e619a08c89ac1c5ecc16c639838b09827ac12e6154b0b6585ee414093683853382ee419cd3a8384258792c55893283847b82ee43f2d3c838400874243ea208d1063b825dc6107247d06024820e2aae0bb904674bc0e3a120cc50bd98579276071eb105b185bc44e1a16129e81c33cc2fd52d03863c82be26a071f5b066d85b6c2a361f1b0b4d8331c154e174706538bf72740709a505c94a80e180e16070f038546c3e360c9b066382a9c2e8e08a717ee4800e12161d0b04b985dcc2b16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9730bb982bac13d61e6b154485f0a73af368116c88242263af0a2b0495825cc3ee61feb05f582e4c12661fe2996bc22a43b1122d78bde828b279af0ab51a4e832d269af0cdd0aa182e4a71af16450bc282bda61af09eb0ef5825cc2ee60a6b0ff587bac6cad2b578bce8324c2e0608830f9c4b55e12061cfc9aabc5a0c4aaf08551cc24e55e3fd60c1b04b985dcc15d61e6b1c884d95e2e861d4305c98c10419b932578aac89dec78af1e99066e4b15e128609b29a2bc2e84191924578bce88e5c19252857858482c9c5b2e21109fcbc5e74192608930b89825f412460cb305f148e5e3c4609230b894b65e16121f27065387c6c2d3617470b6d876742d5209089b4bc30041612179d06498b8443e36155b066d87cec3c4e1f271c51824242a120bb10b5485ec419520b310ece830843a8e0b470a8d82c6c117615bb055387aec2ea61fd9046c8c85c2e261f130f9e8318a642f0c930471822cc582f1659065c4d05e161216bb0f5d8546c16361edb046d82bec1192252304844ef9e6b02150895f3c2c24179208290a8482e7462c20cda92f3cc86474d139e786008554446861741059882684141136e7863a822324dcf085b0b2d8546c19361edb0fa38e9ca59cf1f1b0f934d39e7c4608c89273ca44c121138e786548232251cf15350b618323241cf0b0905e489aea5ecf1d090f9a828ac12e6090b0ed587fac3b120b9304d885d8c2c59396786498a51c4dc22a2690b3c2c241926085b0b2d8546c19361edb055387bec5ae608c89633c30042aa223431c6c4e19e2a36085b14894c19e123a16651fd3cfa342b392fa79658820f26f4f0c010fc08243c3eee17250a9282cc45a592da785848b4b4121217c914898c69e1926165b10088326c146625d09353c2c2419263c3b19dd85d4c3c3a159d05f68311c148e151b058d87b6c18b629009793c246c3db621009393c2a542d2a1f349593c760c776617c30a9e8d4c415d5352784118308c142617b3101c4c49e2f6621e30be14f89e10021d090aec87b642ec217589513cbacc112a339d0f7d83244193635ba9213c7b0c117138278e848e0244dc930278bce875f42cb13fc78ea38a2046e0d37c784a38af1c778f0b1b0e8d4af1e3c8e09470a8d82c6c10b609db11894971e197a16f89ce3c2c243dda0b9d0ea387d1c2a360c9b0f6d8596c2aa21d510b488f222798f0c630b894b31e10b6378117fd4931e154e15a70a8d85a6c10b61d4705ed8aa026e8f09730bb9829ac3dd617c30b418cff27a8f354716834b51e57e635478afe85bf419b93947914d8775a528f0aa70f538569c2a361f1b0b4d8216c2e360bdb11894c91e76f638870fa98309411461e1304f5857ac2fd609730eb9833cc3ce6090b0fa58782c40f625870a7b85b9c7012288692c3c30042f3a0c9304c88554410b6165b0a8d8326c2b760907044382a9c3f4e1efb0fa38d804720d388796358abea510f0801199c85bc4676617d11eb64dc1e3a8e1f470a8d8326c3db6165b11894f41e3a8e0b9c9683c784c2c260aa318984e41e2ea6210705ca8cfea420f0b09064985d4c3c3a0a650f618cfec2b3a270b044a832e444e22dfb1ded831d43e0a0c2919b44ffee7fa2160497fdc2c24192615ed05198bacc119133fb8f0e87b0c15193dfb84528ebca5bf70c010bce85ba43dd21d0f04c88554443461f38977dc2fd42f1936fb852d8a64c75f716110ea84abee4ef632fb907d82e4c3fd60c1b04b985dcc13d61e6b187dce78c2c2520fb8aa1824cc19ba2d3b0b0949dee10321d589dbdc28e45446397b1e52825cc13d61e1305518dce272f70c2504518784c13d615eb05f5825cc3ae61f73053587d2c2f16207b1e6e8f0342acd247b8fb68574a70f70a6b0ff588f2a60f7211904f5481ee10021d090ba8823442ef127bb8f098bc4c2ef12bbb85518cb1267771f4712dd8326c152235bb8b2d855424b771d470fa38546c1936165b0aa8875443d22392c935dc7f2464261d50955dc20042ed21f6915494f2ee2cc60b92965dc77ac2ee60c8b05e589d6a51771d5116168216c10e20a910a8d8266c4c593b3b86638546c3b8d333b8600830442c22252c969dcc0c414d5353b85848324c2ea608650f0e826cc4e1608670a8d82c6c10b61d1b04ed8f04c11913c3b858482a9c3d4e15a70a8d87c6c2d36085b0b8d82f6c6fb715511e098c40277b70991064988b6c2aa20c1d042d8596c2a360c9b044382a9c3f4e1f470b468d8042ea61d9d049682994136522db8649826442aa2085b0a8d8249c154e1fa70ef18d8042ea60a65144949d6e3a121fff0562832243d12086917814b56e3a1216c50fdc4956e3a121fff040e854a43e5215e49f2dc996c3b612e5b8451823e26cb71f2304e64996e3a121e2913944a96e3c160cf30bde85fac2c252c5b8fff82e4c7266082d0bfa8207260b7296b1b4d87a7c5736334b04dc85a8c47352b9b84dc8f66c47372f6b0f094f66e5d363e9b16d14d66e48e60c5b11e882c6c13da161110694fa6e44aa09ea974dc258c7ed5369b904d8784c17d61f730bc58a26a453708010e8485d443ea20cf0924dcfc043bf22c92944dc26e46101309b85fa8330a413708010e84826e457d617510fa88234418ee2c1b0f1b879142a6e1e99130d833c43aca38930b658edac12c61604930dc202c3c16097306798edac2fd62af2960dc228c66d61d790fb2833c410161e0b04b9833cc14d61feb0bf588f2a57d724eb0e818f7aa47d73a950f754f7ae59d622eb19758a7ac4006380894f5c20047dd61721134a4fbae4dd609730ac58c2024dd71e8b05cc828e46d6932eb853e8f0c245d715e70f228279a59d708a316358c20249d71e990e818e24c76d609631e184fdae2c262f6b85f587dcc2f1630809db5c29ac3fd63bf299b5c5d2c3e9609730eb9829ac3fd615eb11e54a5ae10021d09175587a043ea208d1063b8f6ac13723fab1cd58a72c58d7158b0bc5825cc3ee60a6b0ff582fac47953fab96498f32c3cb2158b04b985b2c14d62b4b0f024f6ae3c260beb0fb985e2c5395) (ReplayFast.packedGroup 6 0x5181860085e7415d2170f05ec87e14121e1de91b698c202cd0317530fa98291465f55a818526879343ead4a818fa08ed8ae5030b0905c49b2043c9a0c56be40c780c3e255c8185b882422d9030c01058485e74192658010fad8236c19b616db17378a3bc2a360b1b0f8d85a6c177a0add0fcd856ec3f760907044382a9c2a76167b0b1385bec2e8e0ca7066e85c4c3e260a6b0ebe879f42afa0973057585f0c1906084d0f26831d48c02099d0f4694804185215ed0ec0822542ea60a6505c85180619261e1d0b0685d4c3e721f53123f5480616120c9304ce830a43f9215ed044a8f17c18c61753058c821945a0558018584854241212163105e485f243c621fc9060085e7419260a4d04268793456fe1f1b0b8d8789c3e4e3fcf0ba085c4c46be1f1305de875f43cfa09a105e987d4c19ba0a6b04b982bac2f8637391c3f87ce42b76151b0b5d820e414ae1d83046b4adfe18020c930aed82eec29f616fb0ba38efbc112a099d0bc987d4c183a160d05068a1fc2e8231ef1db785e94177a0cdd123fcdce470ff20e30a974a1fe180208710ed087ce43cc92fbf86008246c3ab6174104388b97c3cc923bf860082884184239230fec496fe19261f5b066d8a9042a361f1b0f5982a9c63a526bf860082c242f3a0c930a84824242c621e310fe485d04173a39a104388751c3e36151b0bad8789c3e4e3fcf0f6d856ec3ef61f1311af879f45cbe17930f32484fe161216fb04fd87c6c2d360cdb04638ef9a647f0c011fef8b8443e36155b066d88b7c2a123e9f0ec082cc27fbf0b090be4830a47a8527df85848324c119228570f6d89a442e26151b06238751c173a17d305f64877e15aa15b49f6fc2c24413e1f1b1df787f24593e1508996fc29142c2522df860085e741926171b066d8789c3e4e3fcf0ba0854242e260add0fe98a7ba76bf0c930b7d87a9c5ae5235f8bce8957c2e260add06314957e16123fcf147787c6c2a121fc91df74b97e1802150904848e5bc63de2f9f04d087ce278bf0b09046d8336c16361f1b0f5d85d1c1072082904ce4be7e18021da105b849e7e1612091d0526876743a8e17470a8d87c6c110e0cdb0546832a41211219f86768574a7d3f0b090a84873e42e260b270a8d8ca7e12361edb180982322593f08db0b6d82c6c2d36162706538f31a413f1e270f938f31a5e3f0c010584873ec15f616fb0a8d82c6c3e36091b0f6d8589c19b61f270a84824242e2629ef0ba082ec411921e3106314c87e2a12341f04844f07e60261e3104644d07e1612256f14c04e07e3b121ea51f804c07e2ac63176900fccc3c3add3fef8af682934734137ef8f8d85c6c52253bef864985bec2e8e1ea7044a8ed84133935ef840082ad42d821d5894f7c24c418c531ef860082c2411920b710b1882d6c778e17409577c3004161209a105d8821c41192095705e48294251df179d0fad85b6c2a36169b06638329c4f9d3b6f8bce8246c1536151b0b4d82c9c3d8e27ce92b7c5ec4755d396f860082c2418e236ae90b7ceabc2e813e6f852689eba5cdf16db113785a6c18060ca70f894c9be14660bec9137c5e743eb616db0a8d85a6c198e0ca7041e8280c3e253faf860d85dcc3cd639e293d7c2c246a06282e95d7c5e7412360a9b0a8d85a6c164e1ec719ee87c4a535f0b4d12c04c6be2a9a2a1290d7c7c9c7f9e0c030f894dabe2e821fb11d57c58c411912aaf8e84830947e0215a305fc87a942ef20c310ec44a2be10021d090ba887d4419a223ce9b97c5e14108a15371b80878da665f15630f31899da7a5f0a4d1e1d82e5a6a5f0c010516830b42daa167d0bf687ccc3b3a2a410a8285d1c2a1215370f8d8581c53020a210ada490be3faa0a2c9c17c31c42e81282f8a848e6843f922e109fe7c5e742d8e1f2713e7c20f43e261f3d0b894cf3e3c6a174091e7cc73c2f860aeb04b9876ac14d63f8f066e4c73e4e9e3ccf11678206c18361d730bb982eac3cd6374e9167ca33c17253ccf8aa182ccc19ba2e9d0b354e33e183a278e9467ca13c3d5609730ed5829ac6e9f218f066e49d3e2f7a0933066e829ac3cd609730bb987aac1836344e9ca7c337414d6166b0f35825cc3ae617730f5582bac17560c1b122785f0a789f081d06164b13e7d1e344f942782e4a489f284f1a4782e4a509f16d3046987b32409f203d05784fe3e3f7a22d697c7c54142aca1e0493c7cf72c16120c1d1746831c43f62385304644d63e170a0c0492c7c931c67762d3294c7c77541459318f86228775a431f1fbd05164fa3e16660c2c9747c99dc152632fa9347c77543e693a8f9c47899dc68ca09eb04b9876ac691f0b330499830b2711f1f9d197d8ac3c11a616d30f09857ac3ae609ab0f664ac3e586e17c29987c2c24192635f704e285714178a0be70b0f822542f660afb058d87aec148a320f0fce8d03a641f267705498cbec4c6e23369a07c291465f63bf706418260c2b060bef0667820e43c221d569dfbc5f0c3dd617730ef58584c18fa2b0c9afbca9dc112e0c9704cb85ecc4aee1f9d1e7b85f0c3dd617730ef582914426232fa9e7bc299c148a32fb054987d4c130608d31c998245c3c2609730ea6877ac14d61feb0bb987bac4d8225870b73495de62ee2637052a8e61262ef0cdd0535825cc148a3933197d499de77ae38369d3bc306c17252a778e8185ecc70ee23369e3bcceec17392c77846985b4c2b9924778a928a89a70ef263711db8a6da60ef1fbd0bde8550c196a0b9304958234c3ee60beb0ff148ede3fd60c1b04b985dcc14561e6b1e6b4a6de656e0cb50515824ac12e61f73053582fac456e0cdc995bc7ef461c522b78aa185ef417261f230ff1492de19460b3c9c5bc79cc16e609730bb982bac47fa17c29b9bc5d4c10c63bd09d9bc793467761d9c999bcec7419692337840085ecc2f862b0d1cc282bac12e61e7305358775419ba1e551f4e498de1506163d051e8c75c156922378eea832d2786f22cd04644b0de3dd617730ef589022706f0b931c99825cc14d63b6b066e8784c526230409debc7fac1836)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5b046d8336c2a360b1b0f8d822ec3f760aa70fed87aec2cf61fc705d38296c2df6089505528291410026d7129b8c5da43ed2088f05278553c6a656d718fff966c42bbe0bdf0fdb87fbc153e09b92b38925c6131a6850b8b8c5e7419261ded0ba98219418f21ef9057c856f43f455671864987ffc8ea217af27d885d4c3ea632fb0fce8e0e44cee687139d8877b42fa6172f0baf827e4194616830af488532d0e31fff05148cbcc2bc209730e959c0c4bf63175f37d8c584415ad4fb18fff878cc10ca0a65133b82dbc2e5e1d630acc8e60ae7630c93053285e942ea60c790be987be2db63179d06498570c10720bd904198cd0af3631539046c566c64b7e098d04dc82004ed620a950b4a87a5419de1e9f05cf9af42ed634ab11a938320cd5621d832d58c21343ebd6ab1b16885f3a956352b137185cac679ae17c2a958c7424198a1ec5060f934c414523bef0af096cc43bde094d067a8744413de1633046782c8c3c2609eb0af582fac12e61d730fb9829ac1496092b1e6b82762b66348d10f0982c8c2d4616330b57827e42bd21dd91fd98233a9a630c930af6827b42ea61def04328299491a2166f046c8784c2c261d6327e88ac9c119d6e31bc688324ce46215ed0ba9878cc4cee1f9d14578cc3cb501723185148efbc2bc21f53197d87e74707226771979825cc3a5670310426856dc661e0a4d062f5c0c610021d090b419474419c20875186b8c6c29fa30b090bce8570c2bda08292e688cd0c17b16bd186499db442e3e55d10af685d4c3c66312706418760cb9a20aceaae8c28a477de15e128e88320c2c660b233f688784aa3a317c305ba8aa142dd57ed185f587dcc12561f351c525db46129a09ed0e8f828a477de1f35067a87d4c7bf60b2318eb58b46b9a20a2905088275ab9a30b090649857b410521753041c8299411b178d1863b8cc3c149a1e5ea468c27ac3bd60beb04b985dcc3ee60a6b0f75824ac149a17c31e6b827ba8ea30c930fff8577c17be1fef054f9a5442d721eb90b978773c15ae0a650508829442ea60a290a9c820cc10716951864987ffc88a209eb0ef5825cc2ee60a6b0f7585f0c84a21f9d0b4187a0c4cee175f0ee7878cc3a2217533128c77b414514251864987ffc65f62ac10fa989b842e5d5451845182a8c65f544518f098584c1546301eb428c7ffc15ae1d510aa882a4472594051918982b5aff231fff05c685d7c75f60ad6bbc8c742416121fff04e8858c43c621fc905e4937842bbe0bdf0b8b87edc109e1fef054f85ebc108a16a30f09827ac2bd61deb04b9875cc2ee61e7304858212c3c96154b0b65876ac10d60a6b0ff587d2c3f9609ab0fd582dac17961eeb0ec49c044131a5091066e826e48922649186128f4a289231779132d87ee43d4a1d63043e82412a1230c3d04dc85e7419261fff3d088597ca2220c250fe282e4c3b9e1e33056b8754410b60c5b052d8546c16361f1b066382a9c3bf6162705d38581c107a175304318b88c77a20ad4a888c200418021fff047c85864143215810ee7824842e823243056b5e8463ffe0b8d052a876342b9a0ad70b7682a4c3ea60c2505418b96c72ce177912ad8996c2c32172f0fdc88c84751170118fff93f84137217c31c1c8c1042d06269ca7f0c7ffc19ba5be10b2f826e460ee17c2adf0c2004166a09b9197d85f0c6ce62e5b04c18b1dc2d821554a6f0c200489c274e104228740c83c268e1054a826542d4651e18f098a0c4139941e18fff8208c144616230b498784c2bd61deb0eb985dcc3e9609ab0fd587bac2ef209cd0f6685d942dda1e750aba85f0ae9c30c6f0fd7826bcd1c144e1840085da419d23c52b470d5a84d3820bf53f3082134149a47610672821142d5e1e370ad78279c54ed4761b4b08795c3eae08d70b5187e543c2609eb05f5825cc3ee60a6b049589a3c19b955618e84833142d8a16af0b5189eead2c31f9d0fab829545761516199878317c7bc62910bf30c30042f3a0c93109f8e30c173a39a11c67822542e821d4705a387c6c4b7e151b058d85d6c17f616070b638789c3a4e29810484822ec2b761f7b04838221c154e1ebb0b8382e9c5f3e09a105d09f704db4265a1061e820f410c637c10f3285d4c2d861f39064687d6477a20c74b6d0c33942f0a372f0b378807acb4369a10ef3874dc59c609eeb4d0c5e7413726bc114578cc3c15ba4021180f8585c3bc61f5924e055a8610020c010e8482634427e38c305ce8e68441ce08950ba08751c168e1f470f8d82a944b7e151b058d8326c17f616070b638571c178e1e270e938a60412121edb045d856ec3ef60887055382e9c2cb6173106388768413420ba124908abbc2f0a0b6316d1827ac12e616cb0b0285b1411a209b93b10524862f3a0c3d041e9f7042b8637c10f328578c2d862d56bb10c299c3a122aef0bc282d8c5b4609eb0ef5825cc2ee6090b0aa585b2c3b560a6b0ff582f2c3b1216050482833742f72167d0b16854a43fda3f0105c9500862f3a3c210649823643a720a65064685d4c18ea27b10fc1877d2d783179d0649820f46f8263c18ba987d4c65f57dc18bce8324c2b6a0bb532c0822f415aa1f59046c829946e6d69c18f268839a93830c010bce8570c98822857170887c6c2e36155b066d8581c2d8e0bc70a84824242e6267410fc08277417ba6f4119878cb7c2c061d8f0522827ac3bd60bb5197d825cc2ee616d505498d9cc3b56086b05e58956c2c596f418b8995d0439f20b30aba0cc28c4fbd6741860082c248c822da728a082324643e1629180985aa416621d9d0fa085f04168e3b63058d829143d76177b197d88efc3ea60ca4a8a0c324c3db60bdb0a8d85a6c3a8e15a70ece82e743c3a2810a320c2c24192630a3046487b6c17b6151b0b4d8751c2b4e1d9d0f0e99a0298830c01058482e2457ce3fdf109f8e30c112a25bf0a84824242c621e310fe48839c173a39a10ea382d1c3e36151b058d8581c2d8e15bb0fbd8221c3d7651810ba089afc174209a1198787d5ccb03179d0ada82ed4117a083d1be0879f450fd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3edf0ba0857b44c3a091aa99cc76143f0a0aaea19cc324c3c6215090fad8236c2a360b1b0fdd82a9c2cf60c790ba985e8c3df17139b09c8793412ad6139b6ec854243c626239059a879348c724f5904269fd628c73084d046b87e5467320973053588e1419b962398526856bc9eb23f1d1cab82e4c2ec63f852c1c590e618021741116c82dc2b0731d09048585b2cffb21d890b4c87a9412097fd98e848242c10561dab0ff58762417261fed0b1685d0c18696bd9840082a542d2a38a50f9a8bd9c14560b331e625b76610020c01064987d6c11b60cdb0b6d8546c16361f1b0b4d8246c124e0aa70a9d877ec14b61747065385d042ea609210af68ffbc133a17ed1fcb82fd47826084d060685e8c17a608d50b8c9e364152a1695214c5e366feb24f5933ac85afc157e0cbf045f87cfc187d7f598ad7876bc41c67c98a7acc200410321fe913c059d66147e1ebf04df856fc3b7e5559062f8e55c1726176319cc825cc10561dab061a858b2aab308d70fca8e55c2c7e0b9305df85d8c2f7e1fbf063f859fc12fe1d7f0fbf853fcd8b21dff05ff85ffc2e7e09130e9f85bfc39fe08ff0aff85dfc16fe5859059f5b16613fe1eff057f82cfc11fe177f05bf961662afe153f0f3f859d414fe087f0f1f5016618020c93048487d6c19b6151b0f8d8246c13361f7b055385bec2e8e17410ba9822542bda099d0a9a858343f42262d042c87992cb330c010bce8570c107a0cc7056385b1c3d8e151b058d87c6c2d361f5b0ee382c9c2a4e15db054d8542412123e6f1cb785d0410e20be33e4050a665ece1d1ebe4ccd55c19b95c998bce82b74dc32642905d1857b492320895398c85c4c51de3fcf0593824243e36151b0aed832ec177614fb0ba385e9c133a3dfb050687e0c3eb22fbeb98cdeca47b821633150e8769c174e17a70a8d82c6c3e361edb04938236c643e67290a845246615f616fb058d87c6c174e1f271ee08f7eadc330b09064985e4c4abe0ab30659822542df609fb0f8d85a6c19b608c70a8487f2413395c19860082c242f3a0c9315f3884fc718608950ba0896fc2a1209090f1887f241342087106388e684173a1f1b0ea382d1c3a7616c70f138749c2a360b1b045d856ec3ef61ebb2af482b747f9e0ab305f1557a62f3a0c93041e886842e3228a305e9830e42f261f59143f82df44d7d5ee9860082c243ffe15df05ef85c5c3f6e084f0ff782a7c137248e9044a873ec2df61efb0a8d87c6c1936091b066d8596c2a1209090b1882f24c6d148e985528300416121fff3dc4858c43c621fc905e485ebcfad20cc70f638546c2d36085b0fad82a6c121263698ba082684cc117d698bce8324cef926a290bc99d2a4177a0add263487ffcc2d20c030b2f87e14f9516169860087ffc3e260b270b938229c194e151b058d8326c2d36091b0efd8781c2db617410484821c417420b6f0ac29aaa298d30c010bce87ffc3dc616e3047e825f416fa0b6f0ac295ea42e82091b0e8d8546c16361f5b05ad97202af537aa90f8d832ec13760bbb0a7d8541c150e15470bd3916a4121208db056d82c6c19361dfb0f039aaa28b530c0104d08a1fc3eb261a91de8831d4881161a9864982f4c187217190a9d82cec1636169b050385fecd5517aa985fd8581cd5531fff3e548597c176a1db50fc682b52f95320e3066e8bc7453c2277aba54c5e74107a0ba33a949eca47b821633150e8769c174e17a70a8d82c6c3e361edb04938236c5302672984848e5bc17c57b29860082c9c194e151b0b4d8246c124e16db0ba08242418e2087105f15d4a61802179d0fff8ff3c51de3b6f0b8987c6c12121741045385e9c17420c9b13d8858cc3c0e0c830b9e876d42f8632e30b2f5a8a6ebe27228a514c91f4120972298bce8324c2ea66429055387a9c15ba151b0f8d8289c5145642986008324c2ea60aa70b5387a9c2a360b1b0f8d87d6c2a4e171b14c094b247f9d77c98bce8324c3ffe098d2c649b7242cbe7f9135a48296c15661f1b104f82b747f9d6dc98bce8324c93920c03216482acc11fa1753140e82ed293930c010bce8324c107a0a03216482acc2ea60aa70b5387a9c2a360b1b0f8d87d6c2a4e171b14c094b261212382f05f150b2618022e6f0f898aebc121208a70ba082e8419361e0705da563261802179d064987ffc2f266b490b2f939243b4e0ba70a8d82c6c123617270ba095024a892083cb5a4c30043ffe7f91056b8216c14b6151b0f8d8246c3ef608870f238249c19b629810ba0824243cca0a91063882e84163a168d0b6182f8c7f9d4e49860085e748492083d0601951242e82091b15d78546c11fa0c0705da509261406540913d88229c2f6a0c9b0f03551261802179d049a8300c176a0c070f038546c193608870f2382b6c114e09090f89831c413420b7d058e85a32f713179d064987ffc2a121f5b046d8336c15b616db0a8d82c6c3e360c9b0b4d8246c3db61fbb0fbd8331c154e1e9b0fed859ec3bf60ba7052d8261c3c0e0ca73e4482634ff22165f173782acc2ea65409041e823f412fa0bb4be44c324c3ffe76f10bd79d7c42ea61f530fff934242f4a172f3984828a4fe12165f278497ec2fe13179d17379502451b94f098fff82b5c1422392d0ee7824843b0634a5062a8e612e613179d064985f4c2e261ee3041e9b426187a3738a684c30041612179d064987ffc3cca0a392304820a42fa617130449825f4107a08bd065e878842e8215913304c294415ad4609860085e74145215e127f88b9bca812083d047e825f4176a1db524048208415a9540985d18280c112544098bce85b8c16fa0b1d0f46520262f3a08f5067a858cc17460913041e823f43b694ff18fff9bec43ffe15c30baf937c42e9a0a110ee787f143bd21d831fd9857642eb22e190625537c63ffe4050baf8c7ffc3c660865053282dbc2e5e1585044c855642b160b8b04b985dcc14d61feb0f7589b02ede31d09064987ffc14f274f10bd185d4c10ca0a6505b785cbc47821d890ec282264136221bcba78c7be45ada0c78b278dde442a12) (ReplayFast.packedGroup 6 0x1f1b0b8d8556c19b61509048485ecce62a09b905849f254c52b08951851895caf92b2da70584832b4c12a158f0f2f8747c2abe1eb70b0b945041192321f0b1497392c12b0b090b6b8275c16ae0a6705cb8215ca28208c9190f858a460260b310fa08ad8ae62b0b090ef282aa411921edb13488546c10b629132a8ac7d5c171a08d6a28ac76cc16ca09e51476990943fd608ed0ef0825cc2e161dc8af0ac5ecc98296e158b568747a9c2b16ad0aaf5d8562d5a1e5eab0ac2004152a1695067787a7c3a3e1f350515878ac55a6092aa10ac7fac12e609eb3df25b0563e863334a60ad5d94ffca082306118557cec8a1fe305f587dcc125609d726729f3e43ebd7fe58400829148fca17690fb48223c149e3532a3f2c26e4a7c97be58f098584c7a8e08a339f2c798c767153e584009fd94195a7ee5054a85a543d3e1d1f0f9a8f78c1456092b0be1825cc3ee61feb05f58784c58ea1612bf72c2c24f1ca4ce50b6b8cc3c2c2e084d1b998b84411921f1b0b148d6442ab60cdb190f85424b9cb3013254082cc299cb1d4d17088e75c5a5a23d11bf75e3966bee1e5f062f8f78ca2c217c33072c260c65f540e5861e820f2fecb1de706778307c13de5645167155d9610021d090b4087a042ea21f5106688262418ee09770f5b826b4148a09b91d475359616120b4d14d78b4b473ae1f1b0b8d8336c52262da7042d8c28c4221416586568ccbc2c255e65a8328208c18460a230bd983004149a2e110f8d832b42e360cdb05fd8581c2d8e1d270ff185424121252a504f585cc48e4a09730510876ac2b6a16d5051654196149a2e110f8d85c6c19b60bfb0b0385b1c3a4e1509048482744a54a73a4b5d2c5a9411323582b9d2c30042f3a4725049882884148a2e231c67820f4d44a0c3d04dc85eccd34959a586568cbead34b63250e818aaecbd4a341f28a0832b48c815ea585849d4942d520ca91851904942a367aa584838221c18ea094305465ca96195a3de2a952c3004161238cf1b9982324643e16a9055482ec461461d9d0ba08751c168e17c105108af442a360b1b1c91856d43bc6170704fa8bcc4121a270aa392c30042f3a174105d099512964b0b9304b18204aa64b329f058458c9610020a9504ca826bc2d460cad28f05d49618020b09046487b6c13b6151b058d8796c16b60b310ec082dc2824b0c470ea394892bc4b08010b4a8265412de0cad05b18b68c7a1a0a2cad12c260c2ba56a258bd9832b4aac172259b898762aa44b099d3112cc9bc19254225858482e24199217b327e253096156a1f952d58550966ec60800b212c74241726081b050d875cc19e61f0b05858cb5ac04b7a450aac826643ab20819066e53f1616120c930fff955142f920c290e9285c94114a15090fad8336c2a361f1b05538296c2e8e17530f1990314e38a1eb90ee78295c169a3fdeb8e2d0714131a3fdf24b8507169d8a52c50fff98b143fdd4ec58fff82f7c2f9e0c6f1fef825343ebe1d830422832b46a4d52c5a16298b16149a3fdea162c7ffc2bbe084f054f8773c2f5e08450656911444cee1deb0fce85dcc65f61eeb1196583162a9a1d50a062c7ffcea8a15df05ef8213c3fde0a9f0ee785ebc2cbe1eb939a282634ff217345845690d12a68b09bd045e8224a868b0845133b87e7477ee1583197d5d5163c3a099caaa2c32b4e489654585da856d4f28b08bd056a56516146a172cb4a2c7d643e7149458b2682b5ae28b7e450409827ac12e66644bf22c258c7f5e0b92b722c208c18460812bb22c26b42abd564584d6827bacc8b0a6b0ff58d35af48b08010ac087fa43ab14a45845687adae48b093f327897ba413720c0133fc876042c6215090fad8236c19b616db0a8d82c6c3e36169b0fcd85cec117615bb0fdd825ec3ef6090704438331c154e1fdb0b3d87f1c174e16fb0ba38329c112a25bf04c692814ab0a42f93b42556162f3a0c930bc99b86411c61eb30b598299477de1f1304f6855f418ea1e4d05c887a32ed0b179d06498570c2ea61f530af682674145217ed0a888e4b412221f592042820f43c863d1d1ff7821e42c1a0a0d0b6b9b8148c0a1731273c8299cbe09408585d18f7042c655f05840087424177a58b90bd18ffbcfcf25d050ba88234419a228af0f1b87adc10321f852bdc57416920a3fef0b068283418be6e051cab85e9417261f430a9752416166a7e790b0682834dc0a1ee3333c9ca02dc0b179d0f3287ce429fa30270f89518162f3a1ee30f899a8163afa1684a502c200418020c930bb4823a4111e0a4f0aa7920142ea615ed05148ed4c3f820b0f3402c5e8c13f148058bce8324c2f266e1905328efbc15ba32230a87827b445e61e0eb3fcc2c2419265c1904c697264f5f21793370c8238c5e3e3edf044a878c410ca0a650a8487d6c11b60cdb0a8d82c6c3e3608bb0fdd854ec3d76167b0fe38efbc11b20c790414827b4db62377cbd7cd9664177a40590b988894c514a5cf9217cc793413ad7cf98fca82ad2b9f3080106008742416120c932d3c8a6043dc608710f8d85d04197609bb0b7d85d1c3d4e091b15d7822542ea6151b0bd2857b43eb6093b046c826742a1217ed04e8878c41792084d0f2685c6417b216d7273c9f9e4ecf208d106688a2bc3c6e1eb7040c87e14a0f17e798ef7827bc56da08cea73ccad343a3d767995bf87d5cccf30a5511c288c74139d5a79a19c9c8a43ea662790f2685b5ac4f308010e8492ee43d021751046883344131228af0f1b854dc2b0a0819283c9c1e6149a1eb6a83cd5ee443421f1b0bd3821347bf615b706418955aaf730b230fbc82b2c14aa0cf30ad58273297731d09225c833143d8a0cef0b3785abc2b0a6eb9321c824849eb2370d0400821343bde339904b9879cc14d61581066e8315447096eb9860082c2419260c710ba08246c2a361f5b049d85aec164e15090b8c962e417920bd30426830e43bde08cf0ef48feca897368b935ec825bab17326a10bce5a2e6a6720c012b9c824842e826439048d8546ce4521d470af68e072ae730c01389c85b8c18e2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x372ab156c20042d8208c10eba572b6171627591258532b62f861e831560552b610020a6b0ab5825cc19e6158b0515823cc2ab20cb51af78c0f2fe5b0b090f269bcb63b3a4f2d8f0e82474e39a08c8b396c742414d61e6b04b985dcc3b961d0b1c0488992c65b175705a682c7afa5b71cd0f8d85c6c10f61d7b0b0385b1c3e4e492d3e1694ed43ead492d860085e742b2a1d950bab885b4163d5e2da316822549c5b0b0906498229418522174a316c324c39f609fb0a8d85a6c154e08c70ba9857b417397c2d860085e74192620e712639f7342ea615ed045282e743a8e0b470fa38546c16360c9b0fed82e9c2cb60a29204285544725a2fed041e8268418b208790f7185a12a79b09cd0f788f4cc13557dcd864988eb4498e17530af682294173a08950ea38dc1c2a361f7b0f325c73653a60c92a8e6c59e42f7161cd84858742cfd9b09730bb98562c16e61e6b2e6655b3641ce2d2cb366c2c242bb60bbb0464831942d2208b8b966c21ec3cf60c790b7c50b3659e60c650464573362ab23c572666c20042ab2275933ea593363bd21e58a266d0d342a1178cd8f2b876e4105d68cd84d08d15a919b1e830be185fa447d560cd848e87a445d1a2a4105d88542418021e4d0ece887143e8e1741064d85f042cb61650a9a6c212c14963e26a1a6cf07c16117d4d8f268f0eaba9b09910edc855429a9b0c931b808be343c621f1b1ea187a9c6199694d8bb487da43cb1714d9c4082252a29b17a5044a5853617321558a0a6c26942c097e4d8af682322bc9b09b929268775cb49a17151b0095e347a5e1eb6ad26c3114911a0a4d2bc687adaa49b5c4d22c682914b31a488cae26c56cc6c0228af055387a9c2b4e1f9d05228546c3e36169b133b8ccbc3eb60bdb0b998584c643e09eb1ffd854daaf1b1dd72dc692e34f71b16e52d3a56e3611e20ae5057852e3610160a0b0b05825cc2ee61f73053587bac125672b0bac6c2c24d36a0c92b2c6d089499c9458d8b7294a349119598dab468e53c831a1eeb0bb9878ac8919418d8be18c1042c7a16830f1e8ee644431568db83c888dc8d1b152b0679821f43f161558a546c232417621740a946ca3b43fd60c1b04b985dcc14561e6b224683374446e7078a246c29343d6e0a55055a5a236126a1740a446c7ffce0ea4a75373a94c343b6628ed040d8306c3ae6177305d5831ac3cd60cdd24fa9aad418fa3c4ea986d2034921a750d34fa825cc2b16087d0aac5d4363d6e487510e285fb42ac633291fc0830b2921b0cdd0535859ac12e61d730be587aac2f5609eb061582eaca41a1eb7243a887142fda082d38ba830d2a41b2e8f060082c24171a0b970adb8598410c237330ba085c6c6b221f1b172682322901b1fff2f7a9fbd43d6e71f5066e829ac2cd61e6b04b9875cc2ee61eab0bd582bac17560c6b060d997d43b1a0b8d36fa85cd466b96df58fff828b4105a1533040e597d62f86284f1c20824cc589d69f58ed5907d293eb156305165c7d62ac641f51e868584a83eb156314c75fbd6166a52f4af7ac75143c6e16a30f09827ac2bd609730eb9829ac3e960cdd324885de2a5eb60f5066e955d414d6166b0f35825cc3ae6177304f5830ac17560c6b060d8584c186a1e63162d583d6665209730b65876ac10d61fff0ab19aad4185a352f040e5edd616123503150194ed42a1209090f8d8576c2e8e39a10ece87f24eaeb16a90464555d619ba0a6b04b985f2c3d5617ab04f59c5d63ffe2e8f0f09856343e4615551a0c5b9d63bae5a7505788202c54b63530a33ac20f42eaa1740ad3ac2794b0ea28eca53ac2ea42ad2394704058582c12e61f730ed5829ac2f160cdd0aac829f42cfa0a2cac3ac7fac56b23946a43adeed418017075a3da874f4127a1d590ac585e2c12e61f730ff582fac51da1e12a3dac5eccd7697bb58530825842e816bb5865196ad43c2573b58f8d94ed62d8e1f2721aa50ed616120c93066385b1c2a361f1b0ea38576c3d4e39a10ece9a6d613da1eed1b3082322a36b17e90f4182cf2836b1fff1ef18328c82aa34c50be1877ac12aa46b584618cc32f56b38670f6d56ad65062388cb55ac558c485d4ab5840087424b7aa09e50eb287ea42f521d03239a85d443ea20cd12c5a854daf16b455505da562d679060af10f4c8202c1816160b04b9875cc3ee60a6b04d585e2c19ba64550eac51cd63a127a350ac48579c3d624935369a82bc43c160cf30bf58b68ada6b083110de87a6419ba397904b98552c2d9617b916c0524d671260a6ab89ac560c13b15135975e8fe2c3ec67955066e87d2c10321d730ec58a72acc6b083d0baa8cf3af46b1d09341a85b142b26166f0f5882004906a3083044c87a642d320cdd23ea856042ae61d7306758c26ad06b315d326a520d610020a6b0ab5825cc19e6080b0ac5823cc15e215590fe899f562d321580a3eac7f44409e2758adeadb9543a0671d4a5eac300475fa53d5863098f563cc21740a1eac20043d6216f104058582c12e61f730f39829ac2f1615590b4c87a6471b971d5840087424b9aa0ac50b628779c2cde1eb10b788202c2c1609730fb9879cc2d960a6b0bc5858146b1e1f630b4c8e372b9ab57550af3890f491aa0cb1326ac74242f662ab320aa8ba543b1148d58b788202c3c160973067987fac2fd628ed20aa53d562b020999066e55d563d6216f104058782c12e60cf30ff585fac51da2da2b1aac7a64613543558bce91554435e089305da85ed411fa09bd041e5155667ba179cbcaac7d8c2ec60cdd05c9820643b460c25047c505562c261e130ab18a332dcab08010e8485d4419a20c771ca3854dc10160c0b0b05825cc3ae61f730535826ac2f1636950aac87a6419ba64558a9e874f4139978558e84827bc3d6e16170ec45c15640622f8ea82ac2d344759605585848a15c5c221f1b0b8d8556c19b61d270a8482424c52a0c0105848324c647e51950fd88c04c2f6216a90598876742f820b47058d85dece32a17930fe9962e417c571959b4b83292a32b0b0928a082322832b5e652f0a826345c22) (ReplayFast.packedGroup 6 0x39a0b781c793478ed4f038f2682e74734238cf0ea387d1c3e36151b064d85d6c19b61edb0b2d82424643e1651054882dc2ea072a032d015540e169a56cd26b25140effba583cbc81c59142ffa5614b481c2f4411da16ccb881d4f54180151039ef185f0ac20715e5140a8e4c2fc070a35060e876743a8e151b04838221c6dcd460394f68324af40771cd17085680ea76a1f1b2501c576cf97972038aac9d00c3ab16203849c8ab042fd20b58ae01c7fa4cfa96c0385a698772980715613fee5d00e100216f10f7885c8415821580ac01da53410016803840085da463e57003840090ff4152a169504ca833bc156a0a2b04b9876ac3fd628ed04dc8ac3413060b930599824cc3f9963fd851885b3287fb0801277e85da43ed209b904ac87e2c19e6152b3e7c5e7f6148a36d2acfed8bb4d3fb091b0b8d8546c3e361d470aed9fcb2fdfb2c670aa887a4464854efd84dc9ebf2edfb1f6d0f518574acdfb16f1205e87bc2f5fb08010e84923f43ea20cd104c49f3f42dca773cbe7ed7ef4ea7a57dd0be18260c476e3cd71c20859ac16660933174e523f6100217b32fde9bef4aefa733d3a9e82ad4196a0c551f4e55df610021d09056287b143d1215932f3e82ad4196a0c5530be825cc15d617c31e6b87ef42cd6156b0eb9833cc12960ceb04798330c4a321580b0bec20043ce60a6b379e579f610021fff0515858ac3c56152b04b9875cc2ee60cf30bf9876ac10d60a6b0b4587bac3f16081d066e85f0c3b061fbd0bde821f42ab209590622876143f0a1e190500876c42c595fbd842a88e12df7b473d05158dd1c3c5557bd846c9aef43eb147bd9ff68d802f77b088b0ee589d6ad77b1e4d04c897af2e77b151b0f8d8326c12360cdb0b2d8939c2a114dbd8408830e2eb7b0c010584875442aa2089104d08232417920c08b8dec5a0c837951bd992282232c37b16833072506f6194634c4bf5ecaed410b55ebd85848246c3a36171b0a8d82c6c3e36085b06438576c2a0e0951063a8284467f642ccbe5ec5d1cfe595cbd85848324c138a15c5044a552f6137666cd0b9282844107158bd8b7887bc410021d090ee885f44765140bd8400874242d623128b79ec33742faa1580bb9ec5ecc98ba705cb39ed3174c679473d840082ad4196a0855062a984f2e67b38b704c19f4f2c67b505d2a5683372fa7b0b731afe85dcc2a863a76ba9ec28ac3c56653d84b985dcc14d61feb0f7585f0c2d0609831a6b584f62baa7e3ca09ed089483297e3d84ea89e02bc7b08010e8487ffc11020c81054082d842ec21f610670856243cce176705f38205c3a2e1717064b8265c2c0208890b44826e4dfb9783d8f089a0f2b07b42252f0a5a0f613220950a41ec7e74147a7c5d0661580f6648e09e6a01ec5d14f6e97fdda11297992bfbb7d4d1b005bf76148a53dca7eec7a0c2fd23bb2abeec2bac3dd609730bb9829ac3c563336a5eec7c6c2e3662eca9eec5ecc87b963dd86369877287bb5c5d0b0b9a774ebba1f2d296e5d776acba17c30f7585dcc17161deb1acc5a776195a49dd9b6985564a3bb087d17475877697aa2a0339da8da02bdbb0c010b9287c9442c220110f8d94d728dbb0c010f538a51c3e361e6106308a362a5bb0c0124668339cacba17c30b7587bac3ae6177305338da0c3e560b8b0eb48dd143ab215e90e9e8206416ea09e7048b854943c225d5d26ae8d804154e1ea70a8d87c6c10b6535d8b8d825443aa20ca131ea575763a8a15ad0ab35357655c209ed05ce8751c168e1f4704638546c16360c9b0b4d822ec3d76165b04fd82f6412a279b1044a5597615060a3d0f1e875642b16178b04b987dcc3fd60beb05c99f17612660812ae2ed2174115a4c5dbc2e85f0c730a1eeb0e9e8ea52f0bb163d0f1e889a41569485dad8e90172e0bb2e8f282ec7ef410fa25e0a02ed7e748f397f9d840885d02bf3b1fbd043e855643f160cf30a95953b28f3b0cdd0535859ac12d609730eb987dcc1016088b05458562c2e961dcb051587dac15d60cab0635833ac169615590eac85f0c3c326e9d334e5fa76173a5e9dbac687672dd3b1fff0599820743fea54ecb34ec22b4156a6a9d0fca82e0ad53b1ed3046997274106217792dc685fe43f715c9d8fff821a4c9394c9d84838221c18ea0a8cb24ec2a4c3da615e50f1c8330c3daa080cb84ec21f42a8617bd0aac8562c2f1609730fb987fac17d60b9304698204af63b0991059c56c76863a681d0be199eb42b060b3314f150c7610021d090fff95fb4110215890f4b8740411121689340e85f0ccf5a15831b9c8337414d6166b0f35825ac12e61d730bb987dcc1116158b0ee58262c3d960c1b05a5855643ab20b9305cc877a415b209330b9985ee42bca16050f58821a2d03b0aeb0f75825cc2ee60a6b05c5878ac19ba15590b3e953b2efdb1f1b0ebd55fb682da456d04118308c144616230ec9879741326436d2bb6855643ab20be9227682004c9da17c3056c9f3b42b021e730ab982dcc12e61d730bb98202c3b960a2b0ff982eac19d61d0b0456832d4704e1ed506618edf47cb60c2cb176c300410c2636cbe76c200411425f6d04b9828aca9db08ad065a593b6d1da0800a276c20043b0617c33476c2bac12e61e730ed5856042e4208a10f1657db63a5608ab047587ed4d559576d8ac587e2c12e60cf30f39854ac115a0ab50b2a95092c6db16610ba050db63bd21fc50eac9c89416f14d6d8400855643ab21699102e515b6a2da17c30456952b419ba468d1e6b545b615d66bad1a98505b610021d090fa88234419a2098904bb82c0490da0a6b0b35879ac54ba09730eb985dcc2b160aeb04c587b2c183615590be199eb42b060b991c20824cc8299486d866e99eb415d61eeb04b985dcc3b560b8b0aac829f42cfa1e2cb3d6c5f0c2b06087d0aa18f872d75b0801057587bac12e617730f3982e2c2ab21d5904cc88172eb5b08010535859ac2ad609730eb9833cc2b16172b0fb582bac19560ceb0479855643ab217c3043e9aab42b020be9315682e0ad55b08010e90822841932)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7dc306569440c2d9e0c8330de856e43e3e17570eb48784413222be9048e946f2e16777330e879f70c121e15b904a18315c3ad22dfabb99d0f0cf2660ba90eb4855a4195a60c30bf59cccecfa60cf30f058e51c8a657d3385848324c2bb617471b20855b43ada169ca299d570c3f2d793385848324cbc6615c505e2858bc12861d573f19c264453455e338bce8324c2b865fd30aa985b742bba0caf06569440cc18661bd04f582fac11be09730fb9829ac125615d71b7d87c6c2e36160705e38580ca0663cd70eaf540ce180217b505da82d54679d5fd3ba698335c3dae65d306569ef4acfa709eb329e877aaf7a760c30ef585dcc3dd617c330de8235ac7a70cad3061877ac2ee61eeb0be1986f477460c5eb2e9d790cf3061f1b0b0385b1ccda60cad3061827ac17d609730fb9829ac125656d2bb69d80943cad56d3978e87d5acda76c933721820546c0216a7058d876ec2cae179d06568250ca9c6083d061e92772e9a70c010bce8324c86a67153058185c0c3e0608830f979f70c179e54bd0f8d85c6c132229b3042d8546c2b76088715ab822e4191a1de50bd08fa8c2e81435385848324c2ada1d6d059787a74fb861d470fa38573c2a360c9b048d8a02ae2a725810f8d85c6c2c0e645306569830c13d61deb05f5825cc2ee61f73053587bac125617c33ea68d8044b1e61bd2a295714efb463707123997d0c634d5453978e8317ac8a70b09064990e4cf72636013649874bc6e0e7dc305ce87674139e29b3042d8546c123a1e1d0f6d8b60af7270aa7236e8546c3a5e085b3ee18c6bc3e9d4393b95285f0c2d0609832cd25364e10021d090ba887d4411a20cd128495664e18020b0906499bc0c766e091d0f0e85d4c2bda08c90f6d8546c1736085b1cf3855443aa26a938f8682c44104215b4a949c7c8c2c4a247aa149c5a8c3f8a1de905bc5b24e10021d09053a9bc4c2ea21f5104688334413120b3705db9424e3c020b010f8482a24195a488cb789c2c2419267a632889823142b8a0bc50eab9e44cba2678230b1754c4e10b61d47306282bd417395d138edc891cc10b6151b0add826448a270943045c5e44e1236151b042d9e08cba9a162ea889c2c24192670e323f195f8c8c26091b3cc18546c2ada3d06a309da84c2fee426320115a84ef0460b0906499b04c2ada0b2f05ce8d9b448e56c13a1319540c182a09450ea29f68c185e082f0fa785a8c3bd251430fe282bac2dd6618304b9875cc2b06534cabf1c2854122a7f22a3f1c7e5c19ae798337219d10c876a78230b2b94f0c1002179d228182f94128a1d4504ab8795c91c609730f39876ac10d60a6b06568ccbcc18651031b69877ac61ae09430bb982f2ca9c6083d061e8cbeca3ba0cdd107d87b4c53961fbd12ad87fa468fa162caa71c30042f3a1d7d15e8832e42b221740a471c27ac82c970e38e8483314158a16c50bf785bdcf3065e430f8d8336c96c6150904e89a894d6c73733234152d8e128a1d450b3785abc2d4675630eb187a6448fa0a04bab1df98cc2c6158b0ec5825cc3ae60a6b0fa58337410320b78b0b1c55642d327a44bf31c79cc11e6097306798562c15d6156b1efe87562f4c74a6339319498cf3054a638bf79898ae4c774632931c2314c4c715ad26d15098e16121e1105dc98314bdba43a2ba31c56b4c0c6155726d15118e3b960bcb04b985dcc3ce60a0b05c59c80ac0c71d0905849368c198a1ec5064487a243d26159338d182454182a7da305179f28c119e31af21d1d8a8c47a17da392398d66c41ce23d0a6d1d430cf3fa788304f585fac12e60cf30f398782cc84571a38e84833143d8a0c890f4487a4c2b267aa33e51828bc3b7239c712c35ea8e16122083046787844bdba2ae13151c2e2441ce36e8be51d3f743ffe2ac10535859ac3cd609730eb985dcc118617ab063582cac103a16ed0fda9d6b2fe4779230ff3822dc113e1e9f04cf82e7cf3065e430f8d8336c2f660a453a91827dc2b5a78831c048d2d471794d23865e82c62ea47150904e88dccc8d066324bc91d7b0ca8460823061187a5c12ee1edf3cc19790c3e36155b066d8581c2f660a450409827ac17d617eb04b987dcc19e61e73048585e2c3c16642305079ff0c13ad54238e819608ac84738090ad69c80af04723a320b25608ea78623a30bd98291482c9502385dc9ff0c80477dc3047b5ff0e180209090a848e7442c220c110ba082cc4174253250ada8546c15ea3d06a9e1c5ecc148a43c3933e9f70ee54a0cad0be18560c3d0632faaae1c5914ce8638092861856b413d617eb3cfe825cc19e61e733f61c782ce4055ec38a818325c14ee083f052287b5c17721db905e787cbc95872a5d18768a3b4919a2ac0a161c300416121f5b066d8546c3e361edb052d875442aa258c38b0883044420148c38aa89c30e2b421740a861c56b4c1871e132061c7c8c194632faafa1c27b417396f43b466830029e870b090ece85aa47185674384858542c3a160b0b04b9875cc2ee60cf30fb582bac13d60ceb0f358286c2f864c431b2b9e50a8a870c1d2ca25e50e907a0b83066e8234c2f7a0812a8a1c5f0c2b061e8338a25f90e6c022d32af21c7a9c94856e43adc19e60c6c020aa70f538546c3e360c070b639ea0a9487360130415c90e7c821d9ca921c221c190e151b058d8751c2d4e2d32a621d210c666974438add876ec2a360b1b0ea38276c2d4e7e9ca421c5f0c2a86395ca821c800c3b1160438535879ac2ad609730bb9833cc10161d0b0479962f28f07160729da5ee0e575a1746adc1c2534876a60833cc187c6c2c0e7a82a1c1c324c18e61fb30ba95b60e3bea658305839560e576a3600b2c1c2e7444421df4bcc1c5c6c438a1f1b0aed87a9ceb1a39a0b0c1c2bac3dd609730bb987fac3bd64b24bb41c2514643d568384b9823ac198546838ea291332f5070c010bce85ed4176a1d5505aa9a23410794283858485c6c438a1f1b048e8576c8c063fef04645120e3d625e24bc41c242c72e609731c995220e3a1215c9056485b32c10715db0ba387a9cbd3a) (ReplayFast.packedGroup 6 0x85b0e7d8751c12a2089505ce876741052514110a05726ea3d61f650fd499cb45bb9549b84858282c1716500abc4dc78d42c060bb4b44dc279451da1feb060d825cc2ee6080b0ac582dcce4054f1bbca282ed2ee3717b3338d55c6e146a088cb38dd9dac3c26691b0b0956c6e18da78b4b58dd1554f5054b1b855482322e637160304da54c6e781a152eb18ddc40cfa99431b860085e742d4e46dd058d85ba43dd21dbb3d8e5146e3b722472bc8dc7f44667260c2b48dc20042ac61e631db58c02c12e6380904058562c61894e1b8fff82e2c661a36d2b30dc2644c035461b8546822342a6a09c2b50dc5e74192615c30f3e99fac7f9d421b853585e2c1256641ab60dc5d4c3dda15f538f587bd2c837080113ac875642ab20cdd0b60859f41169501b85c69c00ac03747eb2f219490c91d61f1b044685d6c123a211cb3f5c22cc138547eb858482e746e667242b5f5c2c241926091b0b8d8546c3e36085b0aed832ec3d4e09513c1e858443eb208c93366824743d863fa6b8f5c5e0c19a951eb8400874246c7a16f10f78832c4158215d1282155bae3cfa09c2b375c2c24173a23d90ea387d1c2a360c9b0f6d8596c85d715510ea88224479116ceb8fac8232418ca0b38aa75c30043a8e48eb0a8d82a846d8168eb8bc185bd291d70b090ea387d1c2a360c9b0f6d8596c12a216113bb5c232418ca3a68b3b5c200466720ac117b556daebf56096cb5b5c2c241236171b0a8d87c6c10b60b070ea38576caad608c8bab5c5db45889556b8b08827b46f5a0951058685672d2d708c904f68b412e2d71fd1186e82bc2c2d708010e8485c843e6215590ec48c4742b15566b85848324c13220951042d8296c2cb6151b0f8d8326c3db61ffb044382a9c3f4e08470fa38b4cc12da0c1d0ace9a1ae13da1eed046485d4c18ca22711f588e9a2bf570b09064982644183a159d04f687bb411921753063289f643d8622711ded58eae100209d9046087b62bb571e732ad582dca9b571e110a9282f62ab5709730bb98202c3a166972acd5c75442aa249ab85488cceae3570bd536fa87d34116941aba1ea9873470115eab8bbe874d2dd5708010e849030c3c2609eb0bf58cce412e60cf30fe882f443ce6090b0f05856043b123809100e532aea15674ab84f585fac667209730679879cc12161e0b205e8dca2a1571e130b098558c5c522448af95db4acc0861e1315f98228c1726387b060d8286c12e6177306798202c16e60b0b2c5e5f4ae8f7a171aae95d51443c256d2b84f585fac67660973067985ea43ce61e0b14435a4ae3eb20b38a495c7d6c2a11712b93958eb2c3a1209eb0af5877ac2fd609730eb985dcc19e6090b0aa585b2c3c360bcb0f058e024f0560b9304d28258c2bca08250ec4822c419e251cd0b025e0ae3a1208a306128260c2ba60aed1c0f580ae2bd61d730f0d9df2c11460c252d125df2e5776307aabe5c2454be1567cb9b80935343e36179323015af2e3eda444aa5e5da22ce797724b272599b2cbc861f1b066d9d72c3c6e468abae5c5a8cf7ca09eb0af582fac12e61d730fb9879cc14d61f4b0bc59809410021d090ba882344ef1556cb840c8cff2cd97494b0b519ef9413d615eb05f5825cc3ae61f730f398552c2d961dab0435829ac3e960b6b0bc59c52c17ea554b05cb99d2c12ae2d5b04a29de2cffba09d11ea1854243e3a2a40b3a5c20043ffe0b6332a587fa410321581066e856c43b3208350482858b42e661ea5040e5552e2b6e6024b2a5ca72c3d320cdd0b4182554496d494b8f2b9c52e535e1f1b0aad8336c2c0e3c3b3f599664a9c971d453fee8d804154e15a70a8d85a6c3eb60bdb23415c92e16121715048a9364cd0961f5b066d8a9042a361f1b0f6d93cb288971f230b128b152b0971de918405a12e2a12090927459462cd9167b8aa025c2c24c19a752537c5caf9c3f924f02bbc5c7de42ef20819324883372f7170c0105848795cf19a60cd35d282abc10e217410be0858c4144208c90f6d8546c10b60c070ea3859442b6a1f0d0ece5462e12621e3129928546c2bf60c07239253a2ebc861f1b36459ad8c8d175b0b3b4182abc5b4609eb05f5825cc3ee61e73053585e2cb9996c8bbdf2827ac17d609730fb9879cc14d6178b30125a22e2e361f1b0f538d8048505608b8ef49022e113229cabf85dfaccaa055f0b8b8a82854ff854f0b8f39823cc12e60cf30ac5855ac64ad5b0b85ed8dccc2d3615a71b0054c2e3f8a1de9047c50c2e14d60b8b1e6e5742ebc7a710b06569d42ec18667d32c8582934109a63d2ac85c7ffc2ebe0c4d056b5c42e3ffe75f30f8b87edc10ee0c4f040f85a7c19be7dc306569440c3b9e60c31b699e20cc37a09eb05f585fac4746175f04b987dcc19e6172f0f39824ac3c1615b931f99802c3fee500b9c049c80ac0171fff056b87ffc132209690aa88dbec10b61f1b0a8d8336c3db6768305b793334e13a2e8eb1f9c7ffc753a6973056b8597c2ac21ff6baf9c20043a126273233994bcc3ea20cd10580832b482ca09eb05f58c35ce54a332f04b987dcc10561dab053587fac12560a2d1fce87ef4186952f386569830cf10609eb0ef582fac2fd623a333e9825cc2ee61f730679829ac3dd6092b0f0585f0c79ae497329b985584136e1e17058f8763c18be15ef052f8257c3abe7983317654dcebae669730eb382f5cdae55d73b4b9877dadae715f70fbb87bdc181e160f0bfb82fdcb2e7798338815a5ce70123e3ca4b9c599c2f2e15d70bab8315c3aae0cd70f6b87d5c11ae7983243a914ca8ce70ba90eb4855a4195a60c30bf588e8ce665627385849aecc836615490ea4879dc16ee7dc306569440c146e60c330de88e8c3b6e16370adc97eccff671d690bcb57ece2f2e09910aa88216c2cb6151b064d82a9c3e8e7e42b5d9c300416120ae10b7087b84fb860cad288182b9cc1860c8311d18250c3dce15b90b33875a42aa27e33062d877944d4541b3bc1195acafd671d151b008b4b412123867055355ace1802179d3859856543b2a0b950f778327c125e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e6785849499c2e3a0b0d0f7a82c1c3e0e151b064d87b6c154e083b1e1b5499e16120c930ace87bb413da08c916508276c17b61f1b058d85a6c2eb61d7b04338569c12e2175339d393e9c2ab2353d3dd353e9e3e3208990af38551415c61e84bdd3c24e42d4a094311b68579ae74f0aa504328579c11323d3cbed3c3004161256a72a5382a9c2d4e15a70a8d82c6c2d36085b064382f6c12a20c110b0890b6c11921ea1048e9389c2b3956a7860082c243a8e1f470a8d8326c3db608870b2d8254418221611216d823243d42091d34135529e16120c932f938546c3db648270b8e87bb413da1753046485994d84d5f2786008324c10b61e5b053d82544182216110f08874c485b60ce70f5082a84ac4e09db058d8321c9c4e159d0f0e85d4c3ea63ca504b98562c3ab215590af4877a4113209e7117582c94d0094e278b8e87dd41119562785848324c904e08c90b8e87bb43eea088d0ba985a1c2cca0c9b0f1d876a2d84f0c010ffd8221c3f4e3a69113882a843a6a682784a185a32904f0b090649856743c3a091d0ba9823243ea6161104528f29412a20973042d8316c1016158b06258546c163608bb0fed87aec11b222cd04e8875643de215e90fb282f6419ce09d90bf48f7d2a38f0b0904c89f11ce58e151b0f6d87fec110e0aa70fd39511c2b3a4647048e8f224acd572c7860082c2410b60b070ed382544182216110f0890b6c3d4216a137a385a9c134e15a7058d8326c2d361dbb055d82f6cd9d56f47858485e74192671470ace87874123a175304648276c2bb61ddb058d87c6c19361dbb0b6382aec3eb21f39059c874342d861de5041e89ec4d1d57147864985c743dda1f750ba98223414ca1ec30f43832e42d3617baa323c7b6c117615bb0ffd8221c198e0aa70fd39511cf08d7c478fa3953ac19360c110b2d82542a88f0b09064985c74d0d57847858485674123a08c90b088254418b60a5b058d87c6c3fb61dfb0b8382e9c3e4e7006a3c3cceecfa9a6cbb2cd58216c18b60a5b0b2d8546c16361f1b064d8246c13361d5b0f6d85cec117615bb0fdd825ec3ef61ffb04438331c3f4e1e9b0fed87aec2ef61dfb0b8382e9c3e4e1efb2e4394a1cf80e5b6aa943c5b9c11b220430bd69421ab90f0c01058487a44152249ab046485d0413da7f9b0514828844512159ca843c2c242f3a0c933c83856743c3a091d0ba9823243ea608a50b08828a4794a5adb04e8825cc107a080b0578830042e621eb10af3855144c5a6f5b0ba05e41e18020b090bce8324c2e3a1eed04f685d4c1192166511388cda4107a0c3d390385d042ce215e7044c8ef047c317207860087604beb615450eb85f01e16120c9304c89c01c2e3a1eed04f685d4c1192166511388fac466d17007860082c242f3a0c930ace87874123a17530464822942c220a292d6d820f42d8663fb0efa8288419a963fb8bce8324c17a60c430fac91b6c11721d7d0a7e82f94162579fba17d85d7410460c230511825dc2abe08012ed59ebec2b0216b105ea828b43b564adb05d55ebee3fa2165504e694f3458721eaaa97dc5ecce9566e44a17dc5f8ce2761d1f0f5b857bc14be095f0eaf8763c136e0b1f0bd998aeca5765bbb298d9376c13226a7b2bbd82484eef767bb040055dee18020b090649965ec1712797b0a8d8246c120e088705538e4b42e820c7519fd85d4c12a215c104528d862f2f7717b0600565ee1802417b0a8d9c5ee10b6095104e090b6a82f70b090f6d87fec120e08870464831d4123a0c650446924ec9b756a7b860082c241926171d203d8546c3db61ffb04838221c154e4c9d063a8cfec2d86088d0ba987a843a6a15ed0a969ddaa80f7080106008216c12a209c1216d82484cf7741ab338d90aec2b015bbb99dd996ec2e3a7dbb0a8d8216cdb761550bedddb6ecf5495dbb86328270adb770991298d536ee2f3a4c9d2f5582232cb77159d060e91aeaf3770c010bce826442aa2085b0a8d8246c120e0887066385d0418ea28e7041e830f465f546bba98d826442aa20a5b0f8d8211c12d952bb853a942eac5771db9298d50aee3ce61573115493f6ad977178704238546c3e360a5b225dc55443aa20c110b08922ee18022f270584542eea6364ddb3c8d96ceafe772ab31c04975cc487a1e0b1e8190552ce77085b05838751caad55b3b84008300417ea09912b359386c1822693b35f585d04124215810ab988aa45b7a1d731bde99f6ad27754eb19dd524ee2a5a3a68b89dc20043a127c3b0f4085d443ea20b013dc68b8e4b71a080b0b058782c54b609730fb9833cc3d16178b0bf59bf6af87708013aed82a542d2a1f0104ae822d42f664ddb0515824ac2a5609730fb9833cc3d160beb0fc59bf6e5b46614ca7edc25cc3ae6158b33edc262cc29947db8bce966ac6df6085b0f8d8546c2d8e15bb041e87e642d860cb8b6edd726c9f354ddb851c8f032ebb717b326555576e10021d090f4085d443ea27b8d2dc68202c3c162a5b04b9833cc14d617eb14d853b6e2f4a7cdabb6dc2e349df956db845d856ecd25546db845d856ecd2895adb93d885e0c3be94adb84b9875cc1016150b34b950b6e5a1a0c00be6dc2c24192633bb3ea685544544e085b0a8d87b6c120e0887063a8cfec2ea608a505198f112feb741ab0eb757d6e11b26f5b860085e7419261d8106089f16ce2b60895282d9fe6c12e21e91048e856743dda17530571889c4107a1f5511588b2c43c420ca50a7c9256e14b20c84b8adc30041612179d064987e9410ca08c904b885d4c13da22cd0a988288410f22be905e985e0c107a1ee3350282c4af8b70b090eb89416c3bca585b04648859c123a1eed0ace5616e16120b8904f68e7b43cc9505b844a9fe6c74d1405b8e7e820f2ff370b0904f685f2445994f9b8e84892c46c7a17730e8582f2c701216f10f78832c4817a1d890f3985b2412e615e50ac58a9a2eb3709990aac5566e167222a1234d5166e2e2a36013f5e82542d337099120d5855bc2a8a17a5058491a6c2a361edb04438cfec111a5e2d10a051a6e1612) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c122cd828a4620149cf860082c2419265b0b0ba98e084154e091d0a8d823242fb6161122cd828a4152215c1216d52b3ec5ae0c00b967c3054889d52cfa86798b3e3fd60c1b04b985dcc2b160a2b0f359906c496164cf85849e60cb61639d1317685844c19a08c8a867d2d3c9b6e674f04b98562cde9f15590eac8fb0415325016b3a7c20043ce61581265b8295455814b4f8b2a82fa43ab2158b0ec587e2c12e61d730679829ac16d6152b276b8ec741169594f86008324c18a208512d279960c3dda09ed3ac685d4c74d2227105508ff3c19c60ae30eb85693e1802179d05e094d1419a9524f860082c242ca21e910548823242e8209ed051482884db05444f9ee08df444341584f8b9282f62d09f1d51188699baae09f1e91048e82232c09f0c010bce85f8c2f667cd731479ca3cfb1e558f0eca82e54196e1d9f042f859042bee3ead0edc9986afb1f60d727bb5763ec66e76370b099bc3c3c25558fa8c787f5c99561f76bcc7c751c3e8e151b064d8596c8975518fabbb9863e10021d090ba887d4411a20cd1053b855dc3c020b010f8482a2491196a8f84c89f11a951f08a3197d5ca3e166e4cab0f7b58a3e2ee256f6a147d72f4991e1cfb144098bb2991f5cbd0e7d85bece77a1efaa247cb3641611788fb1769623e16126f032cd58ecdc13da085b048e88442fe1f16f90b8757c3e163216f8b787c558c3cc60cdd1db5936dc12e60be919cc56c3e9a1e630f0e8b8297ca0360b5eb187dfbdc3bee15ef04af87eb4ca1d4d0f8f33826dca0361db6b287dfbdc2c2e1eb70eaf8763c163e0c5f0bd99f35c83ae09eb0af582fac12e61d730fb9829ac3fd60b6b0bc59e7dc901e62ed04048746c2e361559166e82c6c3e361f190a97876ec197609912bde8250c3e71480f99dd9f53418020c930eac8556459ba152f04c88554410b6151b0ffd8241c110e0c7519fd85d4c9bee52370ace936ec2bda1d81257b537de10324ccd0ad7875bc3a8a4edabcfbc76e41772152f0f678760c558241b50e9e93b5afdef5af7280d856dc9def17b33bbb5dbde2f6656f7a7bb96bdca03615b73bbb56bdebc7a0b8d048b52bde18020b0906498570c4d4e358d0bc985d0415221551042d8546c13361edb04838221c104e08c9063a8247417620a8d1038976ec75454f77853a952daeeef7cd72bbbd075cceef7f373b1b51dde1612085b10b38546c3bca1edb245d8ea8c11914377860082c242f3a0c9334db966ac67767d4d042d8316c2cb6151b058d8326c1236099b0f6d822ec3ef61ffb04438331c3f4e1e9b0fed87aec2ef6170705d387becb90e7fb70ace95b5c3c3a091d041e85d4c119208a50b0892adc2be21ff10b188a2ec112a174116c987992ff6f0b090bce8324c2e3a1eed04f69511c2ea608c9046c8599474d222711d5182fc42be2083d0608928dc11294db78400829ac2ad6097306798562c11e630b0b4dbc2c24c5da17f10ef88246c2e36151b0f8d8216c2fb61d470aed87a9ca56e1e910bc882324956f09ed3fcd828a2a56f0b090649825442c2208c918338a8b2996f3ec105ea8c012a96f08010e849f35cee7a1d8d221b9e4dcfe6e1751066882954d7697f3784008295419461e1304f582fac12e61f73053585e2c1256641b0aac8c0f411696337ae5685dcc183635710f09934de13d60beb04b987dcc14d622dcbc9bc20043a124e370fa88334483ae09eb04b9876ac14d641f5066e538de83ae76378400827ac17d67c3704b987dcc84361580a51bcb2c4499a0ca4a91bc324c3c3a63c0a11bd075cf86f09eb05f5825cc3ee60a6b0bc59d66c19b944378400874243ffe08810b00822242d1241d704f5857ac3bd60beb04b9875cc2ee61f730535823ac17e609ab0fd58322c1796178b0434875642ab275d7043e83372ebaf1fff0fce82954194608190518857342dda0a9304e98bce4198541d78f098584c82aa1f2339f253b5ea36a1ea31fb855b5e16120c930ace87874123a1753046485844ff365adab16bc554473661d50be6bc79cc11e609730679827ac2ad616130f098ad2c5f9158d7bdde825cc2f660a6b165d90552c1af1d090bb890f9c118a0ac50b6287b143bce1d370b9b8223c151e0cef057785fbc183e0a1f0f0f8247c19121e8904f79e95c2f66501b0ef79a55c3b727156b4abc28bc6d1a4656b8abc2644a38e1551365d8ff1c528e085b0a8d87b6c110e1fa72db55195e72723358bd2bc5eb417ea54570edc8820c145e363d280d9125c15320c99280b8fe14b52d545786009406c3bde771728e3828bc6c7a20fd0b3785514892e1f19054c83264b52e097305458562c14561d590af493d64a02e16af0467878442a4a318904a882a4485b61f410ae082f043c3228a1061e829543a2617a30a89822d4128616d5334b8546c39f60895339d8a1d2cd2f179d06638271c80b55a978400879cc14d61581166e87f443b161f8b0f78875cc19e609ab0fd5854ace2d544978aac8562c3f1609730679827cc3c961dab0435854ac700a16b138d582bc2ee2f0c0119dd9f534b356085b062d8296c2cb6151b058d87c6c1936091b04cd8756c3db6173b045d856ec3f76097b0fbd87fec110e0cc70fd387a6c3fb61ebb0bbd877ec2e0e0ba70f9387becf80e5c870517823646c7a5c170ba09bd6c2a8a20fd0b375705e12427fe704b98562c3ab215590af482a649eb216af280b936ac119d5017840082fa42fd22780bff3c20042f3a1e7304f98792c2b0238050fe88f86411325b8d061e859bc2e62262d041e50f9edbce154f0bd99a00adbcf1d03040087424f3f60881054085d843ec208e10f3385d9c17ce08170e8b8325c3d2e09972f1e8585c171a09172873876e46d0616e73273875642ab217e9054c833743cd61773060d8a3b42fc62042b273c562c3b1609730eb98f29414961625389a5439e18020b0905e191e1ca38e16e7102185eb4fb4e1e91054885e4485b615c105e09799c3a8e0b470a8d82c6c3db61fdb0b838232413da0a290b92874943bea17c506738279c190609d90ef48ee641495) (ReplayFast.packedGroup 6 0x593f04b9875cc2ee6089904d8824a42d961f4b05e582414555e21bcc700c2c2412124225258d75806188a75dacb00c3134da5de6018fff830542c2a1e150ef2a6805b403501b0baf6680616120c930fffb5004188a1f850ec287fdc2f5e0b6f059287494189afc01acd59c0bc10b617530a8d87b6c187608c90f4885ec4a5bdd401a2bf83134da5e1fff2cd58216c18b60a5b0b2d8546c16361f1b064d8246c3db60c3b0b9d822ec2b760cc7049387e9c12b61ebb0b838336c3df651ff25ff85cbc1322535f0fac9144a97ff0b090bce8324c3ffe0a392967823643b9e1e110b9287c94119217530f4887474754609b316588f772a3ff0801058487ffc14c674ff211294c94643e15090484823242f5e0b6f059885cc43f624f0b0fa09ddfc2b02172f064c85a94945174ff8bce8324c3ffe086d3bbf85cbc11b252cf0ee7878442e4a1f250ba98878411c62fa723bb5ddfe1802179d064982644a6be56db0fac853f41172083d0f6185d4c17c60a33061985e642e82333b0faa877d28aff1fff2baf87fdab2ff1fff280d85d7cc5be172f062682914b37e1fff31678a3b4dbb61ff704b498bb412361d1b0b8d8546c16361f1b053d873ec2af6407f2c3f87514128a17af05b78c72cf0ff08990aac561fe3ffe0895283f94b3c3b9d507f8f0885c945941407f8fff878543a2a7cd7319b9d8dc3c26161305919514414c617af3adf875642ab215e90f8c8226413f20b6f04f887a12eb7f158b04b9829ac56963cbb066e566fe3ffe0aa50ef282f943fca081531678a3b4f7be76bf36ed87fdaed7f0b090fff98bb412361d1b0b8d8226c1536151b058d87c6c1936169b042d85f6c14f60b07051382c9c3b4e157b047d87a9c59420c7b0f638254417120cc90b8892cfcf9ae63373b1b8784ca8a217af0f189c5c414514b3f8bce8324ce07e083d05de964fc2ea61e650ef6828a42fe21e3104f8821e48c09593f8400874243ffe1e33043282e4c16de08990aac8562c3b160b8b04b9875cc2ee6090b04258792c14d63a830f798292c16d60bcb0ec49880c19ba15830b128d4044cb60be106608baf413460b3cb81fc324c3ffe47df0ba98219416de08990aac8562ca59e09731d4151f7e3bda5adabdefc300416121fff0af0827043c2216110ee79477cc5da171b0f8d8576c11921fa51daf82dbc3ea608990aac88a942b1551dfa16d82484168650170eac87d0c3b160b930eb98292c6a0146df8fd282194119217530b08878c4c4a152df8e8e876a2c5bf0a450fff82644189a64df04b487fdcd1366eaab26fc7ffcaebe1ff731768246c2e36151b0f8d8216c197609510f08858443eb20943336655d7ed1364caab3afc216c2cb6151b064d82a9c3df64383044a54d7e16120c9321c1822542e4a1f25046485d4c3a3a1ec30ed4826cc197227130f828c85ae2bf1fff0aa282d1416de17af30e693c2c701260432e6685e2c3ee6160b2c5e5697e16121669063482322e4bf1f5305c95497e1612171b192187c6c17122992b62fc75a43c9a4b9f2d7b9db6c2b6e1def04dc85ecc148a4cab3b7b5417e1612166d21128e75c5a5a2581302a87c6c1552171b3d5a82322f73f0b09052d8576c6fb54b9f853a82914d33d539f922b8b39c6d01439f860082a849b3e77ed15165367e18020aa10b5087a12cb3f0c0104d08da42f33f43773cc19e23ad33f08010e84937bc11020b610ac48799c2ece0be7040b8745c192e09972f1e876341372729f0bd9910dae53f1771324f90f9c193a089d040a8785410e60a7337e7977bac93f0c0105849790cf3065b0b0f8d85d6c17f61f27348f856cc102a1e150b8a859cc10e60a731b00977bc154e16a726ed8546c163649cf0b738216c147609ed0f8e82644119209510ed48304415421740b48fd1faca4861d4705a387d1c2a360b1b064d822ec154e1fa70fed87aec3f8e165b05e1830041612401f3cc79aa3c2dce08d9102195a9c2f220ca10f4885d0411920bc10ae08770413da584f05149cb3cdb05401f860082c242fca0a15048a876e4177216e7185e8810c889e594f2927830442c2217410464859c474d15def8b8a9c0bc6c014defa4f7915bc16a217370bd99a7baf3df277b3b1b974aad3df09b93bbb527be18020b090aa082b842dc209e105a485d2412ce17e70b4b8765c17020c4122cd9a3bc15721db905dc87b9c15ce62cf1476963bad9df16512677c216c2cb6151b064d82a9c3e8e2d32ac77df35cbb1d68ef86498254410b60c5b0b2d8546c16360c9b0ffd8221c154e1dfb0b8387d1cd836179d04dc8b4cc67f61e1d0f7382234151a62cf0bbe8a3b43a6a1fad37558759a8adf09b92f375e5bea38e47eaacb7c79cc11e609730679827ac2ad61e1316a38a862bcdf0c0105848324c8b5e156d0eb682db4176e1f8f0bf78327c2dbe08530b29996bc2b3a1d4705a387d1c2a360b1b064d8246c110e08270b8387f1c2cb65baf321798bb42fee47af059782644111a09510f50888328f5f62cf14769b76ab75f179d0ae1876e417725daf0f7a857d42d7a1642aed7c30042b860c110fc89186c2e8165af8ad99ddda8b5f0c010e8482c24a65e08c50f62874dc151e0aef050f8247cde5e472f0b7b942bc2b6608150b8a8d804154e16a70f538569cd2ae151b058d87c6c2d360991042d828ec2e360bdb04a8830442c2217411a8882322a15f60d723f585eccd2ae1db935475bcbef65e1db90bd991cbcd2ae16f6a397c5dc4b1ad7b2fbcc79c0bc6c022d33306b9635aa65f604f0ad985c5410e60a732b175b4be16120aa70ad3884342a36169b042d82f6c85d5692f85538569c421a151b0b4d8216c3eb60bdb3ade5b8be1926160f060785d4aac5f0c933bbb87f5c166e0cb7053b855dc2ea60aa70f538546c3e36085b0b8d966acc5da542faaed8775ac85f1d470fa38546c1936091b0b2d92b3ae05f0aa70ad38546c2d36085b05ed9123adf9f0c0105848324c2ea60aa70b538569c2a360b1b0b4d85f6c14760bdb2ae790b6c15220aa122cd876a4791155cf860082c241822))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4e1851cb698416120c93344d877dc418a4a031c6798334a0be1f1b050a82ee419b608070f939933c3d9e150904848317c13a286610b98823243db609db0eed82f6c2a360b1b064d85a6c188e1d4706438309c3a0e15a705ce8767418ea28ad05f685fb4d43617d3228a9bd0cb17217110e9a832337ac3da610f2f77587d4c20a150edc82ee43a06de6104c6af985f4c27503250187c6c19b6b96136ed877db72c30b0906499933c2a1260cd4330823243db6151b06238751c173a0bed0fa985f4cda1221a0df30dd40c13ddde618e84b1984198a1ec5064487a243d26159305178233d4b422ead3e517198774c2fa60c330dbe2c1611fa61ed30854bb74c39a616d30c2d34ea059a61a56187b3bd4c36c0304f78797d64c2aac10efb6c986161220c51d9b824743c3a23ad3fad9f4b411926ddb28a0945342a5dac61ebd0827bc3cbe17b30f26b918528c317713f9d791863bee8061062f9e60cbc8662ed0f8d99634142a1db905dc8e7442a5e1ecf06088a6043adeb84130459ae9300c369fd31769075c13d615eb04b9875cc14d61feb05b59e7dc8279d7a185a6a9e85cf4369fd388169e87b3420c1f0bd9bce84145e1db94d60826449db65503255ab6283e7430bf534fe9280c3e360bfb0b03a5685eb420c010bce8da3455824db70fa085d043c6a6544fad0c7ffc14ea178d38d165686155685a10b556968615d61eeb42d0c25cc2ee61e732185766862f66e9a0ccd0c260c7ee1e9a18e8187ffcf9aecca105fa9a7f494064e1b0f8d8556c19b616076d50b1a85b1420bf72c4782854a046178d0b5585dcc3bd61e13065187c8c6e71c6a1bfee85f943b72fca1685076a863ffeb2c10eac85565a542178d0be1878f4a3b9d2a1855585aac12e6177304858282ca015fca1bcc19790c3e36155b066d8581cbe15cca1853aacc85e142a4a13fee85f943b72d0a0d250f628410020ca33c8d908dc2b01d8a18a7b8f1f41322258737818b31c2aa1f0a186518c1ec83add0a186008324cd3fa4a031c67983343e360cdb0f9d82fec2c0e1d27048485424a31647252025876042c620a210be08c87c5c464f030f6d829642a3628f306238278c2f260becd990c784c13d60beb0bf5825cc3ee60cf30485829ac3fd6178b0f059402d32421db91e6eae4836a431d830fa18ab04172651b50bf48589412ea15d8dc90c53dcd3fa73cacc90c2c24aa0624c71d9b9bc0c3c3a091d371787d4c2bda0b93046487b6c2a361f43042d8ceb429edee2184f682bd4182223d12461856d36c432a7305c975886b3fa1df6cb10c208c18461d930fcf8557c169ab42104c2826e59441ea218b54874b416e1ca21840085ecc3fc609eb05f585fac12e61f730679879cc1216178b0f059402c141e1d4504a2831bde5821f6eda10c26e50f8263dd0bd987f8c148a09eb05f585fac12e61f730679879cc1216178b0f059402c98060a0ec810c7ffc166a8ac10fe18208c18461d930f4b8565c12ee1d7705a78547c3f3e1edf041f82f7c3ad2e3c1055ca1f06177234bd0be7820042f660a450ff1827ac17d609730fb9879cc2f16285cf1e0c29141372fec10ad9874546c020aa70f538546c3e361e130fad85c6c13d60beb0bf5825cc3ee60cf30f398242c2f16092b0f05b47051382500b050762706c5da7eb304c693093a3830a9d297d8283cc5da692f6b6087d7bfd8317b30f0982fac3ee6092b297d8283dad821f5f0ea69e67bad830b8d3e7c65b06132217a51fee91a6c7f9e151b0571978b474d19ac18ea69e60cb8a5aac18f269417b95831d4d1b7d62b063a06c2c0f960f5a043ab1b2c1857587bac12e617730f399526b85831fff362f8777c2fbe17170f8b87edc10ee0c4f0ff78207c2d3e0cdf04dcb63043b720bb90b978773c148a52ceec60c30043ffe597f4b4085ecd8302e34105d487f942c2a09692d2f87fdc3db609db0aed8776c2c8a151b058d87c6c19367cd7042d876ec2e360abb2f959406c9bb617af0baf85cbc189a09910f28830443c2217410fac82ce42f32f440f1a0c324c3ffec6410ef2a25043fee1645280d9376c2ebe172f06269b4bcb356085b0a8d822edd28217af0592854942ea61f590f619f8cbd2836d2b0f098b8a4951d89418fffb85042f5e08453e6bb7e03c2831fff0592854943a4a1dcf672082dbc2f0ab8413e6b935b39c831fff280d85d7c16120c9305229dcf4131afc00e320c7ffdcf0208155bc0bca04148a7cd706269b2ecb356085b052d8546c3e36091b04cd87b6c12f60cdb6fc085ebc8d06f441682087c6449961558fa20c7ffc16deb8411840933342bd27637396682c8c3c25b8418ac585e2c12e61f7305f58784c2c261d6304b18edaba083a0411f49829c43cd9a0418548821c43d0a1fa10496879b3bf0379ef4fc0c5e2c58d61f7304518e88b1f0316c30ebe832e36f031fff0ffba5e062c8a4caaf3c0f1e042c8a6eaae3c0c7ffc3fee1fff280d85d7c3ffe0a453b9e9f35c131a59ab042d8316c2a360b1b0f6d822ec3fb61ebb6cc085cbc11b262cf319b9d8dc3c2616133adf8c2042ab23ec10af482a64a02e1dcf0f0882f63b3030b090fff8bacc72ce08c90b08877b4ceee0a290f09878c4a8a217aee0c0c20043ffe09853e6b932ac3fee1d4504a285ebc16def68198e58c205ad035c030aac65a063ffee6015d40826142e8a715f0ffb6ea063ffed6010ffb825a5650243834b00bca063ffeda00d940c7ffca036175f578085cbdf9020c4d15137f20618020b090bce8319414ca0c4d2cd5826446df637c71cb38216c18b61f1b0a8d82c6c2e36159b066d85b1c3db608870fed85c1c174e8e010464821b42c2247df0ef682c74107a0a290af8858c440e21740d780c28e4189a59ab38178216c18b6675f0a8d82c6c154a1edb045d8331c3fb61ebb046cbcc04c59e28ed41807cc0616120c930fff87e143b0a17af236f82dbb06031d090bce8324c3ffe52cf31678773c3c22083905ec8310c108615e90ba98859c107a20030eac878cc10ca0cc905de8e5042b161d8b05c582e4c16de) (ReplayFast.packedGroup 6 0x1f97190f91a0c12ae1e570ac2ae1045b46b81104f5825cc14d676d2f958c5914fa9a15574958df35deaa24ddb57708595db42209576e58ed2c47012090b1001825cc2b1609eb5f686d2c62f3a88d10b789c80c2c261e130b988562c14c609730f4287fac3f3240e53adf622c6fa9a09d6f858e1cc410460c230ec9825dc169e1f9f0ff1827ac12e6090b04eba4084148a155f3881bd8c4169a29470507822bc701216b9446861cc610021d096e9885d443ea208d10668826243fae0cb7063b8780416021f0905449793506630b9748109c40c3d6ddd318e81826e55a61ed318f9e87e8b5a63e6316a9885d5d2042632d6768754c792620c5748108763c169a431b0e8788e8c148a60c2cc98c5584148aa931a6ed87ddb9263fe3148989c40c90ea96310fcb644c742620a453b9e684c63eae62ed4b18877dbfc63b6310bb891a0d9c6290217b18ae8c39c631e5704229742bec630b4d3f856d8c72c627d4d0fcb658c62c8abad0f318c2a3c15de1557481098c6c13ddba318ec7877dc643e46830eb7856bc2b0a5d0af918eb94559a2177104ebbd7442eae0c574968826e5906216d70aab82e5d50621f57741885b9451da54ad0ff5825cc2b160a2b0eac8d7bc156a0cb50e9eb3343d0630a45339e6a0c685064874e418fdf44130a17450ea285b5c2aae0b970f2b85ecc88a27cd733e98235dbf025e430fab87c6c2c0e47e2fbe8c555d2fa1b7d18ee5a1684179597d1fde885b5c3eae403d2c119ff73f7a316d745e8876143f0a0c9304ab99f2c3cad8bd184008742587a217510fa88234419a28ad0e1e8ff744f5fa08d6fee8d790c3e360cdb339e8a3b58da25b0b3b418255beba3098d68a887c6c2e3609b90aab82e5c2eae0c570b6baa7443eae0a45277b6a74690ea403d0bd9829149795b1d1861e833743d321e5904828be3c3b86097950a86fb462ab21e130b09854f414fa0cdce768c30042f3a15c30aca876543dba1ddd398d82c7b8da31feb3f668306bf5a31e311e166eb46f9ae36d37aa89e20ca015aad1adc190ed48aa98ad18f0082c043e120a892f2664b462daebcd0f168c782c19e617eb0b09b7d443c25bcd18526821343eae501b046b6b3462aaeb4d0e668c3374c2fa167d1de06d346172ee4d0ea68c5915eaa20cf0f268c291591a1a4d18b7d85d1c73421d9d05848324cf4062e110f598fb4b91a309d740686234613d60beb0bf5825cc3ee60cf30f3985e2cfd8580d18b6b87e5c13729f50efa8c758c4c359f518bf1b3d442f66791ae7a8c20042f664ddb3e6b85605eaa28b511c048242c3a160b0b04b985dcc19e609eb0f358286c6e958b518e8487bc42de21f3105589c80cc2d6158b05c585e2c2d9209730bb987dcc2b960bcb05f58c2cbeaa3080b0f058a96c12e60cf30bf58784c7d923b6afca8c74243de216f105e887cc43b12090b04b9827ac72f230fae8a8c2c242bb617473796685463a1209650f52826943b12219f05c9679462f6aaa1105da6b9461802179d4810a324416820ae90b7487ba413d21fd705478793c169e1f8105208277417ba1d8f05a6829141372d6910fbb85585eb22505514d78931c3e36155b0bad879ec3e4ee8510e87a614545222d2d1ceb8779418ca17a504c88839c16e232733f016614617cafa90f428c28e5c0a209450ea287c3c2e1e17b34fc09e1fbc0a32d2d1ceb8839c2e620b31053ca5e4517220a6b0f35825cc2ee609eb060d8a3b483ad979185848324c121e37a7044a8d05c614616f90bec8232417a628751aa162e464dda0b090b87af6443e1e17b11356823247bc651416cc86f6462d4a0899175e825cc2b1629cb0bf48ab03eb230a15048a876e417721d0f048785f8c2f66d9915b4887babb32315c305fa9280c3e361e7b05fd8581c178e16030bdaa7a4414d6097304f58784cf7ca0b233f8767a463ffe4cad056a829d51d23178d0b55ada467e6241d6eb48c5dc4d1369a910edc8743cee364f9afd48c2644167221a30aa866a462fc67cd726edabb843a1eda110f8785e95d92209912acd68a46a0aa089504c89f8cc3d864e2d18d385543d923305b0f22a98442e1d8c918e84ae24413120cb7063b825dc3d6e0b4d0522826e4c31db891860085e752c428d110aca87654172a0aef0acf821043dba1ddd319682c7d0e2215f706228570c1372689b53889280c3e36160705e3826d42c06699b638869c463b72c711b6ed824bb0e230b090ab0856d44f5a0c0705038581c3c0e091505dc8546c16361f1b064d87b6c154e179b052d85d1c73420adb0ece854243f922aecc688e1044130a09154e0882d354a21e5118418955834a23e7a114d78931c3e36171b0b03b58456221e911c48882bdc3c8a1cf6c488c25143a8a0aaed888c300416120c9337818ecdc123a1e1d0ba9857b411921edb0a8d82e6c10b61d510aa88b19cd525d61186009a13ddc4266ead308c20053f021fe9040c93d542ab1da11dc209733334232da305b19c15354230c010bce858d4cc69f2118aac875642d321e9927ac788461802179d2d8d915542c6a1e35233a85ed3382309ef0f2f85ecc137208013e6ba51843bee09450ea2875bded0215aec208c291413729810dc08c2dcc4842596ecc08eb185e5c28ae104f78797d4dc2152f0edca8044d136d620d008f5884100220c534fe9280c13221f1b0f9d875ed73c2aee159f08562c2f1609730fb98242c2c1638090b7887bc42e6296c10eb7822c4156278550ae88560367c30c010aac973343e321d6f0bd2a5b048d360aa10a8d85d043db60c3b0add82a9c3f4e56db0408832e4a6be09510f61918b4634e675edcf0c74243ce60b7316de825cc2ee6173104058562c3b961d0b4b608556470121d6f040287bc4116215e50b649e1535dc30a6b0f35825cc2ee6080b0ac58742ca015e6e1b5479e5bb4dc386e136edb58830dc328ed0ff58306c12e617730ac582dcc3cd63cdcc570c2d3497a9f2e1eeb0876cc176608e56170b698413ddc2e1deb082e4c3fd60a1b04b9833cc10160b0b7270be9843b726c0310629417cbae5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1587052d85d1d57929b89046485c547c45abc9860082c241712d74904d09967c2ca21715041482e7387930b095e64a67241712f5c942e48da043e36175b05c3b5d23eb930c010ec0a17246d021f1b0b8d82fede11185c9855c876e4195e16456d2466726161215c354a4bbb24195216a90ece85d1c3e8e1f1b064d82f1c3e4e165b0aa8824542e261602f764c3004161208c90f6d8276c2bb6151b058d87c6c1736085b06238751c16b6171b0ece82e7545921d8105d082684cb3e15b50b2882ee57491a2c98600825c42e821d2d45846f326161215b3040a874542e2a16730b22bbd242a36085b0afd8751c2aa21d5132cf832a5119208c904ed82c6c16b61d876ba46232618020b09041487f842c221e9d0ba08746c15aa0b1b0ada82d6c3a5a0970f7a4c246c3ab6097b0ac3a1d252e92d749a2a1825c32e930c010ed0832148a861570c3a4c20043a120b090b1482e24195216a90aa88316c14b6165b058d87c6c19360a4705e387d1c3d3af9490490859c411de1ead16d1b8b4413d609730f398242c2b0238090ec48574419e1f94986008570c2e821603798485ed352930c01058485ed4176a0ba14f248546c3a8e1d9d0b54874b4119209711e6c8276b3c930c0105848246c3db617410464a3c2410423250cb24ea92415721db90657831143ffada48dd24c2bd41621da498bf185ecc3d5a4ddad524c2c256092091b0e8d85c6c2a360b1b0f8d8216c14f615fb0603855ec6d021d510ad9820543c2a1d150542823bc71ae358d0ff0828442c220bc90fe78237c3df21eb9056a829bc2b5a17b5057e9c4ab60930c015144856cc102a1e150e8a859cc2c8aad894dc4b3e242e8225e71b1673e2666d225e70600855443aa208210ada8e9a467761f0d0a8d87a74188e0beccdc4c2c24180e0a070b038546c16361f1b0f6d8291c14b617470464855443aa248bb04d48304417da1e9cd6c4fd6242c0e1f1b3dcf7d6261802f9890ba08f04c14b61f1b05e38570cf135f9898fa087f843aa2085b062d8596c2a360b1b064d825ec3d76167b0fe387d1c150a08ef7744856b43ffae2d15b447ba2613da0b55133687a743c1a15b4db44c20042b8608df0521b2a243df20a6f5c08820c4e25615810f7285ac419e1ca898600830842a620c39053787f3c3d72712ad144c2c246d021f1b0f3d82fec2c0e0bc74b8494e7c2f6616450ffe87ab55e1220e7784487f843aa2165b064d87d1c173a0c290f7c829bc2d466d2b0f097c226180217414044855443aa215a10b088877b0113165b064d87d1c173a09ed056a8b3135e1315c37b84a3c264dce0b08fb84c55443aa2160356f865c26130a1ffd0556826e4d1364ab50f22829bd3f02b8117aa88aacca0158b098adabcc2616aa0becd984c30042b868909048a87454128a17451b4087c6c2e36175b066d8581c178e16030bda82ed54a120a0905108cf3b4a130c01058482e842e8208210ea88596c19361f4775108767312131fff5af8856cc2e2a167341f8aafc42a1209d178048a44d7fe2085b062d8296c2cb6151b058d87c6c19361edb0efd8291c2c0e321f0fa391a0c11de0a6f0bc285a8c195a0b630609827ac2bd61deb04b9875cc2ee6090b0fa587f2c135616ab7a04858c48e4a0a75177d7d0263a120b090464a4dc42c5216a90fa0876243d3a08250bb682fb411f215cd053a874f42aa9f00985848246c2e36151b0f8d8216c2bb6155165d8875437fe32913042d8296c2a361f1b0f6d8c87c8d0608ef053785e142d460cad05b18304c13d6097305358d51c13725d0ad5f8c2c243eb60cdb0a8d87c6c14b615510ea89967c1952392cc1f8c24243eb60cdb0a8d87c6c12367b9ed6f8c30042f6a0bb504109c30b6be3af710b8985ecd8be21ffd6cf8717c619b61f1b1b40876e519e1d9f185848570c121215094178aabc5cde2f6f10a8d8241c110e0827063abbbc413861db910739d5d4766deef1860082c244f3e6f4310b77dbc610b615fb0603badc48e49e6f18f6d8546c2bf60c0706238751c8e4a0b9d0b1882fb355e315c3717887b6c2a360c070ee38580ca065e2f1f67882ae4148abcf0c178c246c7f824f42de78d1a0c14de9cf186569b22bd9e30b093cc78839c69cd8cf185848570c3eb60cdb056d8546c3e360c9b0f6d8241c104e0a5b0ba38781c2f8e09c30ece82e742c0617b505dabfdc413da0af513c882323fee30c7513cf878d4725a1f0d0b286bdc616121f2706538a15c3e36169b0ba385b6c77cda7718fff85c5c3f6e0a450bd9bcdc3b6e30ad74db8c22b52041eb71860082c242c6217c115287cdc63ffe9d7141b885cbb26e30c0105848246c3db64a8cc1b8c32b483ae7cd7269b775c720420ad6ceb8c7ffc2b721dcf0400832b483ae7cd705f587dcc2f161d5905f485fa4f86e1580dcb8c2644418a1550ccb8c56d45c461e350b868b05b12e30c010bce93274111a177d0f1aaa8442cb2083d0ba08e48cadb6151926de7b9c61306b270d738c76b43f2dce718ac5825cc14d61d03066e759c7a2a242830f8d8581c2d8ee210c338ca6bc3e36171b4138769c63e364782cd38df534535e36010f8d90a0c2c0eb110d938c7db46561d271908c8562b24e3081905518d0c45395c2718b8a97f7304e316071263ac44378e3f2310ad9820543c2a1d150b8a8d8042ce60aa70b5387a9c2b4e151b058d87c6c2d36085b0fad85f6c180e1dc7051d855ec2e3616c705edbc2c4131affb10baba40859da1ffb1f7d887f5c172e83313ea67bec61372cfb0d7d8fb4c42f39cfb18584a2ec4151e0b4f062ba40843b1e431b0e87a64c43aa215510522aa4c45a5a090965d8c2f2471cd8bb1e758a8ec5fb6209d748109c40c2abda3b18b6ba4084e2061e5efed8e96c5204271033176827bc3bee0a45298d9f35deaa2aee16d08b72c43adda5b186008555ddd621f97243a87d5caa2a0a453e6bb7e043cae81b10ba0877041382093113008cea46c9981b1860082c2419420aa17d6885823dd6317710b22a4ac39d6388b13ea68555c2daee6b10bb8bcac3cd63) (ReplayFast.packedGroup 6 0xc05905ab95f2d3ad1c05984fb856b416ae9d691c5e8aacc701234b4d7ccc75a416adcf998400a2e642ed21f6904478293c2a9ea79984dc829143cb2158b0bc5825cc3ee61feb05f5832b449658b998e84bd664118a0cc505628779c3a6e17377ecc60e662b5abc70feccf7665333216f6eeccc5915c4520ba904dc857942b5a4462faccfa664102e0cb70b5b87bbc2b3e1f9f4ccc857dc2c8a09b96fb4666662ad2e228f4ccc29155333b6990f4b825dc3aee151f3722827ac17d617eb04b987dcc19e61e73048585e2c3c16e2290ab48283c13726422db4cc2c241926f2e904e2857143b8a0bc505f382cdc3e6e168f0b0f821242c920c530f29a4a643ad21d56c94cc26e579321d56d14cc3074146a1e9d3dc1856d37933cc990ab09b5cc3d5a0bf574b4732661802179d448c85c54122a0bb90edc858bdbed21ef76e8cb1c65ee32151b048d825ec198e17413d41afc64107a1d550ada82e842f4208850656b3c637e33179d0ebe825f4195a0c85678cdb22cd74a1e6efb8cc796c3eb6093b053d8289d5fd21508e38cc5e7416aa0c110bda856d5b5d2173d698c8546c14f60a275bf4a1463a6330cc7518cac8642ca1a3199d9885c1c3e1a0b1b05a387673ba330c0705038781c2a360b1b064d8246c12b60adb0a8482425f2320931428ce73c43d5df919860082cc42e820a790438879bc195a6ba4c48cf20643a2adf690f7b825143a8a1e6f0f57b9ba41802179d5e0c85ed42b6adae90b9eaa8642a36085b0f2d87d6c3a8e60c50aa887674182215a10598828243a5a6438d50cc246d78520c113062ac86618b6165b058d8326c2e0e1f4704fa878343b39bc19860085e7416aa1d5529898546c123615bb066385d04107a7a83049082ef43afa1e7d27ac832b42e72b8412045858bb9033f0196fb487bdbe033a7e90a8d8216c3cb61f5b049d829ec180e0a2718d7983142a120c1157f4c2cc56fd21d550fd197c3b6fd3179d0bdab6ba55f6225c6d3f4c300412361d5b0b9d856ec12f60cc70493a57a42e820b5506089831418b60a5b058d87c6c2e0e0cdb0b03824245c4615b51c91827d4146a090d3f19ad7a613c6495b05b8657a62f3a092157749ea0d7dd215b50eaa820f4177a1d7d04be879f42e720c850656858bc3cdeb841197282264d74a1fe914e56fba6180215a105d088e442aa1aee98b038781c3e360c9b052d82b6ccb3e0908f374c301c2c0e151b0f8d8246c14b64aceed74c5e742b862e230bda820f476761602f974c26e585d21767061bb8ba7c4521d69062b70ba618020b090649a35a56ed20b51056885b443cce16770bcb875a5bed20bd7050487d6c19b6151b0f8d82a9c14b639a10bb687bb42ea60cad0f199075c13d609730ff582e4d7ed20a3705dc8c6bb7ed31625153677da62b5af5513e6b820055dc2791b58b4856036ed3fd69711482ea43e2a1fe50a8a875a42ad27d330f8d875ec2d8e1d0305cb87e5db49215ad0b2bbd544f9ae72035c20ad2c412adfd69844bbd0a4195aad68ceb4db4bc6c02d610d6b4c7ffc17ea8e90c6b4f55a43ccef1690533755a74ad2167778b485b5b4ad30bf564b482d442f2e156105eb856b5d2d37cd7270db6a8392d3f16905cbaf9a3e2d31d692cb96c5a7f2a21fa90bd48e024c2d6090b1a54825cc72e1be698400b88a417521d690ab487e5c2b5a791b7aa89f35c2de21ef10ac082f44c2d58669860e95c6bf4d30b090af29840c2b4a0cc911369d5ac11918a698a92b11a4159db26984f582fac12e61f730f4585e2cc29982698f5890533f8d317c50a929c4d419cd9c698f588b56bd8d31f230f09857ac3ae60bf304d58d96c159a0ced0518691a6131a750ae234c2c24192617c50e9282c94119217530b14854742b3a176d12d96c1a6135e08313192641a68906096ef034c205410e6c3a8e034c20043ffe0b35695482a4d9b520b690bb487a3c2f1e084f0b278215dc752098d05c682e3c6102158b04b98f2942a1e099169d49e67cbbde459b0b088f8cba75317770b228c7cbc7530a451b699600b87530c93048d85c6c2a361f1b0e7d87a9c6c022292e6d4c20043ffedaa9064a82a542d2a1fe7045b8263c113e0a9f04cf8300416aec22904c682e342e3ef8a904fb85915815208b526ed824ac769a1e2f0fb9b9b8417d608150e8a8d8048b3616130f538584418220a6304b187c6c12de171b21cf85d03b5531fff6eb8acaa55553f4292d7b82634973e0a66d954eeca51251d2a98fffa0aa42c9e099f51148777b055308010fffb7ca4192a0a950b4a822dc131e089f054f825753152098d05ab82e342e3e88a97c54fa2a4f33e7d2b3176662a76252f128f454c2e342e3e5def3ccf622a613ee16453c8187634116a4ddb2b41828ab81536d2f3cc7b09c485f62d32ef94c20052e520b930ff5825cc2b1609eb5a9485da4610197298ac1858941002db290bb487da46a65bb29c81082e5bb6539021053387c8d6a5209eb0af5825cc3ae60a6b05b58786ca526fd296a9460ca72f021f96fe94cab0414aa17e9059e674a619261ea7063385d4c3c3a0865162b6d4a6148a41d6ea94c27ac2bd609730eb98212c3de60a4b0f0d85d642ba663ab04ec833b417c1892985229dddbe253272704006c4a61456372d0f15644a63ffe0b930ac194a4c2f198129bccf96c3bfc53799f062f6f8a618020b0905688542417adae2985dc830e39c5308011840855656c5317e905f493d532c531d6916059c40b4c530895157182ce30c531e730479825cc19e609eb0ab590553545317fd6a14728a65fa20accc514e3e042f39f229be999790b64530c0104d082e841119e2298656af1c344536c5f0f6b708a6148a5614c114db17c3aadfc298b56af1c378530c010ba092b3c3c6a3bad052d730a62d5a6c5f0aeb7d0a6112e1e972f1e750a63b5a8ac0ca14c5e7419261fc30f118248c2a461d2304a98265c2aee1d4f048f85e7c3fbe16dd0aee87e4c14a6ffc90eafa00a62ffa9b70ffe4c2c24166ab3090b07a59242e621ffd61e48301c2c0e151b0f8d8756c3db6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1feb0b2585dad6a41bc058600a1014180e0a070b038546c16361f1b048d85e6c14b61741058882a442ca18405d57c87c6c2e360cdb05fd91c941211a805860090a3c2ce6d1f949fc87c6c14b616470ba3875442aa20a916dfc85d041236151b0f2d87d6c14f615fb06038289c2a12179d05f682cc504b2b7e90f8693c6bb7f30c010be0820842a120adb064d8781c2b6a1f0d7d7c64fe61802171b0bad8336c3e761d7b0b0385b1c3a4e9e510a84824245226085b062d8546c1636090704438209c148e0c7578fc9bd0c2e820a2105f68b88d4532b5e8f8fcc5e742b8656eae8fcc5e7572e27e33042d8316c14b6165b0b618546c16361f1b064d8246c198e0a470b0387d1d3ca2083d045e856d42e1afaf985f6a096375f317b30bf187ff4148a5d0ad57cc591d95f3174705f682e73e5f317b3497cb4be6188a9a78c97ce21e5e4f1e2f98bf1a556345f30c010bce87ffc2b2a1d950f778327c2d3e0841058f85ecdf1f215f70ab498cb42eaed2790ab085c544f59f8f98622b3d6371f3b7d118769bd3c2b161d8b0fa1825cc3ae60b9305358292dc1f31625755c683e66c020a4d2141603e616120c930ab6875b504b19f798f5882d8c5641af799e6e97334c04a1d590aac87cbc2ede086f0af487c6556f217a505e7856e42a4a2aa10bec6ade76c520800e5bcc7ffc11ce0c370b4787e3c189e094f0ba7ac9e43ffa0a450bd9b89e43b1e0a6d553c6b5e616120c93062d8596c16360c9b052387d1c173a17d30fe482fb3f2f30c01058482b442da21e0905eb6a5e616120c93044a874942a4a0b25046487d642ea61d911213605e617ea20c5695c6f9e63ffe49450fff82b5c2ac20bf5695c639e67012ea78fb3cc7d9470121fa933968a57473b9a679840082a05c4f21616fd3cc20043d02e2790f5b669e63ffae838f53cc7ab4cdf9aa79f41c87ddb94f31ffd53cc629e614eaa758f93cc7ff5c451b2798ffeb8ba3a4f30b1f3196a1c43c4f30b35413c689e613221e4d0aa8609e6100217e30bd985ff4a6e28c7904eb9385520418c79ea3c85b5cec2a9020ea3ce11e548f29b71066b691e63ffea8796db8611e62ee2aa2905cb8299c2aae09b9595c6a1e77772b079443cc75a42ad21f96d83ce41e4135a8228c83cc26e5ff72dfb90b56a01e6d8be1796ffdcc599d7f7316ad362f77ee79852d7b947dc8555cac8a6c5ec7dce5ee576521f2d43dc75ee6195aaaa8cbdce1ee43e5a8928d3dcc7fb43b620a2cc3dcff0a4135aa228dddcc585c3bee095f04db8763c163e1d5f0af78785c13de15690fab826e58b7217150edc82ee42a5e1ecf0522832b43ffebc7152349075cfb86630f0ef5829d48d69c5b9cf5caa6e46c021ea70f8d85c6cc5dac270d4dcf86e4148ad1b90f96879355d71d1b9de38a91a50251e1b984c2875142b5e0cad2e9599f4d48d2fe28cf5cc2634195a8eb8d75cd04f497baa4d0c75cef1c4148a81291b0087a9c97ba7d4cd35cf01a4159dc6b98aed832ec177616fb10669a4ab3573154d1b7d7aae62bca1da505c98560c49fa2ac0d95ceb9c50651d2b9859abb2e57972a7597114855a5d0720bf6de5cc7ffc2ebe17e3681c7b2e614ea1dcd551caf9a43ffe8d39048a8545417ca0c15056bba0e43ffe1ff704a28751416de17af05b1af4e410b60c5b052d8546c16361f1b0b9d822ec2b76090704438331c3d761607063aa79452e72172f2785aece32e73179d04c8a28a512e2083d045ea65c376730801060087ffc14720899046ca49c5a4e21e590af4877a43fd21dcf0ac082f6412427f9cde9cc7ffd72e2172f044c8556524e2d270c69cc7ffd00720ad70fffba0e43feea771671c8216c14b6151b0f8d87b6c19b60cad20eb8c87dc9b27cd704f5857ac16de17af04b9875cd708216cb0ed5821ac14d60b6b33a5738e6180215510ea8a18e415221edb0ba08546c2f82492ac31cc3004161215510ea887a4415223e2cd51cc246c3a36171b0a8d82c6c3e36085b0fad82d6d78721f153e99a00e37873e2295c1c8245416121fff741c87fdc128a0ad70aa8875446b1a1e91054882f25f0730b7105046e0e63ffee839541c82b5bd073d8d977ec6a0e63ffe1ff70484854254ee2f008e81cc29d521b21ffd79b8a1f6500730ba90fffbbf643fee0969056b7bf663d5a88d17aa89f35c3c26161339018798c2ac6158b04b98edab0fb31fff736cbcf643fee1ead7aa89376c2de216b13bbd7cf672db209090a8485cc413a21fff056bb9365e01217af47ac8a44c3e36085b2e858581c2a361edb065685a8c643e2ab320eba7e04842a0b6f04f5857ac3bd60b6304b9875cc2ee616cb053587d2c13561fab0f0d82f2c2d56b1d10bc6b6ba4ad9617950f2c823e42b9a249b041285bb32db31fff5d6c79b663ffed8d90ffbb336515b2bad98fad8336c2a361f1b048da3d6415ad8ad98fff824242a120ad77804a3d6452261f1b042d8546c3db60cad190fa7e05e4220b6ee66cc7ffc2f5e0ad7726c87d6c510242c2f26cc24242a1209310f18bc02470ce9370ec6cce0243d5a090b04b9827ac3c2616130f318558c601590d984dc87ffd9eb21ff704a28751416de17af4facc7ff5e4220cad5c2073d663ffadf68c7acc296c2bb60c01058485544b18660c4d3acfed6546b216ef45ac7ed66191e178f4aac859cdcab2f2290a8ab69c316b30b0951ac87d25a6b317e30bd987ff51731a359f8acb55642a2a7d330f8d85c6c2c0e16c70f9390d54f5060afd0bd9a4563aab3e5594aacc5ecda2b1e55985848324d55a2156d05ce8751c2e8e151b0f8d8246c198e1607358d7c5662b66167368acc7ff522b30b090649ab1642ada1d6d05b68745c176e17b70bc787e3c2fde089f064f82b7c3dbe08530b29a09643a8e0b475e2c8546c1636091b04438209c2e0e1fc704dc82915bed217f70ab48335cb75e642ec12cc7a743e2a169cde2cc751c2a36091b38818335b58b3cf99064a823743fce08b7055b8263c19de16ef0f4f82e7db0b2f16905ab761675f3279832f2187c6c2ab60cdb0b03826e4148a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf365841885a8cef165b8d0bfc8b56b46cb603d053c85ee5eaca2a271cb385e943ea615e705c982d8d04d1f5658a92bf1a419ce32fb0bf485b634acb1fff1f0c8f29411861dc33b7e85e3332cb1d1705db85fbd3cc9c965864a8285c2d6e085f7f32745962b3a2ec1685278596195ade64d0b2c29b5d24a8165f692921d3fccba2f90536857dbbccb86296732679963ffe17b77a928337b9ccb4d3720eb639962f4aa978fb32e8be5e909b6658b4bbfc93accb17b30522826e50c5241d704f5857ac3bd60beb04b9875cc2ee61f730aa5829ac3fd60bf30fa5826ac3c3616ab0bc5a319478fa328311d18230d22520a931fb8631963ffeaaa51b00a369414ea98655c3285e357f4a08c30a7b6e1964746bfa50a7b66196e2061eb5671497334c04a091b35b5823dc15eee9110e7b8546c3f4a15251fb96fe963ffecac10f8d85c6c16f62473062d82c6c3d76cba50e7b82fd42f1a7dc32881823dc19061e110a92ab8a42bd23080e5d2c29e4b0963247047b82f94182a1f450f08857e45ab6099123ed830f4108632fb5714857a46c258da585fbada94132260250e7bb6694e206ce292e66823ddd2226bbcecd2c324d72e2085b062d8546c16361edb04838221c3fb60c7519fd85d4c3ea60b254f5297335d2219ea585848bacc5ff608c93cdd87f844279b6a58a7b8fdc53342ee711cbd87c8c3eda1e25156082554836a0c19147e6aa96154e1ea70ad38546c3e36169b042d85c6c17b67103431c60a97c4f2095f0af78297c2c2e1f570eb4af1c43c9a1f2d4a52b5297c4f209eeca52c26e5c4f215ef0f2f8585d814a17710fab875a43b9a17e304b6859142f0e5583217d74296161209db0fed8d904d2d5c0a59af685ecd50f1ff25860087ffc1282154105b08259c2fce1f17054b8565de64a1f2d713c8785c14da1d670bd98591483ae2ab3431485fac19e61e0b473c7cc961372bd250f0bba4942f660a450b3385585d0721d66de92e6dc42ccddd2585cb875a50731ed258b8d87c6c3d4ea0f8c692c31b5e909f5258bfb829b5e909d525f4928583c2ac215d6d292c7ffc3bbe17df066fb04942cbdd925852d8576c4625e925864987ffd824a1d530ecb82ddc2fbe15d705a6875a52851c1258fffbca15ac4a08c50ef385f9c2e6e088f067787fbde4f21d690aab758963ffeaa250bae87d743d2e15970ebb8547c17bef2790eb48275b544b1fff7e128757416ba0897054b859dc2c3e15df793c875a42dadfc258bd9bf51413720c01058487ffd3d8a1e4105b082b842dc21ee104f082d2412ce1f67060b87c5c17020c410fc4829252f8a09850a8aa69e43ace1d4504a28599c3ca2085b062d8296c2a360b1b0f8d8756c110e095b066da19a41662f838cbe2f4be43ace15696de28599c3ca2459b267776f162cce1e5122cd8216c18b60a5b0b2d8546c16361f1b064d8756c12b6153b0f5d859ec3bf60a470fe38336c2c0e1efb0fa38542412120b9d0ecea27141662ad79311282254db62c9c50b7c87414e599c9c5a69185e73138b179d0bda82ed43a5a0ad50598ab5e4c44a0b710ede822543a0a16f8cf62c7ffd368ab6c50fdb821dc109ec444db62c300416128f4505a882b442da21ed10aa4820dc156e17896562b8be43b6dcac5853a9fecd058a1d151b0082a9c2a361f5b697cbe5e3058b1797052287ff5618acf59064982f5d7c523d43046d8336c2eda0b1b0f8d832b42cf60a47052d9180c83ae6225513c85f4c2c6e1ef93015824db618bdf6905eb828243a8a0cdb049b87c6c14b646030656a89e43ea641d73be5858db1e8b8a797da2a1d15ce8a9a71042b79d17e4f2c345433882d5b0e8b1d6959427ed16166e0c8f0b77bd213368b08010fff8320415021e6705f385c5d14f2a3450eb4a0a13468b834561a2f09c565098345c338aca13fa8b08010fff82ae4162a17150bf282854122ae145064082a0416c21e670b8b8da0d650a1db90b7385f8c148a1ffd44a2aa664122d89458ec187d0c195a6bcb53c28cbebc28b0c01058485e743ffecc4505a885b4412921549041b82adc10ee17810bc485f8c148a1ffd0bcb876e417721637051bab11414eab10505ebaf8a45d1a08db066d82b6c16361f1b064d85e6c3bf60a5b0f0382c442ca21f0d32a26b11753321db6e622c20058d0a94450bb487da594f194458fffbe1143e2ec445840f82a7d3909f845860082c25f70a0ae10b7082d24182e1f8943c28545c2cce1db905dc859443dce0ae7062d8596c16360c9b052387d1c148a1ffd05ce82fb4195a1f531b9ca9e1612aa17e938de61e16d9de1666fdc2c2005e90a0a9504ca85bbd170aa7590b8f62e1614ea0c010e8485e74717ab285051c82ee4159e1d836b3890a0da2a21ffd685087c6c13ee0a450e9d879ec2c0e16c74f28aba14195ab069155987d0cd7960b930ff58206c12e61d730f55827acd2061e130ec482c8c7dd209d104fc832f5b5d21621058c6ba1670121f43048582c2c12e60cf30b0d8286ca5260b92e342c20043ffe16810f408259c166ef2790fdb6aa163ffe1fef05a68555be50b0a4d6e426ca1610ae0b57053382e5c13ae16d77a4260a16172e09d70533bd213b90b1fff24a267216148a17b30fff82b5c3ffa8178fa42c300416120c936e82855b43ada0b6d06248792414be83050526a03e43a8e0b470ba387d1c2a360b1b0f8d8326c12361d5b044385e6c19b6165b0bd9b0c1414ea0cd70eb4829143ffa9a790bfba2c14122a09450ea88554458ce0b11041082a442f82a2997c1c62c16180215090484ac8a42e8209314e7882ebb860b8b5905af60c177a0a0b4d066b6f41778b280f8ee82c2c241926f2f904e2857143b8a0bc504248592418a61e530af7aebe4131ad90569ac82fbbb20b0a750eab875a5a20a1ef7062285ecd9eb1b105fb3cae3e3a20b15616f0282614128a1d450f3787abc2f669f58ef02ea0142e2a1db905dc858bc199e1ffd0522ae8142a1208db066d82c6c3e360a47657c6e81613a2bc05049887abc2d46530b0ba58232c199609730bb987dcc14d6) (ReplayFast.packedGroup 6 0xb170bdb8337c13be8eb5dd5a8745c176e178f044f8327c15be1edf579a8200d4669bab58400b2ad413020a4f0aa7a7cd3956bc4b50bae8208c18461e9704bb87e7d056ae2790aaf60ad6166a17b3052287ff4102609eb0bf5825cc19e61e7304858782d1cf20a0f784a8275b896b08016c5a82a04112e9f34ec5affcd43aba0c770b0f8567dc16a080f0ab4b89e542ca1e5ef05af02d42fc6fd34e05ae00a42dad80b58401abcd3fe6b0801779a87a053e6b1ffd579a7bcd63ffabd34d79ae74d59a6a17970fffb0cd42fae0c8f0f4785e3c109e164f0ea7b89e42b1e8b350636829b5fa6a1776c59afa4942fc617b3560a85ddc2ad28164d19ac5ecd7469c33585cb8299d7a69fd358bd9ab0537a6b0a450bd9bff533a6b0b090ba487d9d6cc9cd358bd9820043ffec9350b4082d44196e0bb70fdb829ddd26a1eb7784a8c63d5469e935859a929157651c935860082c243ffece350ea0875243cce0837043b879ddbc6a0b355fdc778d6136ef09505eb83115ffa9ce358649ad8d416a6ea34db1ac7ffdd46a1d170bc78327c19be09df713cae8d614be9c154692ab053d46b0a45551ac7ffd786ae4350beb87a3c109e164f713c8563de12a17e3560a85ddb786b08010fff82204102e1717064b85f8dc4f2ac15533cbc2542acde435e21a832ddffa9c4358fffaa0d43e5abfd57fea87edc14da542ed41ac7ffdffaa0b370fdb829dc2aeee2795feaba4942ac2dd250eeb7ff562fc69fd4dfeac5f8df4f29fd5840087ffdd92a0c95054a85a543d2a0995055b85bbc113e0a9f04cf85e7c2a021f01052e82d5c3ad2f2d5059a87934dc2a561505c685c7dcdaa09f77c548e2f417720acf46ea9ae94113231cb32666375773aa16a30f09827ac2bd609730eb98552c3e962d5b21496e7563a12ec69776a87fac103609730eb9877cc3d5617ab04f587fcc2c261e636f6a85c243b623468ef6ac7ffc2dda63fcf76ac92cc172609eb0f31825cc2fe61dab53dc87f33cdab1771756aa9ae581521e11556a9376c769a459af56ad376c7179aad5a6ed878bc717ae6e0f96ac747de12a0b4d5c72827dc3d5ad8d538819376c12361d1b0b8d878bc717a151b058d87c6c8dba1cfb0edd8576c197636015834a41a43c8a8e64ec6ae41a45566b0691c04829e43c8aed957e2a85c542fca0a151c5e82ee4159eaa550ff58206c12e61d730ee585cac3d5609eb04a582eac18d616130f098298c16461f237caa85c7c3a121fff05fa85e34a2060c8304a1a55557aaa1d8936fa83325b72a173112056f5561612162906588fba41192082d04e88584413da17ed68b26555613b62419058d8787410ce09b2fcaac742416120a750ec19a40c3b12281504a1858a419623ee90ad2820b4119a17ed0b9485dd42bc20cd9049c87c65f4aa151b042d8751c2ca2159d05488fbb43e3615db3f26a74a3f4ab1d5b04bd932743d0a0a9104b86a9563ffe24b30af5875cc3c3608c3412a85e343b0652931fb860956d82a5102fe2ac7ffdab2a171f36979e63c6c02094375ca878bc11861f430bc69440cb3560c83042d8316c2a360b1b0f6d82e9d20aa24b305c9857ac3e4616d36514641563a120b090ff5825cc2de61dcb0f5587dac13d639330b098784c17060a630591b6e543b120be10b14a29a41192353b0ef6858cbb72b0a252441be9a3d72b17a54d5c8a89c3e3615250b8d9146c10b6165b0a8d8326c3db608bb0add87bec419a3312f6cac2aac2d5609730bb987fac3bd624b2eacac2fd412861d090584b09c467763c3b754a87fac103609730eb98272c3b96172b0f55827ac17560c6b34818584c3c261d8905318798c3e46162906588fba46a7608cd041685fb44ab6159d0492857b43b0608c90bba87b6c2bc22a64f54ac7424496609eb0af5825cc3ae61dab04d59a40c3b1216290658828b414c61e63392f8d4ebd92be279724a87ffc2d6e169f0ecf82c7d582ac964f24afe2542f6e16df560aa7053f12b1fff684a821dc3cee09b70bcbbc255d0720bd6f84ac29b42ac2e924e84ac7ffd012a095f0b2fab055777180958bce8324dd0728715058185c0c11060cad3e6b9075c13d60beb04b987dcc14d6178b57bc61c57a62a1ffd0656bac55aa4af664f58ac29b42c1e1ef7523487e5d10f2d664e98ac7ffc2fbe081f0ffb87ff57cf21f2d3e6b9075d48d209eb0af582fac15ae09730eb987dcc12d21561053585a2c2f16a91504a28751416de61630bd76a457e6e21fff70b2b38a43ab215593012973342e5e1dcf0af487c642f5e0b6f0a92a38543c321f414b0a638563f3a0c3d59348248594299615860087ffc3b9e525f6c9285d043e360c910438878d42b361fa0e50ac3004192617a5292f8a89db24a17410f8d824c43cf61e2704fc8774c3f459c1584efa659414bdac158bb885915282a1d170bc782b7d9eb194158e8182005702a17690ffe87ab5a751b8158fffba0542e2e9a78f40ac7ff5d07208010e8485d8411c20be7040b8265c2c2ef42904c68299c3ad21ead7aa8a779460b641d704f5857ac12e61d730aa585b2c14d61feb0fa5a8f943aca93e5041885a8c1032778b066e8b56c3d621e99289a64f962f728b65117568f9707ca3b03117560f96106216a33bc5a71a5a9a19de5d3729075c13d615eb0ef5825cc3ae617730aa585b2c14d608eb0ff58292c179696e560f2980f414f2dee50bdc8579c3d620b634d08a7de504d26354e0f2cda0c3b7216e7707c8f293bdcbeee51b5a85b9bddcb0c9314a385e946c022a270592bf1a56c4196e58eb287d9531c9a6e5b8819376c1236171b0b738546c3e361db90e7d87a9c6c0241d704f5857ac17d609730eb987dcc2a9616cb053587d2c2f1615590f8cbcd9413ce17b952728579c2f4a3293635c693963d620b631d81875942c09b8e585d6a58a5d24998e5a0eb827ac2bd61deb05f5825cc3ae617730fb98552c2d960a6b0ff58292c3e961e1b0b5585e2d4aca16e70edc91b746c02a3653881855641236151b0e7dbcd9413ce17b97ab2822542f4a15e745b2c7ac45b01))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1fa51fb962dd641061db905178da35aae99375863ab0dd410a2ad74e1bac2c24e09e57bd0464874959aea099156bac250c1919cd7585178da352aea08cf6abaf49c4de9d9575850882f642bd2d2711840615d62dee0a6d4ccc6e5d7ca2216aeecbaed1d43e5ac9750bb3a61d392eb0b0968ba85d24182e99b4e8bac300416121fff7d3a875043a921e67055b821dc2cee1d77633a82cd418da0a6d05eb85ecc2c8a09b90ffebe2538ceb09b70401a01e3f4eb1fff523aaa9d43f86f5b505ef6a9d63ffeb2750aef82a7d5369b275d5daab1d5f8eac2750407a26d384eb89b504dcb82d3f8eb09b9475a8757c2c1e0c6d7e9a6b1d614dae2790eaf87ff50549b4758bceaf6d5f0ea17dd523ac540c133e083f54da7e1d7b0ea1f8f78da761d750ea987584c782d3da369a875d83a82adc2cee1d7754da6c1d63ffecfb50aef82f7c153e169f48da87fdc15ae89b50fffa94942ac2165ee7daf5ed56f6a15d77ada6ded6182ee9b4ebdac3005d76a1541060b8565dfe4a9bb50401bc2543c2d9bb5dada8759bd76bcbb555dac5e7deb69cbb58bcebd6d43fba1fc30fef826e55e6a08030eafbc2556b6a160ededac7ffc16c21e670bb385c5c192e09977adac26e51d69b5b58fffa46d4182e0ab704c78227c153e099f0bcf826e5b16999b58b4bba6d63ffaff24d4dac7ff41372af34c4dac26e50169f1b58b6f826e5bd69d1b584dcafad3236b09b95f5aa7cd42a060a970b3bb82d37d6b1e4f65bc77ad63ffe) (ReplayFast.packedGroup 3 0x9ef5123bb17d3cbeb5ccd0f58920d38beb080105848233c9ada0be90bf4859bc2b0217a5635c82484f86e1f1b0b09875ec14c61e851f76832a42aa232192b6d67bd6e20616b50f5a8246c3a36171b0a8d82c6c3e3616bb0e7d876ec190e15db065d8541d26ea6b6b063285a454c518af58ac585e2c12e61f73053582fac82a9a2f58517883f46d1a166f6aba8233c2a4adf75607aaa3d4fdfa71030b5a8246c3a36171b0a8d82c6c3e3616bb06438576c1976150749ba6a3d61612085b0b2da3dd42a360c9b050887b6c3df6714ce07ac205410e6360161d498c6bbeeb1e1147ba8c6bce206e0695dba63dd62f3a085b18c48546c2bd2091906638c204107a0bbd67386edd6e2061eb5048d9adac2a36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x88f04278593c3a9ef5b4ec06c74243ffee00d05a88262412ce1fd70fdb829dc2aeef5b4f006c74243ffed975046282b142d8a1de70bf385cdc151e0cef057785fbc3fde0c1f050f8787c123ed4a5059a826e42f661ffd0522a15d42ee215575542875a571ca1ead5e38ae5d50c528b75457a855643ab21f1972fa859bc3c8aa2f5236e85e946c02) (ReplayFast.packedGroup 0 0x3ffed80d05b487d9c106e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| pos 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 49 ||| neg 55 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 8 : Nat) ||| 2 ^ 16 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h16, h41, h65, h85, h87, h90, h99, h111, h113, h121, h123, h168, h193, h207, h212]
      rfl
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
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b42 b43 b45 b49 b55 b56 b60 b61 b84 b96 b103 b106

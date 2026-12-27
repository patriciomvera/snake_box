import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541129293831) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 79791760605869319544422404)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))) (.fork (.fork (.fork (leaf 9346855575561) (leaf 44531361898509)) (.fork (leaf 44531361898505) (.fork (leaf 44533509398543) (leaf 44531361882121)))) (.fork (.fork (leaf 44533509398541) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650327047)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119309428007063)))) (.fork (.fork (leaf 119307817394325) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 154)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (leaf 106113677893785)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044227608610) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 31338833174537) (leaf 57728185999399)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 31338833158153)) (.fork (leaf 57728185999397) (.fork (leaf 57727112224777) (leaf 57727649128457)))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 97318121824421) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124898317)))) (.fork (.fork (leaf 59927477723179) (leaf 59926403964941)) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61027123585067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 34637770711055)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403384971431) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713))) (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 132504104607919)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424633258023) (leaf 65425170161703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 135801968418983)))) (.fork (.fork (leaf 135801968418967) (leaf 135802505322663)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 119310502125765) (leaf 137826103698209809360273604)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465358) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412305))) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995625029)))) (.fork (.fork (leaf 64327672045651) (leaf 51132995624981)) (.fork (leaf 64327135158341) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))))) (.fork (.fork (.fork (.fork (leaf 52232641470535) (leaf 65427317907539)) (.fork (leaf 65426781003847) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526963769429)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725987057749) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 70925010329681) (.fork (leaf 70925010313297) (leaf 70925010280529)))))) (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15369789603) (leaf 15504007331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 141303419363565) (.fork (leaf 132507192107185) (leaf 149916247450678124873580752)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593014))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699))))) (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768245) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4309253) (.fork (leaf 4210951) (leaf 4260103)))) (.fork (.fork (leaf 4227337) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4292895) (leaf 4325663)) (.fork (leaf 4342047) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4276551) (.fork (leaf 4211019) (leaf 4211023))) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4325717)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193))))) (.fork (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759)))) (.fork (.fork (leaf 4358527) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407687)))))) (.fork (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4522421) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4506063) (leaf 4407763)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4506085)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4522485) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 1794187) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))))) (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 14698250284) (leaf 11543601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 131953610063926) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 116561923440716)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x162510b300fff2c3b16a79092c0e67075381dd81ddc0eff078301e151e1e0efb6d010ef687ff961d8b5208e7f075d81de81edc07b803e701f441f4e87d603e6368083e4c3ffcb0ec5a82451f839e81d6c0eef03df01f001f0c87c507bd36490b2361eea1ffe58762c4a36490b4cc07fc07fd03a681dac078607c381fc40fe40fef03fc03f5db4228a27028c014548490879643da21f798034859a055782a6acf8d61d8b1405a5b42f003a580ed00f0703e081fe40fd4da021f7558762d28a2ffc1d3c0eda03c401f180ff407ec6d010fbeac3b1691d1d1e076503c003df81fbc0fe703f4368087dbd68c8b0ec58946d1b21cf00eb40eb703bc01f081f1c0f7b6d08a14600f1c89e62c92163347bb568bd0e9c076c0493d9a18238a11f81d3e5894431201950b4228a7f028c1688108240432039883a5c0e6c8e8744f302bfa5c556490b42c5a1c4398559cac3b16490b3428ecf03b13634c3aad61d809340936073303a9accec249c1ffe58762c721680508640730073301cf01d1c074a03a621d380e8887416c92590587ff9669cb3f4873403bc01e04b3421e1a1ffe58762ced83a681dac0f8703f903f5db3e01f7a25b767a21ffe59242cf3a1f95155e059a051d84e580afc15a21ffe5894432a01e590b344248455790a2d15f459240f97214709cb418b9b14059d6463b83a5ecd0d66f112f458762c4a21950b24859c72cd0a3adc1ef68f766c5ea13b809e209df8b2104716c92011f80e848e876c4c2275809e209df0737b64f839cc11c5b24859ae44f3166d108fc07426c4c0e87ac3b16490b3428eb707bdb62f47bb561d8b2480790439b01e380eac59050f25062e47ff818e40c740e9f07fd361d8b31a849a049b01df91df48ef76cca96659511c949352813fd50ee1589444eb0279809e209df03b821dc9b2c23b9e0c5cd8762c4a364a4b2da8c060603818140c700fda47e7365e913ac09e602788277c1e5e87a26cb087ac87dfb64900b3405802cb9a28ec272ca502b12886542c9203cbd0a30059899cd595f6cb483eedb0ec5c7eb12889d604f3013c413be079543d023d590a300598b27d595a03ed361d8b248591b0fc358762c4a21950b24859496c8d81600b2940792428c013b8b142589862cd013c413bf1672b249545eb27889d604f3013c413be07906c4a214601e748f4e6c50962510ca92076b128d931428c162510ca85934457d16286145d62510c480654b2555894431201950b248079060f022be80b313116b0ec0ec6475fb61d80b3452e2b0ec0aa6055381d000ebc07b907cf83e6980f61f2a18b6d9054290014841cee075903bb03db81efe07c42c878249ec85d6251144e0518204f0f1bac4a21660b128865420391213478dd640d152d008a16ced8fe42de01d241d9d6342124e43b92c68963e585b23a1a08008b676c66a24b8125e0498024c83c3816dc58ec076fb560d15f5213ab1288518057f962510c48065403be2166261a43ffcb0ec0450039883a980eb40eba03b203b3c0ed4876c03b136349152c0760475f21601ff3c27981d7cc2d90ec158cd43e090b647e3d63090f700f9b03ea8249cb1288624032a03e590b000598979558c047bf43b9ac5ea1f1885b21f9ab14885802c5a01668b16e34a39087078e451d901294a0425e8124e5894616ca13b80b340598028e01178b12886540f1305ab90a9c3c820a274590857f961d80f79214e0b31625208e2862e6c3b01678167e07e943ee303987e3561d8b128865402c048dd87ff961d8b1160ed603c301fc81fae8ffb4493c061ac3f90174b0ec3e7507eda3ff81fee07c803ec83b780fc0875180e35876024d012701e2c877e5a4703bdd0b340a3e732d0b06059783ffcb0248652032a014f00a7c054002a08150880d4409a2a1c9027cb0a88ea603aa01de00ef4078003c083c1c0f08078643c401e241e2c94372a9c120fd0a3c3ec6459b8ef787ff96088b0a0c05e1fdf58362c1e32110815a3e672030101709090405f204d8e9ac0fb2543b5fd5b60fd09e21467531d0fcf42c00519d8f5c3ffc1ff40ed607c381f500fe5607a1ffe0afa2c1581ff01ff4076a076b03e1c1f4e07d403f95820a422102b47cce405c24241017c813640ae03ecd81d87ff8ffcc3fc43ffcb03a3e6e1ff73e672030050dcb02e07986a8b8fcf83f03604d09e255341e8d146774950c5b47ff95fc5147e05200290839dc1cf40759075b01dd81dde0f6e07b781ef81efe07c007c321f100f8a57f2449395fdc909a0f1b44f3103107bbc289c0a300f77478da279a12f4249e04fc316d1ffe57bd42ce02ce816760746074783b1c0eca0efe03c003df81f360f9e03f703f780fe28fe607f395f3dafa0892702d8a35390d50865a065d019641aac0cff06bb028debdfc249e0304249c80c085b146a721aa10cb40cba032c8355819fe0d762be122bf83f141f89af7e89e6818d0f264a6e3fe587ff954cd144e0a7e053f829d814f4564707fd03a681dac078607c381f500fe407f803f2b02a91ffe0624028c014540f2c87b46b54a2a681536054502a40e93813bc04f01cc3215f8adf804716ba7a1b151b1c86c846cba1b181b1e06c90366036681b4c0dbf037401bd80e040706038801c640dac0dc606fb038581c4e0e3a06dd839580e302d0d6ba015da011b48466046701201aed4894f026402e190ac005666bb7a17e132ac18b918f4ba2e42d282b5c242c265d142c27fe08e2862e446b022dc456604806bab831e9aeb2099744b702e190ab005ee06130b9e84fb81321a2ac84c9aea2855805c3225b80c40144a0acc85756fd704716b958b445ae38d73c2ba001055119c08da445b95ac5090086d142220b3bd099411c50ab208ba04a7567686cd2366d0d9c8d9e43630363c0d920d96037d01c541cbc06e907030383c0e2406f8072356d9836e236e90d8c0d8f037401bd81bec571f046d22338082a894e9c8508ba020aa12dab87cb445ae1a08da445d15ac5082a8d9f4369212d80d8c0d960374037dc132e89f783c5047143172235808cc08ce02402105510ec055904a7021191b3486ce436301b240e5206e154250471431721b610db28db643630363c1b2c06c506cf81b700df4070a071301c541c8e0729072f01b801bdc0e0e038881c881bac07041686b5ac4adb20c7a6b6421198119c0480420aa169570f55b4c082a84b62b38a265d0c41354e0ab2094e2055b59cd0acc89974a8e864850ae80ae7050b86518317231e9ad80041542ac959cd0acc8c2625b9047145ad01584096c567142b3210b90c42844402ec012010b58057942d282b5d911411c511ac08b7045d01201082a844402b0bff88238a18b91ffe07de6025015f8acde8a8e02a5015388040ba49037421ba50dd48dd643630363c0d920d9603628367c0db806fa038a81c701b360dee037f036d8ad000c7a4321159cc082a88ce02b0812d84076842e445ba2a28238a18b97fe40c9a2b3895920082acd5302ac822e811b4884642332b42845d0253850342338096c144a08e2862e60102e9240dd086e94375237590d8c0d8f0364836580d8a06dc037101b800dfc0db608761594018f48a57054f214d4090088b702d282369090a88ce043b04158238a14d8153c8a560240284c9091c04448037096e302b062e6b1c217040b840c060603818140c72063a074f83b6c7fc685180797a279a639418b9ac48863c074701d200ec8076603c083e7c1fbe07f003fa101710c48051807e323c9d13cc4247457d4c45aaaa95584ac2485e003a483a581d9c076803e081f481fec8518028a83f1d0f2889e62123a2bea5b1d58400edd582e0a30560b439883ae8a9f61d8208e2862e6afca2918148e0524073d83adc0f7207c22057214600a2a078e43d7227988040953083db55a803ff101a88134543907fb81f600fb20ede2ad5a25e80a2c051405178fead15fe55ca454d813c413be0f4647ad2db2d28ce897e0260915c10cb28cb6432e2225c0894065a065b832e81a0e0d4e066f033bc1a1c0674035f0136909ca8bce05ef956b05fbd571874d6146715010fcf87e7ad28c81c044090a5092a143c508e3f436481b687e760f465b65a519d08940659465b219710cb40cb7065d0353819bc0cef033a01af88cd6e2760f30d43b457d53c0828c01454ab408e9e076d03eb80ff4536f1e5d5598421901cc01cfc074a039aa279881883a1aab1085c0074b81da40f2a8f6744f303eed15fe1540438f238fd0d8c06c9036281ba8933d55f1ab0889e6268f8791857f557f873383a9c0ef241e01dbf0e8707cb937903c8d55d8aae48e67075381de4a6de3b7e153e0e7f075d94dbc78f555a515340a9b02a40279809e209df078f81cda68f53114a3264de303c8a1f690ec226c10eae40cd824d024d80ef00784078b23be90a30077044f303bdd0b00425209930624032c101a8813454391f33a1268126c049c075301d500ef0077a078381e100f100410077ba3be90b000efa6a9ca2a6813cc0770428a01dd5166ee6cea88320fe13cc04f103b821dc928cef8a2124e040047ff953d1102c081702280114408a408a6039883a980eb40eba03b203b381d9e076a476b81db0100c04062056b53f515f407606a8b01d5513cd038a15f63f972a839022d0d7286ba432d032dc1a6c06a2034c834fc7b3c8b5b1ed0bfa485dd87b050bbc0d5646aba1968196e0698069f01ae61cf41d81a9f2075544f3425aa41602d990b6485a21fcba00e85b3a316d1ffe4d112a5aa2de816f606000300818080c620e9b074f03b680f1007c607d701fd00ff405b502dc01ff180be958e435ca1ae91aec865a065b832e80cb20ce6069b01a8819b40699069f95310a992d4cb44f354caa0f00519c7975531483c00f2e4277293f84eb27f9857d152e01e5c94670cb00100115f654b9420082ab813dc668a157f003a13cc0a37206307e6820022d9d1ffe545d424b024b8125e0498024c81cc81cce0ea7077701de41dfe0782078301e1516dc05ba204d21890a9320edf44f31078115f44c340ef9097a2a419521115f404ee057d862550ef8cc45433f233f909e209df032d032dc0ee28ee66a39a1a100d6204498185249378d75471457d013b815f6044a044b81df1988a84f104ef81dc51dccd473432d0341c0d61030a0d0c0d66486744765352a261c1a9c8d4f61f1a1968196e04f104ef833980d0c0684035881dc51dccc0c24224023b90a62138a1ffe53832035150e4a8ac0ffb451f40aaaa2021268126c075403bc01de80f020f0703c203c59691c0efa457f1511112f4483f44eb0f9e6a1c41dc113cc051e144684caa057101707f568aff02b8d438a02d9091c3cc43999fd4c1470a77c405e1ff98fea47cce409b242401f64a780079847e7afeada7c889d6054d02a6c0a8a054802788277c1e8c8f5a5f142f6a828cec576465b21971197c844a065b832e8197e0cde0677834380ce806be06ad150190db88dbb436301b240e3c0e2e292594fc8a53aa706a7d053f229f4a316d0c5c853a029414f190c64a12e04772ed6c0db08c8f048ba1b1818f4c66b038a817b14e0c2d9d18b68b8702df22578a7d2853a0294084fc272c43c4a1bc1ca50d8c06d80878d3c6a070013b8a7be94a12204ca858d14078a11c7e86c9036d011a069463f3b07a32f8a128ce8659465b219714d30865a065b832e808940d4e066f033bc0ce806be1054050dd0a50212e047724d788604245e13cc40c61f9f049a049b012701ccc075403bd03c1c0f080410078b2d2381df4d3af44f31094826542d9d18b68fff03b8320fd09dc0a9a02788277c1dee87724773af8a128ce8659465b232ed4d308b37032d032dc0cbc044a044b8341c0d280d0e03470359c1a2c5388027a0e7000eea8a5e04ad8407d141c86487c530a4e1e3caeff5137e04de32d50b67462da3ffc0c48519445bb817800bc205e205e301d241d2c0768078381f040fa40fdf07f7a3f1da6dc89e681bf079469002275815340a9b02a281520152c09e702788277c0f548fba42c014c0d0e2a87164717238bd0e30ad3643630363c0d920d960366036980db00dbf037281bd80e040706038801c780e420e5a0368037181cbe0dbb072b01bd41b2e532542068156411740566446d21580a6728bd6a419532a45fb05474413c8a064280affdc09ec850c1064a1945090a8b4e0ca7a168509a42fdd0ae81921056f2ffdc503411c50c5c841542b0815990ab004ac2988a22dc11ac0480515881249085c8b57063d217b0a61c8bf74643a2be846d227fd119c13da08e28c8e4e5ea16840b4a08d6024028ac4090c049245a72dc883173492ca53a52e9020aa1b150d9086c60364836980e040706038f039681cac0bf74caa831e90be80b8642ac0159932ae857402d2821e856f411c50c5c85612966217d00bec0b8642ac015990e048e0643630363c0db806e203948369c1c1c0711072d831e932ae85a5043d0dfad09008aee02bb01194249418b917ee871e471f238fd3c4c86c606c781b241b3e06dc06f381c281c4c071c039481b981bdc07220703815990ab00b8642561498d0ad40ad72955231980c2a0a06428022358938e13da08e2862e463d241245558b22224e38181809008f664243030d8458c18a20c5c8bf605eb017b0170c85602945031e96b7807294395210550d8c0d8f0381038581c4e0e3a24f70566a9300b4350acc8ad62940254750e4286c603629498c20ad49d8082a86c546c721b181b1e1cbd470b0442d16af235a08e2d2634363072f5116e08d62934812011b748d8f070b0389c1c7526aa16ae044402bca12490e188d960dc9070a071301c724d5411c50e048e0643630363c0d8a06dc03710379c0dcc0dee0391010550958151d050321401116e04f6424021111099410340ab208ba2913a1c091c0c8e07438221b181b1e06c906cb0379c0e38072906f701c881c7e0db6046d348b92a3a0bd60280a2e1909ec8a1602b001430e5f418b917ee995502fa031e9170c8c262717062e4c85815990ac00b8645eb148190d8c0e47039483978a4188e3e5cfa2363c184c0d9b070701c4418f499444423217d8321a8ae702ba821d9b6b418b917ee995502ba031e9184ce7fa0e0c0710038c81c789320857417ef051c07dd303800b0004ee1a51811c50c5c94a1220489108950a48bc0f1421c791c7c8e3f439021b181b1e06c906cb0379c0e520e5e06cd81b800dcc0dee070701b681bfc3f3b079fb47010c0c51ce452b8295818f4848045ab9474c082a84446c3505590c85822e811b4a0b30a050a9e68e4010550ab2190b045d0a068238a10340ac2056648488156011b484ac416f047168d782a790a5c51a0020aa15840acc909102ac02369170c88b702fa012010922091f0af9062e42930295c18f485f61079a18580c5086b9435d21968196e065903420d30c26cc1001082c266107b3230d80c5086b9432d019640d1a040c4d2c9d4382345190841303a5c96fe3a1e08008fff28a8a1028086408660433810d00e600e66039e039f81d1c074a03a621008080a08e628bc83a197dac073544f340c4857d0147018b6874168ab2275813cc04f104ef81cd51cdc8738457d8fb7d7f2e484728b2a31780b443f477eab0c5b5fd2218c916b60c2f02990fb990cb4066e069b01a883290846402f802afc2cb43a1981c044091fc7a5286542c100116ce8fff286122a7c0aa0055102a9039fc1d76077a03dc01f380fa20fa74202016d80b7250fc430b0a92915f40c5b687f0a954185e0c3607af34451181e2a384319219681af68d3e065b833781a8c50f844eb0151413be2b1943d2a2bec08942a3445ad84ab9164e890f045f9372512b41569428921b181bec86d806c7836ea18143ffc1f2ccc4544eb0279809e22b19478f23cdd112e5100432d019b01a0e0d3e035802c39334485a202f4101d86730feb151c428d8186c3d7a54948afa03e4a147287bd31147cb4a954a1dc0628435ca1ae90cb40cb7151c234fd52743ffc0c0c0c0f0860219681a0e0d3e035701ac00d72062945dfa3e590bd04c4544eb02a681536054802788277c55d48f3743d2a1128112e04c004c3013690a74212e151a22c990b420d4646a3a32dc19740ce706bd8343c09ca8bdf15563c1487ff938641d340ed603c303e1c0fa807f203fc03ffc0fcace3d03cb228eca0a827052841942b80c50c00fa15306b946bb2196819740ce6879b0b67462da3ffc181e0c161365219680cdc0ce60351035581af406c121e6a16f90c648cba06bb018a50ba00ba602e901f7935e24c9802bf02d99169e430763038325d1eae8a770e0682778a030409d1a4a07a1a8359184c16ce8c5b6839016c916cc864902d1056290c64865a035f21ae41974062a43561d2b85b3a35390d50865a065d035581aecb40608008b6743049415d0b440b6646a7a1aa1196e0cba066d034fc0d800d760315217180b88058a65c02537a0a7c316d4d4a8c2f27e30afa07ff81f7908008b67462da3ffc15f64ee82809a29ec113404ec044b0113013b60f5743d0b40610d7286ba46bb21968196e0cba032c8339819dc068906ab035981af40660067b8345c0d50501c1fd6018c99fca8b4f05f3216c50b6805d410172430111dc88c60231016100b0a0b07027a8103109f256a618b68c2f167f9405c31953c66586cff910cb40ce606bd4f96862db3ee896424b0d435ca1ae91aec865a065b832e819cc0cee067d01a040d0c06890351035981af40684068b81a400d620cd6034b01aa09f2a0b67462db3f850b684fe867200266c7f58063245a7882a011dcbb5b02200beb0096490ce1ffe0be61fd60316d0c648b4f10541948820022d9d18b6ca0d67e0013387f58063245a7882a00b628a864ca42175011dc90c042cb224380b08058504630118809ea040c67e2014a5290204fa441b089b8200210e48184841811373fac062da18c9169e20a802f8194885b3b3cd49f2686b9432d0339819dc0d6606bd13e589f5a46b742e84e438238a2d9d18b68fff02da0feb00c648b4f10540652117cc88ee5dad812180f68c0204374237590d8c0d96036e036d8695a120218b68c2f1fd6063285b3a3ffc9eb407a167bea1744186c46b743da33d381eae8967026621ba11bae86c6036601bb00de40715038282679d2143ffc0c50c00f03030303c8d6e8b9f202513d7c1eaec02a201722e190dd086e942ac0253c0d8c0d8f02b321b140dd806f206f3837b80ac2099e020aae9081174b3c69c7e8532029884ab8425c16c61ffe4f1907abb3d388d6e8b9f0252014a8133495b5437422f78a8cc2d9d18b686092007a1718185e4f414673219d90cb40cbf069f035fa4d84316d7f58063246bd235ed0cb40cb7069f01ab81a8c46bc259305b187ff835391a9e86a8432d032dc19740ce6034081a881acc0d7a0360834fc1abe0d76277d81e8513364f1907abb3c6c8d6ec00f46178e778ca7c2d9d0ba0653e16ce9009437421ba51bae86c606c781b300d8a0715038e01c680e0a4f02235ba2e7c0ba20b8666a9818a10ab00bde03030b9e85c39003d170c861602b0012d40bf22eea18b6ceea1f2013bd5801ec3088c050b67462db1add0ba205d203142303c860e863245a78ad0464bc2d9d9d9e316e16ce8c5b47ff827581534054502a4013c013bc07a147abb39019d9a8d4e46a7a1aa10cb40cb7065d033980d440d7a069f8357c1aec46bc23014eb5a761a1965196c865c465f21968196e0cba065f834fa68c42d9d18b6c61d42250225c9d628ce6433b21968197e0d3e035c835f89d4c46b742e8938fd9a9418a216cece952751a19681a7c4ea6235ba17449c7e85320298cc89a30122d6c0b451a3216ce8c5b4677035e80d824cf0031421744185e46b7431922e380b8805a28cbf0b67435ca1ae90cb40cb70337033b81af406c10342139890db08db64363036580db8070a071301c540e084e7f2722c6b78238a2d9d18b68b5a05c382e380b880b86426d215800a74052802b328b19386e06325096a12180b628c8f06178325d117e048042d60168417be3222456b857985b3a3ffc9c8c46b745c70171009b4853a029408b19386e3b5b1096a12180f6888bf2181223690db88dba4885a1b181b1e04b60374037d8143c89f7132f0b6742e80174435e2674e132e8a1681574b218d6106286007cd859511900dc8a98c8a302770519c41768bbb0f60a17787e4a8d56465d019680d220696035a01af81b0c06b9062da3ffc800c8b5b02d1023b97f5e06324533018a1192e8a86460b0161017ccc7130a534d4026a91383c9c204e1325950791857f12e2996541e3a96541e560c5c897a26f7a1700178e05e402f2831d81d2e0769031a01f9114764e0042c00fbb87dda2fe90e3c8e3e471fa1b181b1e06c9036281c281c1c071103750381c6f6e99445d1084cc8238b378c9bd00a3b26f0a11f896663a1e15fc0fc603de03a1c0ec3037e0f724dd71f2f062e66ed1091d9bac8afa031e12ccc7e3411c511f40761457f4c458238a18b9848e8afa26aaa29180a480479023e018d818de07bc66e30f76862da18c9270520be111e0afb26d9026690dd086e943752375d0d8c0d8f036481b300e2a0e0e0388838fc0e0a4db326bc0b8685eb4a6e85ad135e080944d7f438aa1c590e3086c606c781b300dd006f6038301c400e3c072107138365c0998baa102d3016b03c60095a030a812901e6ccd934ede1070915ac159a29ac07a466c00d9a50aaa09ee0933814050f5c88ae061b029789b068609060791c76390533cc0c50952c9931083e445b0b8666a9a12980b9804a802e70d9a8362c2e7c0be8056005ad128350c124d63437421ba91bae86c6036481b300e140e26071f81c140b580bfa42b322b582bcc133112b404b504b701e910f5c8c36052f018a10d72865a067301a3481141426966640d80fb5127224f9049a049b01de00f020784077d3352584a0a23a181e64fa09340936049b812700e68075403bc01e040f0920ea13ac0a9a054d81520152c09e602788277c9a6887704773b34483b9534c41e3e07369a552a232696134a90e72c5821cdf079c62c107a6a69303ced1e9ecd120f234d2243caa1e819a243d5a9a3a078e268f216003c85208e2bb4a88c8b3c858022bb31642411c1ab80d720d46033a01af81ab51b1a5447160a0c5c8fff02e08170817fe0c060603818140c700639031d01d381d3e0edb078781f580ff20ffa5ff1b33d81e5eaa2307e7333d113ac04f104efc5c884f303f3915fd339a0b4405280887858a85b3a316d0c120c0f031291add0c6485d0105402d3c64bd33210a9c0549054b843b10db88dbb436301b240dd006f6038101c780d900bfe42ff22f6c0f4489db266803f6952803efe99960f2f47dfaf6a508d862865446458205f787ac87dfa1470990c897a264403f69996c4b0d435ca196819cc06890346827b809e84c6d03daa30da645c27b898da07b545b3a316d186c4c9243048303c8d6e8ba6264c219681a9c06ae035c9326c0c648d7b435f235f9196e0cba065f81a380d14067699190b4f029811a682d8c316d0d12068d06bd013d078da283a0c5086b9432d033980d12068d027a023b914bee76a255c674e5280859a25b70f2f62b53228c98f4c59a0f60a35590cb4400106a712b742d603f6a09dc0fbf62cd12c2428ce2c9803d1214a8b8ec289c0a3005150797a1ed598c04c4c662ea1b151b1c8a8e02a501b181b1e06f606fb014057b0e1442096c08ce1cff91c5a62621b151b1c86c843630363c0d9206d8037b037e81bec0dbb087608b35150e05350885a2fc8933a10550dd288ba04a70363c1bdc140a08008b6765e5224b8125e0498024c8399c1d4e0779077f82db898688a27028c0145496c63b7e1decc0e02237a528448844409245e0b43581c40edf4a6d8d28c85b20efb6542878a10e3c8e3e471fa1c810d8c0d8f0364836581b3e06e2037601bc81bce0e26038e0391c0e520e5e0370037b81c1c0711038d01b681bfc4bdc204b2112897e2855902ac01590082a8b8642fa126a90ad40ad7028e0fcec2122099e24e3926b00ee88ee6461b0406914bc0d0f49c40a0e82b332e540ac0056105c32105517ac499042ba02b9c0aea4a21027b031180c5cb9f444ab822e8184c09ff50798c7a833f233f90d00865a065b8197819cc068d06bd01a100d620d77204801dd1146c3f3b03b8ad4220614100116cecb8a454f815400aa40e7f075d81f38971e07c960700d28c294242d903e62910888124a851686a78a10e3c8e3e439021b181b1e0d9603710391c0e5206e0070701c440e340dfe25d1a1564082a851c21774b9142b001584170c841545eb1264115ce057525ca928841ebcaaa3430339f482a202a3c146c08d7934307c94a5085668513814600a2a0f1e612e0f5ea5bfa2a98154e0f9f03e52f89520188729436301c082b341688a87411c50c5ccb334513829f814ec0a7a028c814600a2a4b6165b4a1678167c05a003a401d980f6487dc60a1300817b65235a08e2cb63421a810d810de4b310e8540c662ae8758839b01d581e4e0f1a65ad01e4985b21e42160c079060700d28c909e8afb0a5089108881248bc2542878a10e3c8e3f436301b241b3e06ec071301c700e5206da1f9d83c5d133c34a703c632cd0170c85f402b0015990ab2041564d5223380ad44982938f0b878ecb48dd45834b24a204922f096560b8645eb0156245d417d14a0ca88c806e482c2451cb2582c88b0ea56ec54ca58381f70962d159a16ce8659432e232f90cb40cba065f81ae40d7c0d5a2129862aa588225e854464037241602bee56ec1d081d7e40e20f2106294315218640c13283609dc1467587304716237b2bc1086a04360437823f8294244091686b2be10ac0056405c322f5a45d415990ab00b866460a17d00bd80af6495f15e7a4c692ba51e4eaa23201b920b00ae32b76294240e0028e011a00ae24409122112b210eacaa23201b920b07f2e04ee0a338b0e54e7a8bbb02ef100191aac8d57655802d6c0b44065a065b8febc0d720d3706a3018a1157f17660800b4a325362a88c806e482c2542878a10e3c8e3f436301b240e5206da255202e19170e055802b321584082a841602062fe5c09dc1467161ca9cf5800c8d5745ad832dc11dc94790677882957d642e7c0ac03f2542b3232e80aaa0559035f01055108e109102770519c11b4ac39539ea22b81aac8d57432d032dc1a7c06b9069b83518157e40066185a2d6c0b080625164d06560657840310e52872a43630363c0e0c0710038f038581c4e0e3a2538215800be815e742b322b580ab249aa082b0b86504f015608e4e2fea94080415420b015640acc856005c322e1c17ac4a0d430c929350bec0574252ba40310e5286c6038301c400e3326420c5c9e284e9508be929848e3e463d220f81b1e0c8721f50b6745fd21c791c7c872043630363c1b2c0dce037601bc80e5206e006ef838380e22071a06ff04030932085750573928841e34ca23432ca32d90cb88cbb641c21968196e0cba032f02e980d72068e035f034580c50c090460b04f4820032874206499846dac9447043b0570878d212f09430887704ab1fdc8a25826781e2e84e803c6229788c3a887e238e919318011195216cec6b702df235590d58865a065d01ae40d7d022e0800884702b0815990aaa055805c322e7c0be849bd0206327b520188729439521b181b1e071e070b0389c1c7415e7456b49aa8f1421c791c7e86c603648367c0dd806f20385038980e380729036d126a92122056a056b02b5c938e0f1a461b0fce82896099e078ba10e49358078c630ea11288c98c6b76332b003d16b605a21162a149a33dc11c50c5c897605dd210b90c400444063d2120114b6c88a18b68659432e320e10cb40cba235ba34f81a9c06b9035f1003d185e063242d1080bd0b2216c6088a04ba09d10471431722d6891ac8af6442b812401774864e0b5904714317215990ac20560020aa3118170c8bd624c8215d40ae80ae702490b41c0900a2b818f50ade4c90820f85cf411c592b488a7022a0115411f6081f047b1215488120a3b93030ad7306704cc44cd300b8129e0b8642ee0176892c6871e471f238fd0d8c0d8f036481b540e140e2606f701c880db4088f031722d68111c057c446d216b10a920c66030a850185fd217f90a94100c4394a1b180dec07210a8e85018238a18b992ac85a081c5047143172223c928886c546c72365d81c08a3703630363c0d98059e059f01ba00e0c0e16038c48e08238a18b9927c859e242a91026468428dc08e2862e649029b6d926412a56032a1ba1167c06c620e7c8ff8238a18b90e2a8716471721b181b1e06c90374038581cac04cc44cd24031094a0b3e020aa1585d535239c92048715471721b180d920da6037401c080e3c0e5602662266991c2847142ac810555634490905ff22b7d2018847a10f50471431730709167c209e567a0327c2ff523fd0d8c06e83a730471431721c2891ec855802ac82e19082ac8ef56350471431722b6d0adc8bd605c3323b590aa8b3e91ad04cc44cd247340bb80bb7041f404e8383238390d8c0d8f038a81ba4e9cc76f02b342669838a48d6170d04714317323550b3c0b3f03f4b03983ee415820e1d22e4919648cf03c823afe070c28dcf1a5233485b21e4a81c4c2d91d8d0471421a810d810de074543a122abc91748bd602f6110242d540b8642b002bd90e14bc771c2d22ba15bd097a0a50922cc0e8404ee24452ceea070011c591448435043781d15155e059a02b2b10240ac0279245c321958195e0bd629a90afb8a99047162049222d114e0456076322abc0b34056542b0013b8170cc59a05eb064280c280eae458fb16080e1c8eaf46c7838f8a6b522258b34519e4dc804ee1a519166890d4056642b081580082a8b8645eb018b93260190a0806055158b38871e471f2e7d10d8c0d8f061301bb01c1c07110ca2231e9133c05750537a708820021564082a884702062147090b0079e517f11608093c2366421c832e80d04068503590133a0614ffc017b6052a2e2f06e84a2dbd5483f0a1f690b342d13815f40df8ad50a3b801b04ee098927cc83dd2946b0d293e671dbd0c36080d24e65fdcc1709ff1c14708056ad3609cb2434824d024d8126e049c03c482df816ff11720cb2865c465f2196819740cbf035c81af81ab500461ffe0d0e06b39ff086a721aa10cb40cba06ab035e81aec3f254f60c043857d920711e7c87a94793a14608b35160a08008b6747ff91734273c878c479781e450eac0790636ca29d814f405190517014547fce0f1a43c931d950b680b87030491e210b420b5b02d111f911af48d7b435f235f90cb40cb7065d032fc1a0e06b90677833ec1a1c0d67032e019d811dc844017d601031096422eb021c8139509b485f242e2030bc6274100116ce8c5b43192323c185e47a8432d0341c0d720c4e42e202e3809b48438021c8225c089247c74673a19d1196e0cba036101970192e840c45ef8211dae5411c50c5c88ee424311ef1196e0cef03610245d192e88bf64570400465b010318bb0a0ce4423811881974067a48858351c197e0596436201578192e8bdf1ade010550ab2d7120800865903370339819dc1948447722f7c08802fac1e69a1031087204a223c7831390d748d76465b832e80d0845d8426d319ac179c2fde16ce85c4026d21a11196e066a2337089b85b3b1db48ede8c2f05a7816c51a9c8d4f435421968196e0cba06bd033680d080d3f0360035d882500c4e42c521710171c04da421c8458862db1c9831942f3c0c828d7f436021968196e0ce606a799d385b3b1c748eba8626030c8febd0b7c954c7fc50b676390231ec181e474702d8a35390d50865a065d019b80d0c06a206bb04ad1189c85d205d3017400b2c84e5443f124f85a7016a08c9c0c4e635ba100116ce8ba602e8023b932d40ce64673a1968196e2123468702f3809ca887b043f01031082c361a436301c080e0c0710038f02fdd2d5485580ca9056686bd235f90cb40cbf06a7019d8ce9c84b816cea14618b70b67462da2d6c0b443faf237511c4d0b080c4e50a206b9820022d9d18b6c6fa031931c040b7c8d57435623569196e0cba065f834dc1a8c0cbe05932b4022ec42d9d0be00c9746c331b8119740baf81c70b6746bda1af91afc8cb7065d032fc1a1c0d460356019d8164c85be447721750175eb8c216ce8c5b635ba2e980ba046e0064b818c9255c943b1af706c246c3a32dc0cbc0ce703440b8c047751acd0cb28cb6432e232f90cb40cb7065d032fc1a7c0d4e035701ae41a8c0674035f035688d8c3fe70f250b67462db022d8d7805b1630102d3c0b7c8632430cc06e85ad816888bbe88ee4220468c85b3a3ffc0b7c94ff177f04681ff391ab83c9518750895193216ce8c5b630ea225c0894464c6332a2d6c0b44467b23460febc8d240632429911a690d5c865a06ab0ff1cca542d9d1ffe0bbf62efa17401a8e8c97465d0d8686bd235ed0cb40cb703570351a2efc2d9d18b685b42007a30d8185e06324957235ed0a620cb70677833ec1a1c0d6717d60e77932c41ae545bc865a0617814c80cdc0ce60677035e83294bb5b1096a2f7c8cd60bf742f63c14838f238fd0d8c06c9036e01b6a18142d9d8010465442e202e388c9c0c5b6007b1809185e0d3e43502196819740d7a03428832831942d9d0b7c861902e9017408c1486b957fb8d76a312018a50d7286ba46bb21968196e0cba0673033b819f4068606ab035e81ab606a8231c816c50b508b1a08008b6745ad81688405c88ee516f28b15329484240298823180be0040c4259013890b7c8418020c813500c12172a185e0619230f2168845bc3ff67f5f22de353745d8465d01a801a8e0d5f06bb118480c54862943048303dfd7c2d9d1ffe45f0230102efd0c3205d202e8018a1181e212e02d8a35390cb422f24299194885b3a316d801e860902e301710185e0b0e42c8816c51a9c8d4f432d032dc1af406c00319214a0320c100118b68b5b02d11177d801e8c2f031924ab91af48d7b4298811000cb40cb70334833bdcedc2d9d1ffe0bbf5fd7817480c508584164d0400466b019d00cf006a8035f0674d16b608ee505281101cedc14608b34146722cf317190f44c5820f590c5b62d111671806e273d561ca35591aae86ac42ef01968196e0cba068f835380d720cef06b381b080d7c45a862c10f90080088b5b02d1023b97f5e063250528c978a43300110b44206f5fd789dc8294d16801d5cff9e8b040eaf4dd10f3a62c10f4e83cf316083d4419650cb88cbe432d032e8197e06b9035f035683d83004616ce878e479b21e910a304582432ca32f90cb40cbf035c835683d8223d047af1467164c28bf846cc9ec145dd8668419740cce066b019d01a1eb2b28ae445706057315303c7501718a983c9e8ad43e67202da3d197c50c0b528cf062422a603cbc8a5e1e468ab48e9722b12279a2add156d14764493428a839d9881242527461454c0e6d062e6297a2f1c0bc805e503b4818d08aa2454b8a9b09e622a221e550a310f562e3e3eee0a310a2e160c269822a20fe9c0f2a8a3b22a18fbb84f345308aa021c791c7c8e3f43630363c0d923fa7036281c281c1c0711037501e55328891c542ac8105510ae88427f4e1e5608e2c4964513829f814ec0a7a028c81460145c0515228d2229c08a8075643ac22798810208da42a70f55088124fd28a068a9a04f30277c273c878c628801e4908bc16af0f2127051cf4a9a951a9c865a0673033b888ee84390224051f911dc85a85f5941e0078d21e4169463c6b5325032e80cb80cdb067f81a800d580d76216c81e494d4a8d4e46a7a1968196e0ce60340835e80d820684035881b0052dec4090a5090380488444bb6269878a10e3c8e3e471fa1b181b1e06c903760366c0db43f3b04cf03c5d694f12f60a94100c4394a395d0d8c0d9606cd037780e3c06ee226191318594c3c5e698604d9623b84ce85b3a3ffc179c05c40a6b017a50f18b4c388ef040045b3a316d893c8656080621ca50d8c071e225483139185e06190319216f90b4441281d58058a85b3a316d0c4c06090607816f90c648b9f05a7882788104325e18b69e28438f21b180e520e5e217890bd0627512498516075644f3445aa22d22758152c09e604ef811a08516139e43c621e410800bfe703c929c1473d2a6a546a72196819cc0cee223ba10e40890147e4477210900b504e6a2498113a78d6a6a5465d035391aec065a06bd408ba13691169092c049a049b024dc09380734075301d500ef0077a03c001e0416fc0b7f077d3117115fd116e7f861dc284a4265a889e8aa6055381ee41f3e0f97457f01f290acc870261270e078238b1061086a04360437811f811fc07310733839fc1d1e0478047b83a1d85160736457f052840e848a37220ca2c1884a444091686a1331885486560657840310e52872a43630363c0e0c0710070b2947831722d6823b69e284363038f90e140e2603948363c1c1c07110956adfad0b588c9f02b20af6a16c87458238b0f8d08a008a7022a023e811f60ea7075d81d9485160756475fa1d850b01100a0e2a8e2e436301b240e3c0e5608061e28851d90b641d8cc3fc07573018dda4d019c84a422d804cd2133111b4893a04ad015383c50a6a55e35a1c791a9c8cba0363019680d140d1e206501c541af404f41d18102403ac50f710eb40eee03dc03df8851642470f1d43cc42ce01d901dfe07ce20f010a2c793c19650cb88cbe432d032e8197e0d4e035cc28183541fe7a16510f1c1f6e07c9206fc2b9a06f90b5c87708efe079327f251a9cbf9e432d035583d8206190cbba65fd85b21f8a08008c5b61cca205808a204520403010180eaa8760616c81d897f2e43a9614e8d76a045a7b050bbc0bbb06ab2355d4d3c065a065b81a601a7c0d3706a302ab8157e4307861742dc023410b6d0b0040e00a508d28c86a60edf03c9214704d303c6b5352a32e81a9c8cdb066f833fc0d140d1e03500351c0d580d5f06bb0196809e80d7a2045a910886e61e28471fa1b240db443631f9dbc6a82a5040310e528e56472ba1b180d920d96036c037780e3c0e2e037710d8c530caca62897040045b3b0d6c0c50861902df2171875610c2e16ce8fff030482efd0ba40ba62183b02421814100108e28b67462db0a2d125c092f024c8201c101c0b6e02dd03bed29b6051c1e35a9a9519740d4e466d8337c19fe0d1e034d01a700d400d4706bb0196829b484c54557035e881200774617ea40310e52872a472b21cb10d8c0d8f036481b300db006d00717036f8860404582185a303c860e863242af02afd169e056642ac01564170c841544bb02338085ca03b443d822dc259a048044438ee6862da18a10b148c2f20950c5b4607818940c648b4f0b2d0471445f9027540768486204f0c5b4d14078a10e3c86c603948397885e2062843030303c43fd0b9e18b6862e430b030bc0c648c7b063d214d80bec20f333f1062e438f238f90d8c0d8f03948396c18f485ec052b88b8cd10d0b640ef8428b0f2305800a50a940820022d9d0aa0055203ae03e6c0a382a4a42cd048e9151c054a02a74089820022d9d81be427a215da15400aa2055203ae01f251f2c85800a508a50081dc1f3284fcc2b6075f03bd885161e420b0014a1020022d9d528042a44497012640ea40efb5e35a9a9519740d4e4346035d80cb40d7a812b0c5b614da1d550ec4bf97060b09111197406a82b13428b05b3a1e49182c3c6b605e29a9519740d4e434501a300d580d76032d018a11af5035e09dc40b71fd3a19650cb88cbe432d032e8197e0d4e035f035683d8302f60ef8076003c8b02d5fd3c2d9d1dfc0f9b079327f257f3c8d4e43542196819740d56122221828e7e410010812040a02190219810ce04750398039980e780e7e074703a197dac40c40e6b051507ada2bf884a500821ffe045003ad01d901d9e076a43b640c4a021aa1383742516d446c1ba10dd486c6036481ca41c7e100c057f22e487ff87e58238a18b983c088ff05230291c0a480eee03dc01f040f8c047c0637902b90ca807bc42cc0189015fc42164362a36391b2e86c606c781b300dd00702038f038581c4e071807bb3086d0ab00b8645ad028dc099885dc02ed02fe915ac05ac0af30566451d82669099885dc23890f76451b811a00800c04a14a003ded4d30270520ff074e51334baa1201501290129c07a4479b21055496a88471352a51f9105d00520dd086e943630363c0df407150723837b88156041560f1015840acc862202ac02e190be9013a0a2a07ae4aa2074e50dd086e943630363c0df40dee2056212d8119c287a08e2862e606fa1678167c0b3f02d003bfc0f9c0fdf03fa018d480b88624032a0166008d1071e0e0c8e0e43630363c0e140715037483818940c28ec83761f7217ac05ce15b705f40af31d3944a7076f00e2c841546c78215dcf142d9d1f8c8580207301fa54e0a3c6b5352a32e81a9c8d4f466d81a280d180d1e034d01a700d400d470356035d80cb40cb70673035e80d8206c0208fb05300b7c8b870304906250abc059002c91003d189c8a76053d014540b8807b250e210081329086e845ef81b180e1415e618b6c13920afa29d814f4051520a121ec912dc4020437421ba50dd486c606c781b240e140dee0391038fc0c2a41680319230bc169e0596464ba22fc17be05fe4547055a5176c15e60b44058a4320a22b8179c0bcf05ff23cf90a9460d608008b67462db022d0c5085c405c701644186c0c2f027a818c9812a05a210e22162914f63ff91226845885b3a2e7c0c3241422045a18a1174c0c16027a102420a0c14540f64c0204aa201ba5170c8d8f05eb0156117a42d9d0aaa05860583904a00b7c8aae430c810580c50851503d93012880408566437421584a46c2d9d18b685b402e302e3c35368c4e453d030bca97c100116cec10e42aa9044081d28c0f02d10162108380aae42da01718171e24873537055e2025056685b3b03b9820405be430c817480ba806294627229d8181e193632910b67462da16d00c1240f102c4a18c9206c0c2f04773003d0b288a7e0517011887ff23e68157f05a205b324445017c9a951a9c865a06bd0a91418b68632461790c082cd04c05155ea74a1a8e2c9a1477031a146f031a2a20cb5e147640c403ed3036880441f86160c0aff121cc0d2861b0186409ea05be45c74095a02cab3d03c9c1dbc53341ea3828a81ec559e8e79e182c0a4e0314230d9230490e459e89b0a147626c14d870c5b47ff81361135c8c7f0bd13ec70c5526a2465d035d80c52bfb10c5506b94a35a7f9832ca19710cb40cba06a7019d0ad0cb3e523dcf99c3e44f99c3b741055129c76fa1ffe0ffa076b01e181f0e07d403f901fe01ff687de5cc3be6e87ffc06d84f340218200210902324f99c3ec43ffc092c07855f33878a84bd1895862da30580c5084f84617bfe6862da30d80c508a0e4607bc6d8e570c5b846308eea015a1b610db486c6036481ca40dfc554a17be2fea0db08db64363036580e2a0dd627e9059a056721c090e0886c606cb01b701b6c10ec80570a3b8045059a057f81470a44c303c31443bbc1f0cbe671f1f0fff02090ffa074d41ae52b4a35da486c3e7143742516dd5b42cd9ffacf99c3fb4f99c3ff4f99c7fb4f9d47f74f99c7f74f99c13cc1e6280942cf40f27015993d468bfe438aa2e5c0d8c40424374121c836281c70082a896f177507024382a1b180d9806c5038a8375ce9cc552c62dd00e50d8c07150394840302a8a9296071f2912c2b3437fc0e04f33618b68674433b232e8197e3fb952222fc951afc5526133484cc44a79494828e120a838aa1c610d8c06cc03740365c0998ba501335059a2915059a749704cc44cd2e8c1096c094e200519d440770fff07eba166808bc123915993a3086a7211390cb492820c52acff0c552d0316cf1036164d059a09cb048e42534aa0c3ab906ac4806c004a00087b051aac865a06a719d3833a219d919740cbf0356091117f728d7e59ff3ab0080104b6085d083e095906090c550fff1f3a0ffb9f338ff783172193133a41b610db486c6036481c540e520e3f080610199f33875182cd1489852786328a33a8c382d13fe29f338ffe820022d9d0d300d3e06a7035fc0b62864142c882c390b10841c05c78aae87ff81268126e049c039a01d500f08078643c482df816fe3fc3459701661fe3417c02df43c59691c0a3a7d8d3fc01fde22bfc77bc19480ca80f165fd98ef79fdc2d2390cb0fed60d58fe661deebfb443120146121443c5914740b377d8d060a030402d9d18b6861938fb05a233a70fff1fd287de87ff8fb603a6413b828cea79e7cce1f8218b6bf970319230bc169e05b146a721aa10cb40cba06ab035d83d8218a61af486be432d032e80d7206ac1f92a7b0515a410010810040902050219810ce043402010101411cc3ed75f6c218900ca83edc5f6d01cd50a300741462da3a193e2e1f2d057d813b808d036d102cd01d113c50871e471f238fd0d8c0d8f036481c540e380e470394838380db43edf5f9c8fcf17ebe8c5e05a7bf17862dafd1c7eaa063246bd21af90cb40cba1f7321865f92c303c0a502444465d01a14135c8986049d818a90d748cb7066d01a641a7e64ca16ce8c5b42da024f87e4a8cba034281af809b089ae463f8632873722f6c0a545c2a18b6862e42d082d6c0b443f22073722f6c7ab8056642ac02e19173e3f25465d01af80c648c8f063d22968b8542d9d0d582a1348890b67462dafc5c0c648d7a435f2196819743ee6435608bcd22242d9d1ffe0c8f06178fb990cb4066e034301a240d1a0d360351035583d820629435d235dd196e065e034201ac40d003ef242f4216d0170e093e055f82e19098a859642fa0158012b4046445dd2281c3114407409b284d8427a014980a74097b0507067e109c4073a429a073887ff8341c0d6006b90314a1778130ceaba1136a73d4aa606699f6c81cd53c7a3a1a0a30fb5a7cce1d427daa1d0609dcfb5253423a1a089c8669466b2335d0cb40cba032f035581af40d76122221aa43d822cf70c5306241f3d8fa047cf4be75424b01268126c0937073301cd01d4c0754077781de80f000f0703c40f8ec124e0efa5f45813280ee084ee1f55aa20c980c1df97cee07725eac299bc51061467462d218b10ad08659465b2197174d686061f43215540cb40cb7065d011280d920d3e0677819d00d7c06da046fa11c1117e08ae1017058a8375237590d920d961687a18b91c7e0e5602ff278185ff4249c7cce849a024e02cbc732c1dfa15fe0ef77ceb0afb1d363e68829502f6d6874249df33c3ffc7cce07d47cdf04f0095204cc851f13c9851f03ffc0fbc8fff03f2a15f8ec84f8f5eabc19607c108a9f055302a9c0aa80e7e03a003ae80ef20f6f03dc83e781f3e07d207d303eb81f5e040e1f138f90913ac04f104f301e711e3ebd584a33adf680f948ace4382236581c9e2d0507cd22cbdd35cf8b115fe1f2a16ce8fff02e80be682a001505e39c18b90a8c05490876292980db88dbe4316231690d8c06cc038f01cb017fc9dab0bfd0a3a03e522cddd1642e9c2f942769eac42be87c481f2a510690b608e2862e45ad028f8166e05655d16238190e088a9a02788279c1b1e0d9606d3838380e220db60727854551f2e84705159858090adc8c860483016302d3418b97c008c76063b83a5c7c028b371f772d6c1f77047143172f1b97b62859c02cf02cfc0b400e8e03a401d900ecc0eff03df01f381fbe07f403fa811e8147c0b371ee00f7901f8c85800f130c6913be8defa13ac0a9a02788279813ce0f3e4793ae78d28ce8659465b219710cb40cb7065d03f190d280d4e0677819d00d7c0580093704cd00fd2ba6b42250f7087a0408df445f880b80b62a0de11dd05141bda07b29edaa2a680a9004f104f384cfd0e2a86c6038103f1926024cd67b668b06266b0aff4e2912a60dd1062e5ed2a30180c740e9f076d82bfded4410c1eac42799d04428f8166e3a1d2a2b3d9b422801cc40eb4f61a0b108b0f460b8aae85b3a1651488a2c9e7b2a8432039801cf0147c3d851d0d3d8f474781d941efc0a3e1ec287e29ec5a28fc1cf40eb679b33d84473383a9c1ddcf61a08cc442e147cb57a0b00f5c67aac3d7c474b01da00f820a3e057f8f5c47e3cf5c0147c3c901ebb21e3913ccf23a78de3d72059b8f3503c8c1601d0ccdb45e68c25e809dc3d64473d83adc0f7007c61e3622cdc09e207bc42c03c8296afa2a5809e23c7f057f8a6443b208ebb78f1056102b20105510ee15c209a0e78e4e4473ee79c88afa7aa506e84a2e26739ea322cb87a903d06051f050ac3b709355054d01521e4b43adc165ef41e08e2862e5e85a291c0a480e7b075b81ee00f8207c6051f02cdc1134044a03de2f29d7a0eb1370f130519d0f488659465b219710cb40cb7065d0353819de0d0e0361019d00d7c126e0ce9a316d3f96202e42d1022fc0c6488ee4533023180f5cbd0c18d222ff917be05f405eb01395192e8b8644ad018580e2c9487144d0a9a6f69044a1e830f41d7a00f3a2166ef27a0ec28a3e059b84d850db0b7ef1b6d0e7f074b03a78147c0b371d02276e128ce8a9a032ca32d90cb8865a065b832e81a9c0cef033a01af824dc19d35017222fc5ae6237e5a448a9a054b02cdd4a44f3751cfe0ebb03dc028f8166e142b23873ccc474f03b680f8c0a3e059b82bfc3b368a9a529109e6751b08ee4298a12d859b8760c3c4c16c1795d0abb0acd3ca0458302cdc79729467451f0f30d0f82132574d73cbe49aa24d54535c05803d933a6b474b01da01f8e85803b213ca7051f0f24079560791439b016003c4c36d10b608760c3b18151408748bf784f30ea353b7085801d0f0eb703c72147813cc0e7b03de21601e4442cdc29700aff051f0f25115343c9852410f7b94a4250883a2c4ca515fe763215fe1df40edc239edcf241d5913ccf22e1cf6078e459bbc8983ab22cddd4a42bfc753a1df41e40a393d1b2c070474111e262b5d3a3a4a2e1dde8733839fc1d1e0e96074f0e764737c24ec4d74e78c75741b181b1e071e03951545829e014f824dca49f74a70aff74093c5d78c705300c6539e31e6d06be755f0f1743c8a276c78caa6544d7309db132a2b1d83ee03dd81d7e0fb6451f02cd8a15c2c181f7e0c5b5df4a27581534054502a402a5809e209e604ef81f241eec0ebf03a101f701dec0fba03dd03edc0e820ebe07df01e411e748f4e5cf1a519d0cb28cb6432e232f90cb40cb7065d032fc1a9c0cef0361019d00d7c0d5a093702cbc4d448afa022501f6978308c7b02f6018c9169e053202d8a1684405cbb5b045f8bd81183e07b045ef8323932d48c97472d225698fbcf058206ceff217ec19d34238a316d0c5c85a102d1023b90c6484860647831e96b780729439521cb10d8c0d8f036601b601b7e0e160713836f840f612020a2c82fa16ce8c5b4317216c50b4408ee431928294191e0c7a4394a1b180e3c0bf745ef85aa9192e8b87061b85be9d56a2cb80fb807c907bb03afc0e840ef607dd01ee81f6e0741075f03ef875c88a3e0238aed601e7489db1dd181e4128ce8659432e2e9ad0cb40cba057d09108497287da46a7019d00d7c10ec038f238f924dc203403630363c0dd80729072d826787752852605438eed869483d3a18b6862e452b831e9191e063242d1016c5169c217703d8229780a2850de153ca4c80297050dd0a282bf10f61062e5d24892e03ab83b851dc52ee2d0e2a871643630363c0dd0071e039281c90238a85fe45ff217680ca00c7a464307fcd0a1a311e4c9c74e62a4811db436301b7021d8ed7a0c5cbb78438aa1b180dd0071e0392826690bfc8bfe4323031e919368b960c5c91db43630391c76d40c7a4e9ca1ba91bac86c906cb038fc1c9e26830bfd062e4633019100c8c0bfe471fa1b240dd40e4e08e2a2669275299d6153c86fe4364bab19097023b908804d7a09a03afd07a7213b0763a07905d92043b0769a87295d910e5682950ed290d8ced220dd004a413350471436281bb01bce06fc038a8267c254a86e943752363c0d920ddf06f701bf81c7e0a9e5d95223bc76628536027b022dd34b418b918f4853945ed0995d0bf884a6207704714317212010a700c7a45ed2671836e236ed0d8c06c9037401b201c5c4a9628ce8cb6432e2e9ad196e0cba057d091084972844a03ed234380d0410ec038f238f940680bdb10708266c56e206c606c7840480dc00700070701ec156960471454f29250b134eb8c0f2094675d35a2be8488424b943ed243b00e3c8e3e501a02f6c41c22b7105f781b181b1e0dce0379039780dc0070007070396dd2ac92e1d65c40250dd086ea436301b240db806f2038a81ca40dfc0e3f1d6b043b1d66c11c50c5c8a8702960296809008c7a45f701119322418b94c822a7a757007904277028f8488424b9567721f6921d8071e471f214500d8c0d8f03d821ca41cb639e115f8b767828f09b0c3ed41ba10dd486c6036481c5495bc1ba8e9cc20bc22c449b9351417a026c43edc754a8afa07bb01f70147c1e050fb508570af50fbe075f028f87522e9d213b604ec079b240243d241ba10dd48dd6436301b241b2c0715071f8393cff7411c511f408fb751507dc07bb0ea280e842b2908e2aea004cd44d85565206d846dba4715133486c6036601c540e50923a5656248e4392a1ca10d8c06cc036281b701b6e10ec02382e8ec46fce9a5165e074103e481ee80f208ef607dd0519d0cb89fcc4d313a6547bb03afc0fb898fa0f920fba07bb01d0459e6079043a103bd809dc3a5a42a02cee934c09aa44d7227f9145d07da95a422a1d636c35f9197e06763f9b094e025a041587ff8279c09e41e5a2472acee0a80c7ae0e528e56436301b240dd006c807171d3993262259c0a6805f90aaaa2e190af042a6085847420dd007020ebda2669099885684567a1c610844085b24a1099a49f904cc85ad016b0995418b90aca87024703a1c110d8c06c906cb01ca41c7e0e4f3b5f056402ac8105510ae2bda0e4a86c6036e043b1693ce810740e8eb703c722cdc13cc31a44efa0789817fc8bd602fa02e190e2a86c6037401c083b782b3e3e6689e603ab1d908238a11f80e6c8b3704f31db88a41851184ab82e791c6c8e374364836581c1e06f8056f2107850341c791c7c8e3f43630363c0d9206c5038d0381c082a990b173d1fd61382a4b58eae079382a887a8e48f23dee12f4e7661c2c15ea0a9005490543b76785b3a3ffc0ba017ca5f58be66118c283e1ffe046804f701470732a849a049b012700e68075403bc01e040f08078643c4810401e2cb48e077ba2cdc690a851403baae6fc15fe39b31df5062e42a301524153410ec5cd50d0481b7c8a1f4366030f80e5831ea0c5cb9a242a28152073543455050fad181187c881e0c5c86fa46fb21b181b1e06f6039281ca9a18418b94cde151543162307c187c0c7a439621b301b7c3460429ab45d822f2449831723ffc6d96b98842e0818e40c740e9f076d83fe90cb00fbf459bad6b9cc2ad5d859bad4c87ff87de832c0e13d0870387203e50223c087207dc1c4122cb8166c37e01a42a3dd80e840fbb03ed23ed90a800a76053d014500f608afe1b688e215089239621018880d06ecea11542fa030fc4d2a840208e2854502a40277c1e9cb92b436c21b650db486c606c781b240d8a06dc039481b801cb60e3f1c9e0105511743946445f811980900a05c10e122d390bbc18b943b80c7a50f9a86a942ee9955430302d38179c87f608008471442381034119c040c432ca19710cb40cba06a7019d033a688ee42d081218723449360800b911442381034119c040c432ca19710cb40cba06a7019d033a688ee42d08121811b48471445b886cd090085ec060f832390db886c61cb50471462da18b971e08659465b219710cb40cb7065d0353819de0674035f0674d11dc85a102d1080b9090c0632445f8442c191e217250ee031e90e52872c436301b301b7e0dbe249b04004206212b871b08c3e061f8827871c28bdf0272a3439714e8cb702310339c4774d7016b780bf7420aa1c7911740957036301c55340ce271117e08d61c538139509c48bdf026a813487196865a0673040d9096c2d9d0c5c867e02632174032dc8b8702e28848d0b420b5b02d10e2d4255c8c8f1ae02823817ee85ec063d21ca5414ec7ca18b6862e57d6233bd196e0d7b03192323c6b80a08e05fba17b018f4aa2e71290686468721a210cb40cb7032f0353819ce0d7b033c880b8ce9c2369116e08ba020aa36396e928d8f02fa15518238a316d16b4048617d62120119de8dba50e6232dc1b1e0d7b0713818c9191e16b25c16152b17ed286e925c03eec1eec0ebf1a42a1d080fb4851416b98db440f60b71a4392a1b180d8a06dc5a230471431722cdc690a85141c288e1790b3c05a003a401d980fe007b2457f83f196f688a9a0efa0c691700e9c5a15fe3859473d83adc0f84e03e704e38561bfa1d9083ac2d22d0ec28a9a1337b71a87cba1601c0dcacf0702c383803e501f701f760f761c1e2df80690a8f4e43a10145013be07b0429a0910821d837670fb50f4e44ef8780d21d0917a166e3485428a0e06c705a3828473d83adc0f8407a4589b87bc83a401d980fe007a9589b8fc69c1323a5d690c11c5703a1d90421b021b80e728e7644ef814d138443abd13bec44a154c0aa703dc83e7c1f4cdf6613763806473d83adc0f7207c207bb22cdc690a851403d72ded115341df41be007bc82fa37bc83172e0010b800c76074b8b4a07ddc11c5111e37cb1bf30df7d104c08fe1bfba2cdc3a141d09690a8514073b23a1d6e3487254727a1b181b2c071503822d0d831722d680adc8ade432285a68238a105011f637e01a45a2a696bb42cdc75fcdf29154c0aa707cf8df65166e1f2a0c5cb48543e5214500aca8f5f438121c110d8c0d9603948393c0c58b42e18b5054064a1379f5a42a1f710a280b3703d92ded115341df407e32c6913c4c05f405ff22f58170c8715436301c08159e856842b092a2859b8de910d8c06d80392818b118b48c3f030882e190e3086cc06cb8237d08e088ce33a907151693818b118b48c3f497504715b868226d0cd2866a466ba1968196e065e032c833980d0c0d5606bd01a100d521d901b878d2150fb48a76053d01450496e36d103d823ed96e40b7784543815140a6a05361221078a1406821154240222dd0474316d0c5cb76742a40dd850db086d943630363c0e520e5b1b89a817011dc8c7a42d40323c8494910840682115454f217d014ae84020a90375e445bb61382002dd01081a04160206212b809ca8bdf1ba9a1b180db8d2be16ce871e039282fdd179c218a45eb0136918ac213343ff047146c721b216b788d8f0364830f81cbe0dbb41e104715b89a1b181b4c06f606ff81c180e200725072d0dca86e6286c84364836ecd14c1055119c21bd090eab8d50b500c7b429f08d61a57a36ed0d9206c8020aa86cd0bd80c1f126819d396b98dc690e4a86c60238222ddb89c18b118b48c3e061f8307c0c2216aa6b810471436e01201090c4876165c24824c7f0440043f0dc243b20dc2214f4d21608008b6747ff8db34690a87da525b829d80a280fb643d8248750cb40d0703580db4411dc86745a80232e80984065c0356026b909b4840c427001710082c05be42f422e7c0ba20c7b1095a2d386da086c6036c01c783c50b6ae42a2815201cac86c9036401055119c21b311b50471436e01b8809008535441d0a9a694506dc10bba151508b42cb8165eb71e1ffe07d907f701d441ff687c807fb83b781ffc348543f02150014ec0a7a028a01ed9111e355a454d02a6c0a9009df07ad23f3d0b0036b00feb29c8857d8d7c1b50c2d9d0c5c8fff06732d4010cb404c2068381ac009b48bce02e206555050c10011ffe2911537402cbc6c863674044da19a50cd48cd7432d032dc0cbc0659067301a180d0806b103548d9d90d8c06d8038f0d2bd1b7686c90364038b86cf8040c424f0674d09b485a205e70d7c42f44211c095c04154272a22e817bed9c208e286dc3453087b0220021f86ccc23ba0dec071e039082fdd179c151d412106c606d301c180e2085ea08008b6747ff833990ce8b500432d032e809840d070358019700d5809ae426d2103109c00bce02e2010580b7c85e842e8831ec42568b4e1b0d21b181b4c0706038801c7842f48bf742ac16aa820022d9d0c5c8fff045b8d84d10f60440043f023b919cc86745a8021968197404c2068381ac00cb806ac04d721369081884e005e701710082c05be42f42174418f6212b45a70d8690d8c06d8038f0236932aa08ce087c8c7a831721b140e140729020aa31e90ac2836608008fff044da19a50cd48cd7432d032dc0cbc06590673033b80d0806b10354823b90b50091742d8abeb0117e05a2020622369093c06d8436d213690d8c06c905e7017a10e2a0e3f05c3a9c1820022d9d1ffe0438021c811246b568ce64673a19d16a00865a065b832e812fe066c069f034381ace065c035609ba009ca8458020623f6d17be05d0042382cbc0b7c85f245c3817140b8c0c8f02c5216846b780415445d015646b8085601adaa1599090a936a1c0d0b86504f01c5522922fde0c5c86c5436421b180d92071e072b2aaa8317222e80ab231f202b3231e91c0c85ec06c7838382b8411c518b6862e4477212186afa0480436e236ed1b7c86c6036481b301b3406d8038101c780d900e2e03960a4455a1ab4c3459701965196c865c42d401968196e0cba06a7033bc0d7c19d3448ba1688117e0632446d2323c22168c7a42b0817b05384159a116e356802002103152228b2f02d401188427a85a10242a36fd0dc086e143630363c0d9206c5038a838180d9cd30e0cb28cb6432e21968196e0cba06a7033bc0d7c291145978674d0b423523405d04715a50a2be81f9eb4a31a4c22cb80b340fdb5a8622a380a94100c4394a1ca91cac8e57522105284487206c606c781b241b2c0d9a036c01bd80e3c072106f3038b80ddc099e19b003d696a44843802248d30d0cb28cb6432e21968196e0cba06a7033bc0ce806be04772674d090c05a1101721201117ec88a0800b50d4673219d16a00865a065d013080cd20d07032e0226d09b4887e05e7010312bce041605c3210550ab040fa6a14d42e3450d3aa0cd2d4260cb4d2be2498226e08e28438047721218090088b7052b0a8c4242c100119cc8ce7433a21968196e0cba0334819f81a0e0d0e032e0d3c01136843910b2840c8200221f80818849e0f55a26f8263410013e5a32d70f1421c791c7c8e3f43630363c0d920d9f037601c541b3606e0036d02678694e0f5a5a58219680cd20d4e1a5d219d11974065c1a618226d10f6087e020621058082a88ce02b0810b90acc897620b10400421c010e408188847020aa22e80ab2190b108d047149260226d33a6843802d0823b9090c0480445b9fef8673011c5345288b70477280ed088005a8045fa12d8238a14d03440abb24e11054e0d1410ec9a4e02bfc693aa44221d934981f9f0b2e02cd054ac4f5e3f6e5a2616c1169b07898942c35390d52865a032f0196419ae9ad61ffe0786432c0f168238a209c082808a7022a0b5cc237418b95abab3fb424d024d8126e049c039a01d500ef0078103c201e2408200f16477ba14700cb00b371a21a15180a920a9a08762929868240dba46df218b11b1e06cc06f301cb018f49ce3061f0d0143bac11c509008a5668a904661a2aa1be90d8c06d806fd01c94681611ba08cc287a08e2862e4240222dc13fe86f646f721b181b1e0dae039481b640e4c046e431623169685c233e08e2862e59ff8d0246848854804ef83b9d64a0342d02402d00d0db88dbe436301b300dec07250396014010c588c1f2809048619fe81dd514bc095b0477233990cb4067e5d8d047143172d03d0d8c06dc039481201090c33fd03baad04818f4ad0a064783b9d26323250052f3020852b8307c494c54560db00dfa0392811c1153c84fe18b5220d03baad00d14dc0ee759282ec28238a12010db894121b7508b7052b242a82330524446fccf75154c0aa702aa01ee41f3e0fa607d781f650f948a3e032c02cdc0c5c8f9742c0015950e0487044363036580e1407290727818b118b48c1f063d21938193615e608e2b1e707f701d440f900ff7076f03ff80fc0851c19aca1948151c054a054d81538201887294395239591cae872c43630363c0d920d96036601b601b7e06f6038101c780e420de60364038b80ddc0dbe04cf0ce050cd2866a466b2335d0cb40cb7065d019780cb20ce6067701a041aac0d7a0342033fc39e28d2e03548ce54150c852804772c9d8090c0f5a4240222dc08e0859a159e0cd807e7c100116ce853a15a0016f9173e146145c3224e8093c040c44238105533ba88ba030a011c11fb68b2e1054270587e7a160052802d1347eda2cb866c00f5a59ba214c80a623109495730128238ac08163388528032ca1971425c065a065d035380ce805b1447721684090c044002402226d116e0438090b0bef0a6b250b42a3a04154ceea51a4c85cca1865b4330707e7a1600345010ec19a7a995116bec7ae661eb32d0238a23b9090c0480445b878a11c7e86c902d401b6811b488bf199d83d690880319c448ba50e065b429bc0a68144e45f781c791c7e86c60364836b80e140e26036d023692092233e08008b6746732339d0ce88675432d032dc1974065e033f0341c0d1c065c0345073c51a0c319c027a013381eb4853403db27af432dc893e02e20131109b0895f4d5d04714cfc2149814ac0a86424021a51090c487a18b68669524fa19680a4c05280673035e80c6488ee46478121865f00aff0d108fcf8238a18b90a8c0aff167c891084872048047e7a22dc3c50a68b1686a1c791c7c8e3f43630363c0d9207290370038380db40c7a446d217b045701961420aa1590848c14b80a74053c65ad05803e2f040045b3aca401eb4b2bd4334a19a919ac865a065b832e80cb20cc6067301a041aac0684067f873c5568004ce02df27aac174c05d2622104004238a2d9d1f9e85800d1407c5c34428a5602402121865288438021c823b919cc8674433aa19681974065e033f0341c0cb806ac0e78a34180818ab400423816f93276841545cf824e8117405590e9502119540a94521b37089b443d8513917de7cf20a620532180583f3d0b0014a114a003f6d255c0b2f63e70a9a02a28152013be0f5a59280c9f10a62300b0807b1099810214a064ec319c592b22be8feb4100116ce86694335233590cb40cb7065d019640d0c06890346835582a680660066d033fc39e2aef84e9902578095c04be03db265b9081885c6021c820ed08b4ae090597b22098ce23f3d3fac8afb1488a2cbd927414f00a7cc0ae08e28c5b43172bb080f6cb1f61810214a0425c322018ce21965196c865c432d032dc19740d4e0677834380ce806be02d8a23b90c6485a1024301100191e0917444da22fc087009a7027222f7c64440480436e236f90d8c06cc038f01cb1555422dc26d8236a08008b674334a19a919ac8cd7432d032dc1974065e032c8339819dc0686069b01a880cc00cff0e78a1aa411dcaef842d8a110012b4095e0257012f8122e996e455f81031117e05c6021c820ed115c0585046d22c990db086163fbd0531029904ab980acc049884c11c50e52872c436301b300db00dbe20650ca60653814f00a7ca632147c0658189b21d200ecc07f003fa81f71166e314b03f4ac7690a78c52618b6b1a2432ca32d90cb88cbb465f21968196e0cba032f032fc0cd2067e0677834380d1c0674035f034581ab40fc642c00c68c286e85280477218c916ac313703d4a73e95d8c84400e990256811368917551e21ec9134e08bf05c38139117be31a4454d015143fc88c3f05c321c550d8c06d811bf1e260bfd10f16271319b18ce81ea563388531621309df62953104604106694335233590cb40cb7065d0331819cc06810343035581af406840360033fc39e2b17d454d0277c0f5290f11883a1b611b6c86c606cb03f190e2a070402c02d0d820022d9d62b4853a15a0016f928c28ba602e8817400ba41af1024f01031108e0aff0efa010551174316703d4ac26c7e34316d0a64087e03192271d085489a6045f8190511bc860606dbab3c0a8ac927d0a50153407e3216003c4c05fe45ff22f7c0be80bd60ca422e190c2c12350e2b045e48a5309c1f8d053e093729951286e13e006bd235ed0d7c8afa032d032dc19740fc646838343839e2afd903d4a277d84dc11c5615884360437011f81d2e0e9f03a122cdc5ae630e2188aa3298194e053c029f049b94ca88b5f09f0035e91af686be457d01968196e0cba14c62341c1a1c1cf144ef8bf6439ccc43c1d0e85803c0b1e034874144e9015040c854d0277c0e72b10742988c02c28dc300a39f5302042940c3f46200865a033f0c0e4e7d4100119cc06866117040045b3a19a50cd48cd6432d032dc19740ce60343054d00cc00cff0e78a23b95df0844004af012b8097c212d4cb721031117e05c6021c8b44841dc316d0cb28cb6432e232ed197c865a065b832e80cbc0cbf0334819f819de0d0e0347019d00d7c0d1606ad049b81d0e85801858050dd0a5008ee431922d58191e30c1039ca277cf02c73e95d8c84400e9902568122e889b473b222fc134e1e0542722151417be1fe4461f87ad90e6c14b8615a10f10e7309df4e11047143172bfcd148e0524075b81f081f1c0f76459b84e981ef6b09a03d22277c0f7885800f13144e8200226ec605a853e029d014a0610c867e467fa196819740659067301a1819ac08ee42200226d087209a727250c5b4e7d2c1990cb28cb6432e27f590cb40cb7065d02be85d8c8cef033a01af80f78895a04ad823b90c6487ae422002d58122e88bf050f21be91bec86c606c781c080e2cb43608008b675821219a50cd4865a065b8339819dc0686034481a341aac15340330023b95df09d3202200256812bc04ae025f01eb9122e996e4206222fc0b8c0439041da2879115c06fa436301b6046f410016072865a067301a1811dcaef84220012b97ccc100116ce8d07176322578095c04be0cb7210310b8804390c9a089b9810a14f024dc93e00a1b835e91af69d1e432d032dc1a0e0d0e5fb33019054324f80286e06944e7d219680d0cbe820a620532095704c945ff21cfa5806219650cb8865a065d035380ce8674e6014921e0cd3040045b3abfec0818887e02570226d0988893e0269023b932dc8ce742e8032dccb5c1278087291320cfc8cff432d032e819cc06a833a72d8207df83eec1d7e2e08459702cd81f6cafd0429e014f824dc943709f0035e91af686be432d032dc19740d070687073c55fb22cee44ef8f4e820022d9d5df0895e0257012f832dc840c42e21e44862daacf0111e2cee454d015140a9009df07a721f695c16ae9a176101ec15e642fab433f233fd0cb40cba0673033b81af40cd6034b01aa033a685a102d1040d80c6488ee429901100150caf72423109178e7d2be150cb406590673033b80d0c0d5606bd0be5c21e2040045432bbe1493e1f574257026f80818843911370400462da18b90a740528177c223b9425c0632425701100122e8c8f0206222fc18f48416060fa16e85b3a19a41a0e069406a70bd7c150caec6429402578095c04be1097065b90b6285c402d08bdc9089264d208008c5b43172226d087209a70206232d90cb88cb7065d034380d7c04e4431922f7c191e0c7a460faaac85b3a14e80a6205320957016c5169c2f44445f8bd1c0988893e024f065b90ba005d217a4a21f833a6842a4673a32dc663c100132d4103212bc04de0f57996e83172bcec42e4a1dc063d287cd4134860605e721238317286f4425c8c7b063d285dd187c06c603929ff385b3a22b8116e08ba046b0bc310a740531029904ab828dc1cfa578f8518432dc85c502e30b4992086162a0c5c893e0cb722e7c243a865a034c034f81a9c06b516caa16c518f60b4e10d9831e9187c209a45eb21ff9770219680cb2066e0673033b819f4068606ab035e85de82ef8467fa4f8119740cd6047721100113689a709c504005508a131110fc4c3208008b6744af012b80b7c840c449f010e40aac083b433021989196e065e0335033f80d42089b52a521100232419f80d280698069f01ad439f48a8642940b6550b422ec6425f064ed170e2ecc42f60307c42c22aac42fa20d88317286cc18f4910b4647812189574ba910988887e049f2a3c82002256c14bc2eb34200821f8118e2eb6432d033d80cfc1e49547906890346813d0283410015d48865a032c81a240d1a040c427a01278141c9398426221870118c131927c1040045b3a19f839f484c4449f0127832dc840c42e8196a8238a2d9d0e52872a472b21cb10d8c0d8f036481b301b4c0dbf037b01c180e3c07250368037180d9006f40717036f85cb288b7045d08acc11ac0480515501055090c0492442382d385ccc07b044ad82978243e05b14957280c111dc861c0673219d14256865a065d017400cfc22eb098921b342f60307c17ee9ff342fa02bbc0aec0b86421722b79142e05ce0a01040045b3ab8c50a740a5e0298814c80f60a16f445f82338082a84160477281bc19cc8ce7433a219d50cb40cb7065d019780cfc0d070663834980cb81cf14683010315680087e12f6816f9157c10aa082aa13110de886290bd4b8bd0b7c1100272c11c5117e2e19432d019f80d280d4e0543214a0425c05b142d08b87508cc08ce02402105510ec12160f6084f604ad84c344ffc11c519cc06890346813d0273007b042330233809008415420b023b90b50870a4c94152b496b0afb5a732d7316de81f695b8c2cee454d015140a9009df07a72b7800c588c5a43088b7851cac872c436481b301c5c0dbe05c322e7c187e07b044ad811c108e28b67445b81201090c20304477265b919cc8b8e032d019f82624b4d8ebe411c50e4a872643630363c0d8a06dc03710396c08e088b7045d01201082a84860222011944072849242f60307c169c0c8e42d08487c2d8c50987db4b3b90a900b2f07db2b4152640a00d0392a546827b43298194e053c029f049b927c01437124f835e91af686be432d032dc19740698069f01ad40d1c0d3706a301a280d581cf1532a2781016be05ae05af0b3b9153409df07a7274c80f60a00d07db2b655115c046e445fad8d85b3ab640327685c602e2858a849f01278155c7a9a08008b6756c3224f8093c05be52b8840c826225184095c0abf43810b3716b60b5f91db6b5ae08e2ad5e4453811505ae6046e454d02bfc3c0690e80f140761836c236dd0d8c06cc038a81ca40e5075f215feb48608e2862e4603054550e4a8728436301b300d8a06dc06db843b169642bfd69142bfcec843ffc1ff40e9a076b01e181f0e07d403f901fe01ff687de451d02cdc5a982d404ec822be932a411c50a9c221d4394a39590e5886c6036481b300db006c806df2d2c87ff8764115f413c907eba2cbc4d309ebe165e2698132527b48238a1c551c5c8718436301b240d9806d806dd8365c11be8470445b822e88eec2cdd690c2cdcec1c1a080d0a069615a00a86832c2446831722f1c0bc8076907fba1960147c0bf7438f238fd0d8c06c9036e043b0b5dc15314d1c22b8237411c5146c551e1c9e18b22b982ffa0ad08acf42ac12dc831721bc80e5292560ca295cd0bfd0612051d0c5a831421714314c74ac3154109455fc2d9d18b68c2f030c818c9181c16fa0e04945c252d0c5b45b3247e42d94a4d080643c6d09dc7f1a09ec140a0d981ca20d92371e0f940ebf07df81f700fb48afe1652a1948151c054a02a6019600cac100c43f021ca50e548e56472ba1cb10d8c0d8f0364836580d980dde037b01c781bcc06f4071701bb81b7c2ca6079d2267846cc8cba0667033580ce80d0f164ca11c53d828d5646ad21968197e067e065f0b2b01e9c8bef0a6b2273d09d2a09e44ad01118097226694240213d8127408b713ff206f429d023b90880089b421caa2a85ed970b960b2195059182c934293014a81e74a4420f1421c790d8c2c9602cc08c1045fc8d563d82abb510378f4e9221078a121d8072046cb037f80a382a7a08e2852e0543815100a8c2c6045ed891083c50871e471f21b181b1e06ec039481b801bbe070007070396c58da099f026e210f00900ab53433f219681aac1ec1161c9662831722fbc14de221c463d210f03f9ea2b80ba283239137485ce06138aba862da3ce946cc8cba033a01a580d5006be0543229380a5008ee431921218191e24420238a1201587024c0433f233f90d00865a065b819780d6c0d77161c83ed939c4a5ef42d202cb8170e209f42fa0822421ae2fee0b3272ea0c5c9ec1521c878a11aac871e471f219680d8c0d8f035c81c700e5206e007070396c18f4a2d902f6016941f6ca2b8064721664082a86060613018a1413e8616030c017d0158c2a2c0f6107e05018880d0572a0f3a55d80af7057ba85440f1421c791c7c86c606c78379c0e2a072906d3837b80e000e0e03888396c111e1fd715f083d3939f4abf103d82afb512b60bd61334a2e19127c0b9f32dd04714317214d80a6a836a0f6084f604ad899a5127409ff4280222e8116e0c1f030882ae90bd411c50c5c8a6f053720da851d151e854782a1c48721e28438f238f90d8c0d8f06f381c040e1407150394839781bdc2bb507a72aee008e2862e452b8295818f4848050d5017d840bc07b0427b055c912b60611102c899a5409c093a0a05102605eb081905c3411c517de1559422302958240419f919fe8a3a032d032e819cc0cee06bd01aa024dc1e28438f238f90d8c0d8f03948396c4c7a90ec0feb83ed9165e2b96054f293200a5c4f820a4c82a60c5c8bdb10708adb90cfc865a0673028e856e210ec0f1427f5c0e3c8e3e43630363c1b9c06f2072f01b800e000e0e15b9a1498150e052c052d04f8118f4a1aa02fb01ec156900a5e1e9d0471524a1a298394a1b180e3c75963aca871e471f21b181b1e06ec039481b800e000e0e072d828e808e2ab4c45438151856a604804ba2810f02e8c89ba5077252e5084015630abd0aba829a829b80f608f4e44cf8256c261a50be0a54547a150e052c052d21aa8238a2a790a5804804223088b0275421d82404243c47742d9d171c1eaf52f584c4857fa4b8822f0acc83c6886c5436421b180d9206d806ddab2c8374237590d8c0d96036e036d821d811c21c5c9237275b06e84375237590d8c06c906cb01c540e520e3f0727843a42a2817f22a5626a913fca8c284b791c5820022d9d153e055002a8815481cfe0ebb03bd01ee01f3607ce03e801f440faa07d60202016d808d02a43088281f2555d4854c054d815380cac0caf080621ca51cac96c1436301b240b340702038301c400e3c06c80835010551f2c855902b321580413c654e554c8548054b0279813be04f1078f21e951e6ea6e803e62ab743b201f623974aa4947cb2a95454b60471462da18b91ffe2a38432d019b01a7c06b002f40a8d1425c05a11554066890c0c06250593235191a8e8cb7065d0339c1af6067806c3023b90c64a0a5024301100191e0c97501722f7c117e2aac063d21ca50e5886c6036601b601b7c9da60bd8149c17ef0c7a42f60bf78527024ed04b491180fb0851c55412a5b061b0654551c4316d549a8f96492c891083c509f2d1372043b00e3c8e3e471fa9b080f9886c606c781b241e3c8729072d81b683974aa55152d8a8e10cb40d3e035c8a99d0b420b5b153c016250c5088ae0617823690c6488bf0cf28d7b8238a316d0c5c8606031282c991a8c8cb70673835ec11dc863242430323c09008c7a452b1bf1862da2c390b628b0f431282d3c115c0632446d235ed117e0cb73fe52a264607816880b500b0e490f0d3e86a72353d0cb40cb7151c234fc181e05a2161d0f964f968a5000f98a6a546a7219685470aa2642d4121d8329019500fb08a3e151e876403e4ca8d47cb419a40d28193b53e0889b862da35e838f264f60b001f26161c85b14607a12e83172511d0b4a64ce090aaa2b0e530976177506c61b7f04004206210e9095ca8460b440c0f092705b185b3a316d0cb2865c465f2196819740cbf035c81af81ab41ec10315218a50c120c0f459106090b7d16da18f504c442712134809a2249f1137054c080621ca51cac86c6036481b20eb144a150bfc8bee4d17051c0238a18b95390859e059f016800ecc0fdf03fa018d418dc0f2754f5a1948151c054a054d815380cb00fee42cc09ae549f4a75c53c40fee432a09ae44d5227f9149fa32e9461c189053b628125417214f00a7c0540493f09df027881ea54d4e3cfa165c133542cc03fb9539e9b921c0c8d8f038714df838121c110d8c0d96038a8393c269e777a53408b2e14d60a6d5153429be53810558081d8bf789ab09ba09c2c11c53b2088a7022a011b90db086c614d721c54912c78a14cde071e436301c540e521da0535b0b2f1d8d13563c4d047142a7040310e5286c6036c05b05114e045408dd054e0b60900c8f131e2894c5a1948194c0ca7032a014f00a7c054014caaa6043d5278a6531884f114c72a6411db476424ca80eae3b2107fe132a0f468f511e29935c89aa44ff2293f465d0a57852c4287414b7aa5fd13be04f152af24391221099284fea8a8e08062826c113c889f443d810e052e28bdb0a6b223594aba2fbd333c9928113c889f443d810e052c628544547015280a9c06560657a90f854da95983b403b680eaca8c31dbd06580ec821da01db427b044ef813c54a9c2d9d18b685e205e326b794a823abd513e3aba3b20264a14a52a30c1eb4a4b51e8d078c525a8f178ec6130085ad0a5000b4c0adf42fd082790ac02bda0b344c060ce8491e4c94089e444fa21ec0870290f43172a4bc18f4a4390394a39590d8c06c9037426ba8238a18b90b3c0b3e02d00a4650d8c06e803830471515be856e45ed817e80ab20f3e457ba92d41c2c87a946c7812d0cd1c1bb00e140af745f781ea5133e24b514660f3e87f709ba07edc18b951baa8df063d290e40e52872a472b21b181b1e06c906ef01c781bcc0e2e147aaa3d84d4a8d4e432d03398494026b507ad2a3b47a34a3b139ec9a951a9c865a0673092804d6a078c478ba2f6ca6b414600a2a0f1a5352a35390cb40ce6125009ad40f188f1745f78888827543fb950e23c9e08e2862e546721b180d8a070a039484031167c05a003f4a15e90b3416ae42b09232838109b913b3c2f6c09b88dde46efa1b181b1e06c5038a81ba4952c14612cc411c50c5ca8ba45230291c0a4a0f7642c02712857f018b9513c85c205ff83018180e0fbf53250a28d1c7e86c90703839384dc81ff307ed23ff94f5c07a254520a1c4797c28ecaed451382b5c07ac525a87a2932524b5944421268126c0937077ba9928113c889f443d810e051160772525a83b9d289c9511326b0a3b099506e8533686ea85ed826dd2b4056ba50e08aa6055383e7c1f5ca2060e04a66d1c0f264a044f2227d10f604380be6a2f6c0f38a6b5525a899f10f4c8b4e3fbb0f2e43ff21460ac74146139eca1500fb824420f14299bc0e3c87204363036580e520dfe03a103afc21d8271c07df01e414c248a27028c014500fc087b0508aa17d0187e2100460f9ff38238a9ec0507c88fe074f07cb43e2e24420f14299bc0e3c8e3e471fa1b181b1e06c9038501c540e520e0e036d01ba93d6411c50c5ca80942cf02cf80b4007f4140d8a0981e4ea82e466b232e84b300fee451f2812844f2227d10f60438138b22f6c1e7ca4b5503d0a3b0eae09b6c1e7ca64a044f292d410f607a945f789c5ca274289c50248518028a83c9d0f6495440eae079389a943fb9166e27144f1309c14289c15ae03d4a92d479f47cb43e2e24420f14291184e58071e471fa1b180d920729036d09e254fee8f2e428c07fe835ca49286bb491183fe29e2616ce8c5b42f102f180ed010ec122303fd94f6a0794428c015c43c50871e471f238fd3c4c86c606c781b241b3e06ec0394838380db4264a044f2227d10f60438028e09e0816cc85b242d08122824848ce64673a1968196e0694033409f0109a026ad04cf01ea9110ca7084a33214b809ac2a1a08008f3f4acfa2f6c082c083602b821055098885640848a13e851da6c2820022279113e887f4d5d0eda4ec1264a135aa8589352c11c54f128435021b021bc4e80075153c901d154e0a089e53ca228ec238a92ad45a7016c94cf80d4e535a819681cdea4a00a4b8739839b29e3539ec1668155e05654a61215808704289c0a300751459b9d7c9396043b04dc8244613250227d4ef69d9e1a9c8d4f432d032dc19cc0666135aa7719352a35391a9e865a065b833980ccc26b5028e2771860b0628821d211c5082c121f420aa12180ac210910240222dd01dc3f6d0f2485181351232e819fe0d764b31047144538115811f61e28438f238f91c7e86c606c781b240e2a070e036d01ba84c94089e539c01d594e78274242cd02abc3fae058e458fa3b790b4206060a24a444876329cf9147c0b373b550ede4f609cba8513814601dbc8b373c0b0a3b09b0a16681d8ca6a546a72196819cc24a0135a83abd292e3aba4e420a3b0238a18b94dfc8a4605238149415fe27120f7915094d4307c6051b82bfc24b226c20fcd0fba03e4828dc1eec07dc4e0112be15ef0bfe4a298adf83f4a2cd924349928113c889f443d810e04e1007a4525a83cd917b65a7617de04e94a8885fe8334a335d0cb4065e0354959a936083ef84df28ef6457f849644d841df24daca64a044f29b9415fe1259137183ced4dd007e15352a35390cb424a007a7a5139254640260b3413960ec6130282c01e3d85579f2e935aa92d44cf88f4f45a705139256a945c0e3d15ae438f238fd0d8c06c92863264a044fa10e04da2a6b40fb50f3a43ed292d415fc0f4e492c89b24f1443539352c1c791c7e86c6036481c540dd4924a15fc78f63c9c78a220188729472b21b180d9206e80364038b8f1a435592a521ab21e7ea6ad0f5526b211dd0afe05eda2a1820022279113e843e021c840c8feb092d50cd2865a329f067e49250cff925aa995132542d990b6485a2425d06742b450b6642d9216a5346435590d58865a065d035380d7c922e0cb8900d3fd904a413ff0c1f02f60315d0e4a872643630363c0db80e5b45c705aa255d062e438aa38b90d8c06c9038f0395820402ffa0c5c8c9b49790e3e50470363c170c8dee425f0ce6433b21968197e0d4e06bf049b82d94916d164c327854f41ba1253c1baa0a5404a4136d0725472721b180d920729071fa2e484ed04c48a2e06e883952395d1b1e0d9606f301bb8aabc11c50c5c8a8702a3014d80a6a0c7a4240217b115c412c8272c18b9150e932a0c402eea194c0ca7029e014f80a80249f3bed06ea4364a2d284b3814d04e7c19a519ae865a032f033980d5256860bf884ea45eb9494853782fbca4cc2cbc7db42cb92f5498490a900a9604ef813c41e9c8f3a4feb092d50cd28cd6466ba19681974065e0673035e846cc06a9093701f814c4a85280878a49f862da18b90c648c8f0299031e9493e9534060f816c9165c0c5a4392a1c990d8c0d8f036e0396c49901f6a08d025f246530329c0ca8053c029f049b90fc0a49f06bf228f8197e067603ed2227d113c9df5079d223b917b60440057f080c41e9ca03405ff214a821d80e3e454f24da8b71497a5165c25ea2a2523d503068c4f84af812b8533c1378267428f9258c975919cc8674432d032e80cfc0d4e035c81ab016cc85b252cc01f810b500b4f03ed24ab815fc1fd71f6d25d2432d019a41a9c4916080086590663019b819dc0cfa034481a340d440d5606b3035e8248e8cba066d819f019fe068c0350035b81aec259803f0228f84b3aa4d54200896a416cc86a9432f0335c24c6040045b3a95a80b7c9466449f0128028c6538e0800903602d9223b908b286a94231016140cbc0b27466b8213c44f410014a5607b052b20964420642d9d3d8214ea5222218a5131c85c8441f040045b3a316d4af804c444c7a51840850084e0214816f90b8a05c6100683ed90b14903602d1016590c64864a425b040045b3a40d80b6486a9432f0335c4ad8257102df22e38f5dc2d9d09620abe04c7217442cb41001084c227a16ce84b1055f026390ba210360b2d04004317210044a6207e0529c09529107408360250824fc093c0f3a5006814a81f6ca54b02c5218180c188c7b063d214d8187c24a63fe7158a28a30b67462da1311131e946104b3216f90b8a05c6100683ed90b14958a02d1018c911dc8a66022009178232216a0121c05b24354a197819ae227a16ce9ec10a75218a5131c84a1441f04005270010314a3a0b6642d9256280fb48fb6457f07f5c0fc0a3660b558f3a8355232fc1a5e251603f02944d118c487e3d8214ea42509c6085b3a28f849e804f409cc03d394a1484a1105a85be85b3a263d28c205be42e2817184a048a5f11dd0c5b431722a19141e8526030e018c918f60640063d2162814de0fb6459b24af85b3a3ffc127e24cf42622518412b605be42e2827d909f4853a05278141011dc95340ca42165926bc857217cd0b6744af81311131c8b8e02df217480ba208c702cb2809c477410010818841a0477216a0a28c168464742d9d131e898e4eb52128124cc26d90a6c526208e28c5b4317214a00c6488ee46478121906d473b039f407b0429a0f4e85f38315d0c222e1a3c501f6a15fc1f6a0a28200d0f610400444fa227908727b36165e142b1f6d15241253044010e52872c436301b301bf40dbe2a3d0725472721b180d9206dc037f151e8220121d8334a335d0cb4065e06bd034b89ed432f909600cbf06ad05be8e718c7a8ba2a0698a011895826622669096a04b424e10c5a431622edc957c316d16cc85b242d11114853d0641922d0920448ba24793aa313a6285707dc4ea9817f93aae86c60381015a1156c90c208e2862e45238149018de0f76522e875090bfc8715438b21b181b1e07020392837d80e4805684567a18b1156c05d9020aa216c10b4914e0d14068c284b0bef0bfd1d354ea58f7685db8c478362a365d0d8c06cc038f01c940e304de6143c311e08e2862e42cf02cfc0c247f8e0834227e3882131215768d8f0e010612062d24c70281428f8f99c175855fc1ab01aec90de0db88dbb46df21b180d9206cc038f038b80e5855160d90950f24b31ec10c5506c84a87953d8987129a87ff813894856271e159e930242b09002855302a9c2b3414c82f9411c137e427fe1df484ee121208eac77bc249c478a23e411e8890040ee48bdb11c283b9d16ce9467442f81965196c865c465f21968196e0cba065f819940cd20d4e035c834380ce8068206ad018a5133605be45d385169175c044a138f0b67462da8f8028ce8659465b21971197c865a065b832e8197e069406a701ae41a4c06be06ad018a90c5285be4617018680c649ba9463f018f8150c89160b631ec146ad232fc197c519e47a20b674a33a1965197c865a065f81ae41ab4062951d705be85b3a316d1aac0d7a45911467462da19650cb8865a065d01a901a9c06b9035f018a9476018a616ce8c5b44ef83b9d28ce8659432e232f90cb40cba065f81a901a9c06b9035f035683d82062a4314a8eb80b7c8c0e0304a01585b3a2578174e65aa0800a39044eb013c413be07724773a249c46cca2fe1182232e83d828bbb066b019d01ab499a1065f832f840de88ee42200226d09ac04390f5204c491bd22f6c47100bfe471f2363c1bbe052a136d054a08062576c4db42fbc46b00bfb438f238f90d8c0d8f03790377c139e8a87136d077244ed08d9919740674088a8147046d4854e087621b711b7c86c6036601c780e588b9246780ee745f788d611b241ab03d8273c645fc23554f60a51390d58871e465d01b180ce806f2118722a1c4e7c2a38201894c7139f0b67462da73c540241cec0dd9832e835040d27034b01a980d7c05be5168835591aae8a86432d032dc0d721d230315218c9375289163a1b23044f60a35590d58865a065d01a900ce806be088a881bd0a4c231b4547032bc0cac100c4394a1ca90d8c0d8f037b01c841bec0724118e88b443e648a5e03baa188450fc2c180c2a1402461c86c6037b037e80e3c0721054f22ff90a5c1f325168a2c182a3a140208e286dc039488b911c7c8d8f06f7023b9090c102713ff1cf1465d019d0222a22fe10091cfa82ef06665050423690a1414060c5ca2e4463d238f90bd80d8f07070adb83049cfc862da1a780d440d7a0593218c9181e160608008b67432e01ab0081884a20b7d09fb18af1e0f0c5d04714543814d4191c85a509010c5b435ca8b150cb4052828c105ec41c706d8436d21b180d9207150394838fcaa2c316d0a50063245a320798238a2a790a208a562063065818af0632461705be890f06b9835ca35d90cb40cba067301a58222a43ca082a887a0216061d456fc1c194470383a10ec05a50242a1084a5cc1864314c11c5090421ea08e28e2e438c21b240d980dbb06cba2a38238a39590e5886c9036601b201b7c0415422204809145a2a380a94100c511aa1ca50e548e56439622fbc0d8c0d8f036481b302ae00dde06f301b201b7c09ba5123049ac27542ff90c5c871e471f21b181b1e06c5036e01bb00de40701038501c540e5206e006ef81c001c1c0e5b11200892c44b08bef1132026e9094a04a60935810552b5084ea42a2029bc2e8a0c7a42b8232392e8c858d15750471431722a1c0a580a5a02752120118f484b4025a82d5c158e15f20c5c899f107724e50136e8c7a4252812980bec0b57020aa2e19158c15f2448c099f1077226dd0888523e08e28445022301055090084a541c5054602a4813711374899f4252849ac17de55960d8c0d8f071f22308806288b91cae899f46cb06ee8394840305ff41528aeec1088a5cc11c50c5c852c052d0120118f4a03945ab881780858545e097004b9020aa2e1917bc5d32417a18ba08e2862e4537029bc090086dc46df21b180d98071e0396052605fdc216c57b42eb82df41198249411c50c5c8a87029a814d8090086dc46df21b180d9806f6039601401183e31ea41922e1a191e18ca0800848550e1216844246865a032c833980818846211dd04714317285bd0d8c06d5037d01c280e5221aa463d223bc10ec0c3e02fb022380a24954f42ee0873d3fe68af64393215b0941c307c0bd8216f436301c54439e0b8644ab81570140c8b9e437c2365871bc17d02b0c2fde413c2fde0c5c8dba46df2363c0d980e5f03960194463d41688280216c610ec1506427b0d46035c030ec2cb4184411b486d8436301be80e2a072905c3275bc12ec144a116e045e10d521b181b4c0dff038301c40430e869208e2862e436e01ca442eea0350901062e45ad036980dec0dff038301c400e3c0725043d016984314217a456fa7f600a008bf74ff9a655415dc0574050b831e9085c872a46c786d08ff9a30f8187e827a0c2204fc055d05aa842f4a11c461f825d8158c0bba4289238ed1b2c37de16b405a6043d0570831721ca41cbc0c7a461f1a55820aa1b150d8c06d811b50b6744ad025780b7c8b870e5ea1b180e2a136d2ad304ae026321348271451b46a7432391cb48e5b439721b181b1e0d96036281b881c7c06d403840105510f40adf4222012490aec2fde16ce8c5b4e5ea2e1c0bdc0c8e4ff9a16840c2c05b146a7219681aac0d7a0ca4216f90be018ca12b410ba080085b146a7219680cb20ce61096a1031088423ba208816c6173e4c3e08cc80ea3fb00aba43088a06908f0c5b8673033b8cd84339919ce865a065b835380d8405b1464b92ae862da35381afe05b1432082d3c0b5048c6413c8b86429b030f80e2c94870a2120340238a18b93c509d2a038f238f91c7e86c606c781b240e2a0e5b072702e190c220c57461f031e914ae205c0b130a9e8317230fc3c50871e439021b181b2c0729072f037f818f48536054f211c5150e0a560328a2d5c240411c50e3c8e3e43630363c0db806ec06ef81201133e052c09b90a572b6d052c13750ddf46c7838f8f144316d414a0b560cca8a86902e848082fb057c85c32517008e28e5a0647217b8170c9cbd4717222dca7441001081884420231202e829404da8238a1c591c5c8d8f03648373c1bec0dbb04bb8120108cc144a149c2a1a195c065518f50b060db42666441646a360a0088b72c6504b0061d0508823304f68527073c512760cba04c7a19d00cf006a8035f04f81414a23ba0d8c0dbf090b090f024482458405c16c6206a17a2404a743a3c662e1a0c5c8bd602f614c58883871e82fb030f832aa95cd0ca3067e068381a5009889fdf426f0a868503224e826d418b90e3c958643630307cb19c18b90bd80c7a4394a1ca91cac86c606c781b240db00dbf070b0389c0d9008b71039048586ab21ab10cb40cba06a7019d03f9416c610ec04154824a03b86ab21ab10cb40cba034a019d0879410f02e8c94b944dd222d8fec411c50c5c8a56052b8120118f48b5726bb0c7a42f60307c0b4a323a08e2862e452b0295c09008c7a4247024780bec057c442d0ac7838f238f90d8c0d8f038a81c68170c8bd60308843b008e28a9e452b0295c13f4048045cf280e50ab84a5e21d8236a16ae124a0c5c86e203948124916ae31ea1bfc8d9603901e288f1906dc89c51cf1860b8b0e862da2d6c0b44144d11dd08ee42448243c21541228091010aa18b6867e467f233fd0d00865a065b832e80cbc0d7a035281aa01aee062a4314a30380c64864905a305b1862da668534fc8c5e3a1310bc18b70471459b0184808bc1244062d21c950e4c872843630363c0d9806dc0386837b80e1c0db70876011b908cc08ce024021608082a8a560a348b1f851f0c5786a305958ac707fe82f904e5852b0485862d27760316419650cb8865a065d035380d7c0b664fe585b2891a9569862d22c790e4c8d8f0e1d093b29fb06c62ad30bef258109b744dd2267d150e554e0b9c2aea147c7cee0cb2865c432d032e80cd206740926089e82f6016942b847a9444f432e8a2ec446062dc2d584774316d16740b3b0b610c5b423b028fc0a4005210291039e80eb20eb603bb03db80f7c0f7f03e001f100f8a08e7062f818c01eee9fab4513814601f1e8658057f076403dd42d9d3e589f3207c7a19603e6c8a9604ef813c41e8e879a457f01ee93f268659465b21968196e067e0683834383d5e196e45d31eb8820022d9d1ffe1f47457d87d5c150c8b5f02d702d783ed484010f55a127808720d07434221a150cb40cb7065d019b81a6c069e0351035bc19fc0d5e03308131128c2095b05df22afc187605c6041da7db008c8165a115e0581164d04004206212b810fc04e24343219680cd80698069f01ad43de4193b4557024ec0c180468059b86a70f5e4100116ce8694434aa1a590cb40cb7065d01a180d080cff0f5587abc0818996e42571eb8820027d0008189eab421c81a112078227e095c087e044f251202714556838f42cd83a6a1e0702ff27ae4942c1ee90b000a3a059b9db8832a07b05150c94231aad059a0ad114af0e050b674f6f87ba41f1e8658051d01ee90b001f070f8aa1965197c865a065f819f81ab4098e42df225781e8e89df3dd50d9748081e438f752100113be04f107a3a1e6939e28cba03428343c3d56040c4257021f827142d9d1ffe05b40f75a7bc90cb4068606b307ba913be04f107a3a1e6915f61cf1449f017c8197404e44342811244d7419f81a0e1eaf03cd213c417b60b373c071edc059b9de9832a02a190d288696432d032e81aac0cff06bb07b00a7542cb80f7485803d99040044ef813c41e8e879a4e78a73e91974067e466b01a140cb4089e4f558196410fc10323d8e0f8f432c1eb78edc276309a7c19500b32051c0e8f81e6909e25b6627202d9e16ce998c42e4062a8eb60b678a158f7a844f221384c74513ca22417404e34758c9c1c1c791c7c86c606c781c540e341e47170d0b67449f0263d0b8826be093c0439135d1e2a0f5122cdc7fb418302c541104477412b82064793c8edc2cdc0ea207c8076f01e280ffc13e00a1b849b91af48d7b435f21968196e0cba0334835180d58051c092c87a150e3c8e3f436301b240e2a06ea0f41078d03cc417f917fc9d3b1f9f071e471fa1b180d920d9f036e01c540e5206da0703843b01f9e84004238a2d9d3cc205be45c382e190ac0056642ac81055108e1091020622369094208b702622120112b40444085d0b6745cf82e1917ac05580c85015991e8c855e02b0873c53bec841542e8816b811740596445f88da836314e7838f238fd0d8c06c9038a9e358a71a24f82624156017ac06113c5b043909b506c5436421b180d92071e072b12858f198757023b686c6039484a151c7e86c90375074e08e2c1c550d8c071e3c5105580254076e42b342e1c173c893a32770b370edd051c3c3305fe4e9d8bfe838f238fd0d8c06c9036281c541c0e05684567a15600ab20b8642b104158ef481d440f900ede031723f3d345010ec0b60878340bfc902117fd071e471fa1b180d9207150703937d8edb062e82f610ce8efd1e03857d9df685ff21c791c7e911f036301b242ae0072907271d7c887402f580bd816aa0bfd089f421c94f88362a365d33a486c6036601c780e4a071802ff231693bac18b208e2862e4edc22918148e0524073d83adc18de1dd50ed3031690c589d8e4703a1b241c7e05fe45ff21760a83c1c550e2c871843630363c0d9806f6038101c941bec072406cb815a1159e862c45db076f40f5c9dbf020aa216c10b4287a084408ba13ff0a07188f11c544cd2253810b610560c5c9daa438aa38b90d8c06c9038f01c941cac05fe45ff231690c588c86219d1d7b436301ca43b408e4e4727a1b241b2c0e3f038211ae862d218b121d21d8e4a1705fe8ec6075ed0d8c06dc0394843b03b060c5a4316254503a8a763a166e1d8c3b1305684eba8acf838aa38b9237a459e3af686c6036e01ca421d81d7c4727a1ca1225a8d96036601c101b6e44863ae618ba0e04072502b422b3d18b4862c45cd02ed85c3431690c588611060f90fb8317230f8187e440e0ba20ba6141d040044c72263d12be093f081905fe4e9e8bfe851f142b837401c08099885684567a216c94c41b151b2e86c6036601c608edc1b140e2a10f54961129a838f25304ea5c17f928888725436301c540e5240d20e3c8e3f436301b240e2a0e0725350e0749c60bfe8463850982ff243d51c9e8d96038212df85ed02f5cb55417b017ac5aaa0998899a44a70253c934c43a026b8911f2ae10b6744ad84f94098884f405c7028390ba216fa0e528e56436301b240e3c0e2e08700bfe862da1a540d741c44150d1d121e370b6746bd21af90cb40cba033f01ab039e2898e44c7a1ce112bc4c3e1cee13124e78a32e834b424f84c7c2d9d18b6863e0607197185b3a316d0cfc8680432d019781aac0d7a06bb818c90c5486294607018642df42becaeac263d127c040045b3a263d131c849e04af012b8e724197019fe06ac04c7a24f8e68c100116ce898f44c721278127c04b004af8664c2df42fb84e7c293839b2865a033f01ad40d72098f4315224f8306c316d1aac0d7a0a9a018c90b629ccf4e6006ba85b3a66502df42d9d0c52862a4617073150b6c060d46b7232e80d4c2d1a16ce85be449f0263d19fc8cb703528b4682fa0bba837281bd80958281a18b69b834ccc86e24395694e6433f21a010cb4065e06bd035dc0c52862a46079c79820022d9d38ba881702290229808e804060239071e0390e865a066781a481aac0d7a0360816f9350e098f44c722eb8096005d504af018a51aec8cba066b01a58150c9ba9426b0325d0b52088611370b67462da19f80d2806b904c722a190c52852805d7016f90d588cba035f030bc31942d9d18b69c68432d019f80d72098e4314a18a9175c064a0607816f90c6486ac465d06be85b3a1a881aac05be4d4382639175e0bae0b2b0b6746a7266183544100116ce8c5b4dd9a15400aa4073e02020203c0b721bd346078305838121c350e202710c0b628d4e43542196819740d7a06bb018c90c9418a618b68c96246304e111370c5b490f816c5386e06294324818c9263214241af506b9432d1534862da70343826865a067d01a181af415340319216c51a9e86a84355232dc19740cbf066d034fc0ce20cff06bb034bc161e898f44c7218a5150c845843240186009a2046944b322438272419b01a7c0d4e0587a16c5257a116218b68916053304fc42d8c316d37e806324957235e91af6865a065b819a40cfc0694035c833ec131e898e4314a6fd90a0a053112cd0a86426b19fe8df8030bc314c4e3c6f7417b064741ae51aec8d77432d032e80cbc0ce6067d01a240d1a0cd6034b01a0011dc84f404c7a263914cc0a8642688135837ae86180507a243844dc316d12cc993d4324194f862da18a90d7286ba46bb235dd0d78865a065b832e80cbc0cbf0673035e819b40d3f066b01a580d00067205872263d0b44093b0477218c933448a660234a2a19121c04d61137040045b3a6e95350e098e4d4122eb810cc08670da70629862da18c914ce0528150d040045b3a316d334205be44c7235591aae86ac432d032dc197406b9067d834380d7c062943152303c0c64864a032401860339e8867021a0101409c8259a16ce8b7a05bd83a6c1dae05b8339f040045b3a316d36081b6845bd018000c040e9b076b816d40b70158e4cd081ae50d748d7644c7a26390cb40cb7065d019640ccc0d3f066b06ac0d93c100116ce9b54440b81144114c08060da5a1ae91aee8cb7032f033dc0d320d3f03400263d3698058942e48aae820026d2510cc0867020106d2d1aec8cba32d906092a11062a43049ace85b3a6bb03680865a033f01ae4131c862945d71aad862da196419cc0d5606bd06c78366e062a4d831548820021ae91aec8d77465b832e80cbc0666069f833580d50068002d8a263d131c9b240206221380874226e08008c5b441b820e80b148c0f2179040045b3a316d0b4408ee431922998360c86ba46bb235dd196e0cba032f01a400d2c068005432263d131c85294250024fc331a16fa0c528c2e355b0c5b4787053990cfc8cfe467fa1a010cb40cb7065d019781af40690034b035dc0c52862a460783058d59c16882b1408ee492f22998ca44100116ce8c5b42a8015480faa040402db06b390d7286ba46bb235dd0cb40cb7065d0197819cc0d7a067b834fc0d2c068004c7a251d182c05894587227bc0b446a7a18b6862943152303c182c1abd04a38263d0cfc8cfe467fa1968196e0cba06bd01a400d2c6ace18b68cf6467ba19f10cb40cb7065d035e80d2a06910319219280a522a1a08008837041d058985b3a316d0c5486090607830580b7c8d5643562196819740d1f034a019d00d7c53f211dc94f90c6504580b150b67462da18a50c5486090607816f91aac86ac432d032e81a9c06be08fc05b185b3a134034ea8b6f02dc06a090d009a7e432f0303c1aee18aa16ce898e4cca22eb8a974316d0cfc8680432d019781af40d770319230b8314c2d9d18b68fff0ce7a2dd80bc005e102f102f181d2c0768078381f040fa40fdf07f7a1fe40a381a16432d0196419cc06890346813d034301a54457f0fc782570257c0f5485341ecd05f60ca3040047e3a68c4081888470d1da152820188729472b21b180d9206f6038101c840d900e2e020aa22e81f74855902b3264c12a3a190b140d1a280d16214b811dc994f03d5214d01ecc895f02308506824f010e4131e84d8498a8cfe8238a688514ac151811dd06dc48a4836ed1b7c86c90366038b8d0cc549033f090ec436e236f90d8c06cc038f01cb0942c277c329e1eaa08008669033f01a500d72098f44c7218a50c54893a024f025680c0c19f00206232d90cb88cb7065d033ec0ce819fb426b023b911368440061b096685432141421e2259a2a480a9e46fd237f90d8c0d96039481c80942c211c095c095f03d523d9913be05340cee83ee91f8e858033c70cb706a30b2785f78677d0d8c071e0bfd06ec037914a282a5040310e528e56436301b240dec06c80503222e820ac40d82d8c1b150d8c071e17fd040045b3a316d3342098f44c721278335e865a035c856380c52862a42df2303c1aae86ac46ad232dc19740cbf0677819d00d7c0cbe0319210310c940649021402138122e23ba08008b67462da19640d440d560206216f9085204280300818082cac363820ac11602c4c2d9d0cfc8680432d019781aac0d770ac705be8304824f80c549620131f05280c65199008010d5a4206232fc65f4263d131c849e0258840c85b3a3dfc0f881312434a21a590cb40cba06ab033fc1aec05be4cbc098e862da2ce8167607e842d8a18242c501aa2175c18a616ce8c5b459d02cec0fdc0fe602d8a16f92a98353a16ce8fff2a030cd611370d0e138f0cb6432e232dc19740d0e033a023b90880053109cb191d327f0b67432c833981aac150d42df219c92b1c8cbf0d790c8e4613103b857f017d85fbc2fe90ae865120cb406b90c510ce60343023b90a62044009c90ce608788316d1af406c1064b86328238a2d6815b68ade448385a68c728bfe829906328200264e85b3c3ffca82c15440aa40f6e07cd90c085a7925e85f784e884df04d8829b0c7a822c02ab82c541ca51cac86c6036481c180e200719038f038b817f485d905c32255c173c85740238a2b6d15bc890730d70bfe438f238f90d8c0d8f036281c541bdc191302b084158238a229c08aa09ff4280a2e6c96e42b9c188c194612ae62a209e2052a0c80a1268126e078103c201e242fec26da08e2862e4c2c861a031f0859e02d003e7c0fea5cde312e18e24553815501f5e17cd421e063bd0d8c63a216b40706038801c7815b695ae465785a68394840302b5c8e3f43648381c2b3418b90a3818cb4603018141db60c670c4f02fe930e218d60c52850185ad022e8082a86c5436301c080e0c071002d302b6d0ae8159a314e18bc0c4f056b920188729472b2395d0d8c06c906cb037780d9006ee0ba5974d8238a229c08aa050144ffa12a8315e86580657840310c2a8729436307218ad721c791c7e86c6036481c541c0e1833170d06f64bfa0dee837b261b90d8c08772919062e460301814280c1c791c7c86c606c781b141bbe1567082b081f028e18948a6d94e68bc4856b917f48a8e02a7032bc3112100c4394a1b180e0440fa0c5c8c060302861c430e8103e4238a2d680e048e0643630363c0db806e20388812010b4c0465056da11100aec124a1c1c8d8f0703103e821e061b8116e14060dec9779436306ec831722d68190e169a0c5c8b5a02f28179818ec06340aa0238f91b1e0ddf070701c4409b88adb421e05a68238a18b9160c183f42e0017900bca05e6063b01da42a80871e471f21b181b1e06c5036e01c281bbe04dc443b810f0082a848042b08111057b4601910ee043c0c04060d1154e0faf0b5621c092dac381e0948281a0a3860ca0ac0159a2e3a04714c0a21c791c7c8e3f43630363c0d9206c5036e01bb00e14071506ef837b81c0e181d020aa12012ece5d0608e288a7022a827fd09540b8642cd015802b2c15805dd456b917f4900c4394a39591cae86c60364836581bbc0e2e037716a787cf81fd4b9ec11c50c5c97fe42cf01d981f3e15ab42a6172c8238a5f342fb088a7022a83b6c0a3817f046ef2377d0d8c0d8f0394838f8b69426e9095417e7436301bd80e3c050145fd2309cb5541bb00e2a07290ba502e1920180bfa4ad624a801c7c8d8f02b0037b80aca8b160a0317ad0be4215302b5c871e471f21b181b1e06c506ef855c420ac15501f5e16024a612516c38345ef8137484a9020aa1b150d9086c6036481c781bb65d360c5c8dde46efa1bc10d8c0d8f036481b140e520e3e06f7810552b5c88be025484031180c281a0822178f0bcd05c582b5c8e3e495381c790d8c06c5036e01bb00e1407150394839782018175142a3176382a6015102b5c953d038f238f90d8c0d8f037601c541bbe5da20c5c8c06030285e190a9815ae471fa1b241c0e40fa2ee81776436301bb02ef205014ba6a377d0de28d8f0366038180e125daa1bde974d436486f0837b05db0280c38f91c7e8d8f0364837b81c1c0e070bb50501838101c1826028b170ae1174a2d4b048c024685a9c0ac215f208e2862e426e226e92b58899f45a38169018f4848045f782d5c0918057c4b3e81584170c8956082b062e4ad62593c168e31ea2bec137212ac26ea10ee105609b889ba44cfa12a880dc10f0242c18b9087805a50b278c7a8238a18b92e2c165f2b5d04714317216780b4007e9455782b6d0e0c8e0e4384a1b181b1e06cc037601c541c7c06f12e170471431725c742e3e172042cf02cfc0b4007e94557811780b345b462e345c6e1fac859a29570fda42cd16cd8b6c171782a7043b1229456ba2e14900c4394a39591cae86c60364836581bbc071e071701bb82d4e2fea08e2862e4ad7254f40e3c8e3e471fa1c810d8c0d8f0364836580db806ec038a81ca40dc00ddf072d8381c1bfc0a9e4b710267c09b889b6443b810f009540415424022e1908ca053802b10236918f4856644ff02b68647411c50c5c8a6e05378120118f488b7021e01694242c5ae8b6741b610db486c6036481ca41c7e100c2b5d0adb42c725300707c5b04b61418b9180c0604030283f69155e045e058fa14051c3e86cc0df3100c2d7d0e5643648448c8aec56b91c7e86c90891916f82a7056b90e3c8e3f436301b240db80e07087624c043f4c11780b3413014814847082cd0565828e16a08317217d80be853160be80bef2ccb04dc44dd25a3d133e84a92ac9161e07bb01d08b4dc13712b402ffa1dee07ca075f81f6917b6052a07dd859890a8c0fbf03ee059e07db417f10e3c8e3e43630363c0d8a06ec037901c541bbe04dc44dd2267d095404a9027522e190974105608e2848c0246815f1176c19460c5c90ec4a9201b710dbc8dbe4363036580d980dde038f039680ddc072c02fe256d818f48bee05f38267c170c84aa136d0fbf03ee059287db41c791c7c872043630363c1b2c06dc03948396c1bfc15b6054f231e90a70164f421e04808a5f858951b1e0dda06ef9556822f0591c2c6858ee08e296254b188363c0bf88dba037001c812bca0d960240237f8b0fc18b918f495b6472da2bf81b1e0e3e17fd15d80e53072918f5162609ed062e4b12a194017ce0d8f0a9202e191bdc04aa2a630cba06bb062a829a84808317237ec1c7c0a9e432805fc88890680829c0a9e82a5032bc0cac0fbb0b0c22f6c3ed411c50c5c95f50b04214900a4a077803dc83ded0f7895f304db21bc10d920def022f09ff83ed218b90f940ef707df81f70b0042a980aa82b7a18f48729472ba1b181b2c0dde038f01bb82be609b64a6b099f8238a11f8af143dd81f7e04aa0af221b180e3c07dc0806239590d920e2e05c322bf80be82fea087852c20e5207dc20190471421a821b811fc0e9f026e24031220e377a1f9c8bdb2b9506c6038f02bf85ff422790cd28cd7432d0197819cc06a9092d05b2898b871e871f24a9c4db418b9180c0605074f814a809480500437b237b91bde86c606c781b240dd806e9071f01bc0099489b64a4d899f85a39316837421ba50d8c0d8f03760377c133e26da17b6058017fd0580055782f6ca2ac251841dc11c5090088872b31065a065d033980d5010360b6512a71c7d05b24921210e919cc865a0ccb0b664ac505b28238a1b140db806f2038a8120124d60b864537017d427542d9d18b686000300862882d1153485b32168828ac18ca0e3c8e3e471fa1b181b1e06c906f3837b81c9c0501462ba30fc27b411c50c5c8a870537029bc09008c7a42d211048ab80b86825489ba838aa38b90d8c06c9038f0395820182fee0df4051a0a2504a9043b89ba82752111420ac11c50c5c8a9e4a5f829b818f4848042d28183864741b180dd806f204cf04e984cf84dc837601bc8a3142fbc2754403054f4373c1bec55361b9c06fa04bb8512832d0d568314a18a9185c0c0f0c6508df49c0903188061034838aa1c610d8c06cc2739062e45e3817905fd41b150d908d97436301b240d98071e072b01c6080cc316d19cc0d7a222f0614140d14840d8b06410c650629432ca196835cc19650cb8865a065d019a41a9c0674248b0715471721b180d920dfa06dd843b054f418b9172c0c860c2b06c61bcf145c170d048609010651428704bc851f0c5a8317228f8864c16603f04522c38f41b2128784032181e19060800846a4234a22bca764110490fc30584a3c2e585c341684242c19f80d5c146105df098f82df22ef91aac865a0d5d0a4e135f08ee4319214a414cc2a1a08008c5b4319250dc1af48d7e420621968197e0669033b0523844f4103108c023ba16ce946c131f1108090107292497040045b3a24bca6d42d9d131c84c445c70947822f058e83040293c320c13b8793413b876fc100116ce892e02620edf85f782bf85fd411c50c5c8435043783a5c1d3e0742463d21600155e0729456f21b18383437991b1e1caa18f48b8649d38e568a2a0ade836306c583648e1e85f7029bc0bf88a9e4390236586ff42bf82b8411c5114e045403b0a3b191d7e94ad4814930182d20485836301c5495042379152e236e0c5c8bc702f203f590fc8930142c00381d27182fea133c273e0e0486c6038a81ca420184a82262838fa0bf884e6136d05fc45ed0c7a88e2a2669096a4ac2096a2e1a0e0a86cc1baf0a1e4a4106d882528415821f08ee836301b1420ac1b1837942bfc272c123925bf0d8f1bed09df02788799836306e8837421b1837d410010830082f09f504004206210c50cb2865a0cc9040045b3a2138087c08ee4673219d10cb40cba033f01ab09c74487833f4196867345184a3545054a33c17782df410840844281a258c10020800885e02622213844f426784e74517c5b3c35e83194263d174c13120d7c49ba0d8c1c56220e40320b6488ee4245010e822742d3c2d9415c117fc8e0e46c78e3e844fa4b8c2d94441c392c2fbc9bc4245d14cc18ca09dc09db1e2f110c16cd103d0d0d047142408121054f418b918b4862c487aa307819360e2e463d21b2472b41100196e0d0e09cb0cb719df0659432e2196819740694035f13da838a81ba8952c2f6c4db44a4071fc13a510ae273e27f01428474f93a28a1123a5c26d24e7e09ea13e2150c865a0d29047149d52207811ee140d0a0a0489411be9377088021c950d8c0dae119f065a0cb30715438b21b181b1e06d806d78233c46fc18b927fc1403438aa1b180e4a0c5a431623078187c31ea244a482a197433fe0c828d4f465b86c08394a39590d8c06c90392838b89c3c2a6827b28e97074f93ef84cd2471512dc47120c6491131a9d13eb438aa1b180e4a4e7e26b8139f4392a1b180e52124b0e85095b052f02938127604c4433f233fd0cb40cba06bd01a5824dc2a1a0c5c93a209b4843b10db88dbb46df21b180d9206cc038f038b80e58110045e3817902fe43ffc1ff40e9a07c381fe026d213c009d524ec8876418b90a9c06550657031e90e528e56439621b180d9206cc036c01b201b7c4b521b768dbe436481b301c5c4d4e0e2a91d9436311c988f592c4825b025b893841b24717411c50c5c8a460292132083172301826d2316a0c24316a09e209e61e2f06e806cb926782988917865d0d0f84ad8297828341c0921ee4b6e17b40a5a09b9040c425704e282ef131a86c786d982df22eec4c741b2471fc255c503432e80ce823ba1974347a0c58936e18b50b2f02cc0fdb85978f7a865b8d7b82382237d116c08ce082b0aff0925a2b3d0ac245be21ea17fa15fe17fa0e52872a43630363c0e4a0daf031623169119e8610061f8b868242a1b651b1e1b820e4a8728436301b300d8a06dc06db843b096a411c5114e045411bd08c6122f061e0ca3071e471fa1b180d9207290727110082cc0ede85978745859787e18396110085ff217f917ac40ee08e284f104f382a6815360548054b04cfd08fc08fe059781d1515fe12df4969816603a8c11c50c5c932942cf02cfc0b40047a07e32160026680b2f0fd30aaf0980a38191b1e0da7070701c380adc858e420f087a8447057a8238a18b92616852426490b2f1ef70b2f02cc03ded0f908612022f031690a02872646c78dee85dd85be862da14a0918c1b1872f4309c647432dc3424363c1cb6323a18b6852002908a86849f05be881d06c5849d04c4824f040c8238a4c0d114e0b2f02cc03b191dbc922508e1059825ff0aff25bf058024f512fb0c5d062e459784b841fb68aff0979845bc22ba112d062d243a421902fde0ac211234567a1b240e088e17038a038fc1cac0d9606db0393c11be90e90824a43185fbc335d0cbc1aa615fe12db02b422b3d0ab40560170d0702438221b181b2c06c5036e036d823e848ce0e0487044363036580e520e4f22010c5b469d034ec1af405690319217c45734217810be103224821225258310281c9f122d246705fe42be24a9838f4316d09100b560234a18c9222619c20e520e3f20330aff251d0fff06af835d8177e313a094c2e1a17362e1a2542316e0af48af742ee040e4170c855815bd0d8f1bbf06c60e1511c54935899a89478e3f82ac841582d1123183812381d0d8c06c90394838fc942c15a123ee0ab6082b0444082b07024703a1b180d920729071f903483648e07836486ea88eda1b180e140729081a238fd0d9206ea0703928185ff240e42ff4363c0dc01216238a899a493ca49c80bb4056642e70b868557856888e2a266924e4056642be2108810ae10560ac0056105c3212a020ac316d194c0ca70c6504a6025282e1912de1056238a899a425b0253820ac1001113e889e420d0109820642d9d18b68b6f02dc063282d508ee8362a1b211b2e86c6036481b300e3c0e56038c1034880004158487046488888b0e82428480822008ee857f9034832d032e819cc0cd60354049082d94365d202049062476227a0d8a86c8436301b240e4a0e562201048a11dd110524370e2e48f5a1b241b7643b20d8c07250c590470445d84158477218c90cec8cbf1afd1225046fa47d108ca06dc486f81b180e4a44020db08db7436301b300e52072822010d4e432d03398477425384cd4483d153410ec436e236ed1b7c86c6036481b300e3c0e2e0396103488f584804241286c6036c0117823841b14082a88bb0238236d91b2c0704088307c988f821b180db811f446db236580e0811f70f93063e032486328567a15a10ac4440608e288df42382119486c41b600e0408df442d02b3c3e4c11c50e2a8e2e438c21b180d9206cc036c036ec1b2e08df4238211701176048042328415837401c788e7c1c550e3086c6036601b600dd00d970238226690840105617fc85fe48e2a26690b9805da170d06d803740237d085809e60999094f170d11c142c00f9688ce246d50e2a8e2e436301b240db0070206dd82b3d21d8085a11bf11a8454d043b10db886c6038101c78159e856842ff22ff90bb20b97170d04714891a1b241b7605610567a1c111b2c0db6046fa11c108ca409e0c5c915d08b38454022de0bf742ff213c413cc0a9a02a4044b41f2c8bd602f6031e9218c1177436301b600dca06f6038101c8411be847042b42185408420415425601b290a00910b46cb011980dea13da0d8a041542ac815a10e088d9606db022e823841c791c7e86c6036481b140db806da07039153838aa38b90e3086c6036481b300db0070206dd8365c8a9c1ca51cac872c436301b240d9806d8038101b201b7c0568420aa43b08924453920723e5a22908a9a087622ff90db886c60e3d062e42fb017d018f48b86489821b180d8a0415481682adc0ad08e0643822363c1b2c0e0e038d036d808e0842007cb22e79190e15c20e04056842ac0f968392a393d0e5086c606cb01b300d8a070406db903082108470836d0381c11be885a159f071e471fa1b180d920715039483938874c168811dc8b560c65092611dd05a90c65065a1af5065e1aef0d3f465b8d4f869fa2a19196e1a5619741aa208e288ba045b90f083648dbb83630729855b0568857f87c9860f0c8e863d218385c3415685c3418b918b4862c460f01840218631ea0e342e7a1cac90ed082b06c6036e10ec862d218b10c20432a150c853111dd0480420aa36ed0d921b2208e28494024a84808868062e831721c791c7e86c6036481c540e520e4e21930bd6170d04714394a1cb10d8c06cc036c036f886141170240411c50e3c8e3f436301b240db806da2185062c48668326c63d431690c58860e02ec0b86862d24318190c31ea18b4862c45cb018785c34120108b811c218b686a206bd02c99169e18ca0c5c87c947cb21584212210a842fb017d018f485ec05ff21c791c7e86c6036481c541c0e0b8642ac05668238a18b90bfc871e471fa1c810d8c06c906cb01b700e1406da06ff02369116e04804222015f109220b57054f2295c63d441282d8c18b910ac08ce0232810b020f605fe438f238fd0d8c06c90385038980e2a071c0703815f12092856643270156017742e1a08e2862e42fb02fbc18f485ec05ff21c790e4086c606cb01b700df80dfe0240214e414b62a7a0e52872a472b21b181b1e06c9038101c781c2c0e2707170415c17f487c947cb215840acc85f402ac0b868821017f90cac047145ad01f251f2c856102b322b580af28af6424805ac82d1063285ad0215808ca085a02d6057c832d0d4e865d06a082fa02e19172e07c942b08566832d0669865b866a82fa0b86836306d8831722f580bd840520b5023ba18f631ea17fc90260bfd08da42330480820aa11c1084215a2083c083f0238215a11b6c8d960e0908b7090105f4031722e190bd405f618f505f602f60c7a852f0256c272c29381276136a0bea2e1a13ae404a0c5c8bfe42ff22f5c17b40b8645f38c7a852f0256c27141b3038c423b90cb88cba0ce9062e432b032bc63d42669099884a50253012d0096a0b86420aa1c610d98365e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19119 23214 == neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19119 23214 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116)) (b8 : f 8 = true) (b13 : f 13 = true) (b14 : f 14 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b113 : f 113 = true) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 28, 65, 72, 76, 87, 97, 131, 136, 153, 181, 193, 207, 214, 227, 232] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, true, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b13 b14 b32 b36 b38 b43 b48 b65 b68 b76 b90 b96 b103 b107 b113 b116

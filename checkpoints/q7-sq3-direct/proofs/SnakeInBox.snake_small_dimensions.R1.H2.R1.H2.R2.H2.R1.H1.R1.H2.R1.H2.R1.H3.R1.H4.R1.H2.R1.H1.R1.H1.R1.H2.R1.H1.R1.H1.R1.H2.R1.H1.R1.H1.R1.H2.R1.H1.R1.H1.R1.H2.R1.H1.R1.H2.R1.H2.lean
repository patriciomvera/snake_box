import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605869319544422404)) (.fork (leaf 79791760605869320014209030) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 25840603750407)) (.fork (leaf 43433863667727) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97316511015053) (leaf 114908697059469)) (.fork (leaf 97316511015049) (.fork (leaf 114910844559503) (leaf 97316510998665)))) (.fork (.fork (leaf 114910844559501) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 46730922074117)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 154) (.fork (leaf 2080595987) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 99517145063557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174565))) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31338833174537))))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 57727112241161)) (.fork (leaf 31338833158153) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121824421) (leaf 128104447402149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 33538124898341)) (.fork (leaf 24741897609229) (.fork (leaf 33538124898317) (leaf 59927477723179))))) (.fork (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 61026049810471) (.fork (leaf 34637770743823) (leaf 61027123585067)))))) (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524477583) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751733905) (leaf 130572843752768134553338000)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (leaf 135801968418983)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953542185))) (.fork (leaf 35737953443865) (.fork (leaf 94300641405253634983526424) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 4362543137))) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261)))))) (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992417901034094726)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 128107668971721) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437))) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525)))))) (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301325) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61029271330891) (leaf 61029271330831)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 122609573945543))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858267791) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))) (.fork (leaf 140244250521373594172883088) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495))) (.fork (leaf 135804116164807) (.fork (leaf 135804653068487) (leaf 135804116066455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 68725987057741) (.fork (leaf 121510330736797) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579599)))) (.fork (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690051153) (leaf 53332690051105)) (.fork (leaf 53332689952801) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243881) (leaf 62129454227497))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414))) (.fork (leaf 141303956300021) (.fork (leaf 136905775554793) (leaf 141303956283625)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245757) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))))) (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4210983)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4309293) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325685) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4276537) (leaf 4260159)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4309317) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276583) (leaf 4227433)))) (.fork (.fork (leaf 4276585) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4260215)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4325759) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4440461) (leaf 4407695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4555175) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489649)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4424133)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4538823))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4440533) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4489729) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))))) (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 12214558774) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 1925179) (.fork (leaf 1925307) (leaf 942139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 1925211)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188)))) (.fork (.fork (leaf 37984780302) (.fork (leaf 38253281302) (leaf 38387613732))) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38924746820)))))) (.fork (.fork (.fork (.fork (leaf 39058980934) (leaf 39193231434)) (.fork (leaf 39864483934) (.fork (leaf 40133034092) (leaf 40267268206)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 4964915))) (.fork (leaf 5046879) (.fork (leaf 41478251061) (leaf 5128809))))) (.fork (.fork (.fork (leaf 42149421623) (leaf 5145195)) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292603)))) (.fork (.fork (leaf 5292669) (.fork (leaf 5309055) (leaf 5374599))) (.fork (leaf 44162933309) (.fork (leaf 5390985) (leaf 44297167421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44834103871) (leaf 5472915)) (.fork (leaf 44968337983) (.fork (leaf 5489301) (leaf 5554845)))) (.fork (.fork (leaf 45639508545) (leaf 5571231)) (.fork (leaf 5636775) (.fork (leaf 5653161) (leaf 46981849669))))) (.fork (.fork (.fork (leaf 5735091) (leaf 5817021)) (.fork (leaf 47787254343) (.fork (leaf 5898951) (leaf 48458424905)))) (.fork (.fork (leaf 5915337) (.fork (leaf 5980881) (leaf 5997267))) (.fork (leaf 6062811) (.fork (leaf 6079197) (leaf 6144741)))))) (.fork (.fork (.fork (.fork (leaf 6161127) (leaf 6226671)) (.fork (leaf 6243057) (.fork (leaf 6308601) (leaf 51814277715)))) (.fork (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6390531))) (.fork (leaf 6406917) (.fork (leaf 6423303) (leaf 6472461))))) (.fork (.fork (.fork (leaf 6488847) (leaf 53290852951)) (.fork (leaf 6505233) (.fork (leaf 53827789401) (leaf 6570777)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6587163) (leaf 6513241))) (.fork (leaf 54633194075) (.fork (leaf 6595163) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x27dcadbe852407a3d5a4aad2214941c5c0e8603ae03cb81e7607a12aed81e65ad788b1626e5b5b3c0ee0a20a4ead048e463533ac4ab4889360292838b80e300e8603a201d701d760f2e079783cec0f4207a2024b031eab5cd56910e60d6afad714be1974755a44292838b81d0c075c075d83cb81e7607a19f8555a442c4016240b14079c479b357940ee0843c0200b3ac4ab48871803a203aec1e5e07a22b2da17d0ad188a3a051d83d1d1e3c8786483c225980b502e48423a01be962ec0d77048d235d9357d59f5ab488525071703a180eb80f2e079d8fd7d0cb0066003360337c0d103473abf755a444b3157700802ceb12ad2214941c5c0718074301d100eb80ebb079703cbc1e7607a103d103d1d20f0af2718bb0b9210df4b18a048d235dc1dee8d761f5b83c799f80048111b30786aad2357cd0a8c0a8e027f03bddac06563b42e433ac4ab48871803a203aec1e5e07a2051d028ec1e8e8f1e43c3216a0944a31760633a31990c540622048d2f6640bb08481634355a46aee13ac4ab48871803a203aec1e5e07a224672ece90dd08dd6435b01ae81ad60dde037b037e81c0e048e463522dfcab4889360497831f80b3205be07a3a100518d4d5a44292838b80e300e8603a201d701d760f2e079783cec0f420c7e0633a3199186e062527be13de07eda3eb7020933f0008e81e1aab488525071703a180eb80f2e079d81e867b5556910a4a0e2e074301d701e5c0f3b03d0cf45aad2225981e8eceb12ad221c600e880ebb079781e880b502f2727a22c012467556910e300ebb079781e840f44087a2793356910b503d1e9d6255a44292838b80e300e8603a201d701d760f2f079d81e840f44095a04ad8257814ee0a7a053d86b359a628730466b2335d0cd8858802c4816281e8e8cab0657019600f388f3643cca16a00ce40cee06a7032fc0cf40d3e021e0bc9c63140ef76ad593b303b842e3dab488e2e03ae03cb80f421a46a3db040142e4355c90822096704b7025bc097004b9070f01c400e740e77075d03af80ecc0ece076b03b5c1034040e05d3027dca242895a04af06b350e58866c432c034f8aae632a22758955e90b100760543003b69970207564d233636a4bc01d59359485f403b02a18096fec9b20a483b6a0802848e6a99a207c0820043e02210221809340e1b070f838bc1c6c072207270393c102e049504fb955540e18895e058b1372d10ae4ba342921552c982c1c4a11745552421e0e3aa5c9b551c9a6205242aa4216a0aa9489aa97f14eb126040712a846d09282c4016240b140e3f438f238e90b90ceb104b3016a008cc86c043612bd050d6c06b9055d037bc0dd431590bb15527438d03a3c0ebc079607ab03d5c1ebc09f7264a22c58a3501cca171e8634675895451173605ce030a818e00e4a0ea603e2027dcaa2a895e058b1372d10ae4e2f864d52861cdd0401424721214a9c688db0237012641c340e76074383a380e9c0ea704fb954041cac895e058b144ee6c4d3ac412cc54eb42c4016281d2c8749421e10c990a4805a8048b236390d9286ca435b01ae81aee0def0382837580e08c61a9a620eaa4292153900e9285a82793513d821e0749aa57827dc08008b8f6758953250968096a04b5812d80e1c0739075b81d900eca076a2a6792bd512bc52441caf058902c502c581d8c87616a028e57aa5e21c641e5607a903d5152f50b12058a058b03d3d0f4cd4050e634d319d7107c607a303e380ea807282a5a934c65d1c16240b140b1603e021ef1a80a1ce218d485242a4ca31fc0e4c075203b501e800f5c0f8704fb952711174549d42c4816281efed4051eef4d3198370e6f44af02c5a60dd513413ee549243b20395d12bc0b169e7354562a45152111cd4895e058b1372d10af3b220e62895e058b1372d10ae50940f494eb12a33a1628162c3aae472f81ca81c2e05a8284a276cd550e86b846bb2ba680d720d770397238380df40a3b08d1841e0a274cacb0d66a39790cd8b07f8d015461470ba25789b968857284a071caa2e8397ca8b854271cb5095ea89f4d3127e2b425110ae4dcb03954b1e82d481c840f540e6b44fb82578162c4d7d442bcf2da758822e812cc542942d481c841d360765079d01ea813ee542b44d5150b90b10058902c503ded0f7287b4421e016a05e4e318a289ea1e0114f41acd4336219601a7d461a9a6207b442d4513d8775b4256849548a8a84b4fa29d623c059a814eb104d5013f0a806895b053b829e814f62bfc2a0d21ea668d41001171e8f672a07a12d012d4070e039c83adc09b8a6f7359b071c2a03216200b12058a03cc01ec91eccd2daa52307989a33057a02c653e6a97793ac41d7e53f3453b014f09a34071c297001d20a7d2858802c4816281eccd3c00f65071c03cc01e900e9053e942c4016240b140f6669be87b2a758cb2a954393b1477342b6ca7088a37053d829d80a7853dd47c394b943e354f690f4052e01e8d0b8f675894f3d173c071903a283d6c0f5c4d3b03b8b34683d854f35a5121ca29d6253c229e021da89e728ebf655983aad14740a3b29db876c830a94a103e4d4911a77452076915348e917ee3bbe14740a3b29d3a172118d48966021e148a90b50061a061b05c9d0f2884811f742fb350a8206b6036f051aa7589423512cc2bd746b5a35b90d7086b606b781ae41b360dc6036801b301c1c074803c8a1e210f6c11a31bc3a13f81df6d3874d23234ed1a7c8cab032c01a680cd82fd321473f3f17e991ffc851d4bb8a488848504b301490a6fa8615a509528902e4231a9a5de534a421e016a0a4548619030d01d480ed407a003d70c574a374536942fa02fdca6ca3bbe0802d24242b5215512a553ac4a6ac86c0436121ad80d720d960364038185a982af20318a1e511e348a8e6e2547d718c5018c51e0c870143822fadc0d6c0d7703ca236580d94b532a5f489aa075f81e600f48508d442b821b810cc2bd746b5a1ad80d800d9b06fb01c04a6502f62185001d20a624530a2997029f9a60684a2029905a7d931414a4a60684a22994a98de98fc14a83c4412280e905312298d214a4a606d31f434d3224a985412880b702f394b4f8bf382e2429f9a606853202510878c1df6969f027f08cf868721a21195606580655034ec19ce1a46a3d9069a469ba32ac0cb00caa069d8339e8f64249d57f80cd64336232ac0cb006720657834fa8f653ac4a5ea876a0755b2ace79cd3ac40f300ee66903a1d140f5d34ee1f0f4b9612b4095b0257029dc14f452e447c381f190a48522a1ecf52df43d003d190a48522a0f31529156dc94911a5b4a8950e39052402d401698a5aa0ebfa45f040045c7a26a857f852cc425a025a80e721c7c09b94eb103a401e900f6c0927466b2335d0cd88cda4655832b80cb006590339033b80cfc0d4e065f819e81a0c0caf067d034f80cec51ec28f8043890d8086c14361236190d6c0d6f035c81ae80d8a0d9606cf81b600db80705036701b481b7606c803720468c8b64050003c4320046f0e04e410f183bed0f228a061bc9900cc89654a1ca4888524294494a0ca45c85f4292152378393148a838e418540f92852429150f6ba94021ce47cf6249e9a62d25742aa01001080285c84635210f00a485094430c818680ea407ae28dd0c574124e8412466b219b1107c0456055d832ac0cb0056a4339032bc0be80bf7020523bbd4a6c84c41f87059650f2888fe234003c69a388bfaa0e9007a402920249da40e8cd6466ba19b157f80cab0657019600ce40cee06a7032fc0cf40caf069f51fea193210f07b74172118d48524021e148a915ac8619030d51ba829208eb4548142529d622bfc029201c70a45e876a0755b2ace255c1e92903d48a50ea4052403a4210f284a41001171eceb10493a335919ae866c4655832b80cb00cbb0339033b81a9c0cbf033d032bc1a7c520f45cf01eb8080a080e269d814909a344032a40c052414a08aa1ca40ed0944777a2fdd52041eda64d41001171ed201425a025a826e534c5a3bc052428f6147c05fca10e2436021b090d6c06b906cb01b2055e42d4c03c431a003c8c2e3d09fc0efb63f2430ea7588215c10cc2bd744dda13791ad684c4289281ad81df6a1bd0360013fa8ed54709157651d7021e51ab9823ac00114dc5a7e080285c8463533ac40c32061a021e0149062ba04124224946e8a3883ee813612b4dc0f2884742340365f827f120047834172118d4d1b5430c81868087805240567a37597ac686ba05470381c318d3ac4a3569db346b5a35d90d6c0d77037401be820f02b3a9d6249e242a2ca288200a17210a920a9a054d81c680e8c075e03cb03d581ebc5185453d014f8359acc9443d2a19b10878058802c4816280cb0432643d423d391a7c05a80567af58d13fc04fe03b923be9348d200613ee4c6443d2a16200b12058a03d423d39a2b8043c04b310c990a4805a80567a37597ac686ba0547027f809fc06c9070381dc91df4891a68b0145910be80c664633a1894186f3de27d6e0790447f93f017ae428e814760790447faf5ca8ac214780ee4d1560f6307b168a9221e817ee09fe1eb1856883b933da07ebe86581a398bf085fc62fdf03300337c0d100d5b289f017110b6241070493a29f911ec34848d8f05b87715043c02924fbe842bcfbfa75881cc81cde0e5624f12215c0b501db3435c235d95d3406b906bb81cb91c1c06fa08d1841e095962cb21b590e5e820022e3d098c098e7f23040142e42259c12dc096f025c012e41c3c0710039d039dc1d740ebe076703b5ca15c0756685b01d811db4b65742fa069191a76869e469f234fd19560cae032c0196419dc067e068701a680cf40d060336033ac1ab60cfb25c9216200b120b160308818401d8e872c68668a180654409662758943700eb2b2b21a5303abda07a0eb659688caf5a1b286b6052d036380e023549123536a704bb014aa7e0d3ac46564503d075b2caf50d6c0d8e06dd01c0412348a1b43103549a758829d80a780a3b051d026d809b0286003aca3ad96544096619590cb44657ab4a6035b03abd0d8004f4422601199110e276e146e0eda5b2ba14880a401a4643acb2a2c75b41d81148c50aa458b4b92824721cb144e009fe0270236a90dac86b6035c836580d841bb925c9216200b12058a023423b1d0ec488af18c90937a758ceb3a758916c6544c1e940f320e3a03db01ed264d426a809f8079927e2a16200b12058a058b0eab91ecc87b2471d01ed80f68071c03a401e94864cd03242fa0691917d40beb0308818401a76869e469f21a8119560cae032c032d819dc0d0e034d0357c19bc067a06830359c0cd80ceb06ad81968a0a88a76029e028ec136c04d803c42276d13ae89660443909d84e3c2598a06a0788681b22a3809fc0efb6139940f40f22d03b435b01c047ba08634463533ac414ae10a3463b2f9dd8faa064a94f70a5f0262b7298d60829f914ae10a342514112a13990e2a548214a8820e29faa0508a3b04b313f7d0a54331e027f029f91df68a5f9f81078844b313ac4a036851e051d01e456fbebf4d054702a1c09fc39e41df74eb127efa2a380a820a87027f03bed9ed439fe03c8ae9fc94f23a9e1d71a295c950010a350f281288821c47d502e222d7c9ff086b606c70366c122c84810b4f811993178044c208b33f958bc41005091cceb106b5836581b4c06de17e9a24dd0d9c844a06b78e29d08cc8d8f024081130822c84125f8f019b9104c0cab0a7da1319cf453ac421c486c046c321ad80d74070503720468c6fbeb4731fafb2138918e0658077da19800cd80cdf03440356c14fc8529235f8152114d41e461c74071c03a44ba1a75c8f478280c9e0829547d9a796c326824733cf09e804f3d42c4016240b140b1627cda11a809320e1a073b03a1c1cf484fc27d493ac49f484fa2428f48c1a758841e11bde86b606c72288a75893da84510a9ed53a8898d40a540976244a87418247231a99d624a8945ad02d6c16bc063c031f039ad1ef687b965128bc9c9ec485460547013f89ece4bab463321ba10dd286b606b7837e81bb44f7c18b027ffc0aa815da0b90860e2758817c060dc18d1348c8610069da1a791a7c8cab0657019601abe0d6706ad9288c7aa631da0a3c484e639a9a46a75882fb80bf2438c4563c3928200b3ac49e948bee02fc841e11bde86f8437d21ad81ade0d7703760377c1aec4f4e422490e3108248ac762b54eb10467215d908acf61e9d624bab437421ad81ad73d0a69af23220802a7275a3d040144b310eea758816a40e9d18ca9e733cde9d620e8e03d54a89838703ade58253cd11cf484fc9e594eb12544a1c841d360f3a0775a13f25fc53ac6789c11a81c340e76074383a380e9d2fe20802848e6758826a89db08498024c838681cec0e8e03a70103010364326678913af509f409fe072b338be6bec17219d62058802c481628162c074c474b21d251cacad2004ff13be50dd08dd646eba1ad80d740d7706f781c141c0e0daf08d18b5957434172118d4ceb102b524180157405d846f7a1be10df286b606b781ae40da20daa03808369c1b6c06d9070701389138c84e408d18261d18ce8c66431001909193e0629032706b5826a53b2d0a4a0e2e074301d701e5c0f3b07a3b3ae50b140b1603cca2fdd56153ac4864cc5b19d8b072003b201ea66ecd3ac40f684ab4038e03d9c0f3007a404fbbe6b824733ac409324e051cf509f797e14eb1071b01d141d1c07aa9a87087a22d8c32682e4231a9175605d605d702fe817f605fe05ff019000c820e47039203a7c0ea00ecf03cf01eb00f820f8f02e882e9c18ee0c7b2745a16200b12058a058b074fd0f7c87ba47b521cd909f404fc0ddc221e83bb427dc9a620f6a65d1339a54eac85f427383353144141ef75660232a9195e8cab032c10dec0d220d4e03360347c0c080ada165b089e57a9a85b260bb07366736221e864d21dda97f08a4704d54c2a8292016a09cb80736592aa10f04eac85f425fc226a8621007be581fa447a6a62215c9cae9f4751054e3183bb22fdc9c6cacc061bd880410d348d36469ba1a7119560cae032c0196419ac066e034701a48197406a9056d018100800acb61804089e50862bd4d441f8108060900927669f894fa71a0460a7194c2f86152c38e3fdcc38e620e31017d414e092714211a81d364e0444d512c983a45381113541f4746552196919560cb6068701a809c368e870753069193ab42e3d0c68ce10430b030b8185e0618031c81f101ed6a3f793f71a462706a3ce9006c9d590f30a2c4451bca8983a303a3c0f2c0f5e98c930c145114dfe26fd23a981ebc0f6b62d88eee823501d180e90c5b10e794df7474781e5a632412399bbe8499074381d251cf4ad200523816a04510a9ed531a8c3054ea2074144fd81cf90a540a5f053f234391a1e86895f2e30f6a6eea3cea6b8d2d99148e45b103da4d40874d01d381eac07c107c3812402160869a4655832a819ac1f470851b16c4775536d10e400722074d01d380ec80766079d81ea41eac07c107c303e1c092010b0434d232ac19ac0d3b180603ba90f8ccb0621474db1424881c95dbd42e3d0c68cd89430a81858185c0c2f030c039380ea20ea6076b01e841ebc07c407c78b9fd0be84d8c47b5a1f250a4805a82511276cd0d70ae9a035c81e311c1c0a3b08d192b2c1e4ec9ea42dc023e932a43bb90f92cb061ed7040045c7b35f512ce04b404b5025ac096c0e1f039c839d81d6f2bea9acc8525071781d081d0e0eba079581e581e74079e03d0135c07ce23b7e60188798469da32ac1e8c8d0e1162228dc14740a3b925b040066a62102408d40e1b039d03a180e8c0e9b074f81d489a9c89aa03aa214909aaa85a80e9107486544a76cd5d3428a7073f26919da841cf1148d35029a944d429a830549071b03a381d7c0f2e03d501eb00f5d2d16514ec03286ec9d0e7beaf9ae0a60053207932edbc3c0d34e49a632d160b10058902c502c581e9e87a643d232aac398c100112b4095b04af029dc14f44d19471b01d141d1c0f2e03d501eb00f5c0405040701cc5215a4326668d81dc58b621e920a484d000f494cff44d5134509a268e869a110e9b9a114d09472781d481d4e1acd4336219601a7c1a461d94b09fa683925e0d66c11a81c360e9f039521d510a480748421e4a22a679a11a81c360e86074d83a7c0ea4073c43952291810ee3df57c71048e4d66a335919ae8cdb4655832b8196c0d4e06b38357899a8871803a203cf80f44049603b821cc1148c09fe043b83d1d359485f403ccaab090b503c3803ce216425d2d33291c8c0e9e03e101f141cd68eeb443b90c998b621ed2550e4b934200a12390a484cb92658a236c08dc0750073d239590e92891645fb827f80b50b5ce1c9e0eef43db22fdc0b502a405886af0e1d94c1005091ccca64221022180e480817024a838e90e2485a898114c98456d8eca5787005f4264d216a099368776439b2c4203df51436544c3da87cd63b9a60e4309f62d88f9ad84fc10050b908549054d02a6c1c6e0746074783cbc1eae0f5a07af9319112b4095e053d029ec359a8732466b232ac0cfc497803b9221dc148c432643d2aa3a417ee3b53559e21ba11bac8dd7435b01ae81aee070503648381c1b5e11a3048da319d2f3a88de061bacc3a5d1b317198be0732421e07a5a5f212fd910f61e9697f089aa052390dd04eac840142e4217d098548a9a054d83d5c1eb40f5f05d501cc90f4a89fe14748166412cc0569437421ba91bac8dd7435b01ae40d740d7706cb01c000e0a06c203648381c1b5e11a3048d2246d09c48c664833a28bc18b68b1a058d819280f50be6f1e9d048e65b4a16a0984687c203e2824ba1be5305d7a864c1b2585a1cd9621007be581fa44682e4231a90c32061a96c32a407d3b040142472104008840886024d01c901c9e0817024a838e90b504c0861bb3b888386227f812cc05900232ac3040d8086c143612406d123686b606b781ae40d880e065e57275664f081c481dde077203bb039e81dd72caa091c8c6a449b01c600e880f2f079f01e88092c0c7a25f08ec9c3b84c3bd348ca20a3acb09aa052381e6517ee087b21ca816a04eac85c845bf8164097542ac2479b2aef9140e4bad03ce22c5c975686e946eb2375d1ade06ba06bb81b101bb40deb037e037f81c0e0daf05b512ee5151e05460633a27190bcc1892080285c843070ece911de85540fff810700af289c6454710c94633ced647892c6fa162f233a86dc073065d2227f812cc0b1a8675320b0f390f4725cccb9f83a481e965b441ca40f940eaa03e403e380f632cc20e5207ca075501f201f1c07b196170729864d040142e4225b80e200e77075d83b3896f24b7b44d501d8186e8072c45230259896fe0eda45fb816a193642c6c1634076259058ec783ab327853ab4215c96d407565778a69191a768d3e43502a9190ec0843c065581960196c4b0e0e59087b0ec1074907b501eda5b143bbc0eec0e7a0775cb3083da4b4583e52149096963b270777a1ed90b500bf703192ba0c0e028704435b035dc1ad60d9603650fd8c5a980f1a43ca2f2d50084215c5626aef143db217d00b50afda08008b8f658592cc1152c054c03b8a13f00f4887b065932215c087807315da488041117c869a4655834bc521062fe965484fc04fd03b990ef0a3ad964d4b1d659292c98764e3b9a0a492a2610ae4b1e077329d590be828e402922cb3a4f0aef1a19221de11edc88571778a69191a768d3e43502a91908780cab032c032d80e708661033601969800c26a813ee3ea5452392c1510f716c60f48f9ae08008b8f44b3812d012d4096b025b0387c0e720e7603ae01d780eca0ecf03b512a9c1d56cac1442b81db1148e09f725650a4f04552886a021c8affd1ad686b8435b01ae41b8c06cc07070911023462010463521a690d388cab032c833580d0406ac06630249d117c84a20252822785e72ac3e655b03ab90c952ae64558480613fc09fb072ba3ab90c68a93c1824887949580171a95690c9a0d348cab066b019e40d5809275fb80c76832121d6914b6c026189c08fa0a2945b11d7f058802c481628162c0ec643b0a3afd1cae887a169890c99148efa3e13544a9f458b03afd1cae843c21932149251152a5d146e0a3a051d81db10eb4875858790ebf91fe01db11d7eca89442b8c09163b0339e0b888b6f1363a2958187419161a76b6ba1a7d4632251101dc41d560711039e03b7c1ddc28e494ef0634466db1b7d196c0a663ebb06424312b01d834e2487e1c4d297912bc0a77029f06b351cb48cd664c4032ac0edc869a06a70357c94be858802c4816280ee88ee762f0b28a10be83b755e4946df9e18b09fa528027dc4020a8a7149e09da00d348cab066b01ab01acc1abc5e40817d15b1416200b12058a058b01dd11dce8e5a58bb027dc945085461dbab28dd931045e143b7241e10a3806f9437d23b790d720d770366035d96a6526208bc2876e42fa041e10a5406f9437d2eb010d720d77052f81b301aec2d4c1dbd3d6317f28b4dd79041c0562e8381e0b62c1fa171e8634427e12789173605ce030b030b8185e0618031c81c940ea205c905cb927ed0b10058902c502c581eec8e6e42d40c5d89310096603c6228ec4d12867e434021a0519560659065b034681a5e068c0697261282d4127a45cfe85f416d18b5889310078c64f5299350b70096602e3299511cdc869c52a2a77a931c2689853d86b3519acc988065581e310cfc9a26924727725874691a0c688a7e4507230e9d92d27210e1c0739075b8f9f80b50498803ac228ec0a54201058ea81a691a6c8a7e4655832b819ac06ac035849a2a49a0121408008b8f64bb126810e3207450202820380b9405cc02d4126201e1c852a04bb0fa70935c895b04af040111956065c0339010c026f480410d34aeba13b88c754195604dc4613af2d414fc867102780996831a2f249d92c752092f0497f24c692665512c49889317499324ca126559310389e359aec9e512aeca20a5409761db9a100110fc044013ad0cee64be8cef82002235808d8ed4a579eae9a083c237bd0df286b6035c836380d98af520cfc8cfe4655832b81a7606ac06a79d4183362c1fcd65410010c68852605270293c0a50071603a103cac0b50494b44ad025781cbeae980b7121e15179e097624ac269191a768cab065d833b80cfc09d744eb2c6fd0c08458e171ebe700899a1e690c040b1b18bb02e7d12368d3b446f032ac0cfcc6fe45888d0e4687a1a2519560cae032c834ec19de06a90d230c03176dc0c27483110c3c0f348e5f48d822c6c5e4e09661da11321853d828e8147649252494124ac764e878e58790785944a81c555d4a389e1cfc8740544b2ea587872c3c878fc10010b10058902c502c5891a6880f0204021f810fe04400248838ed1c2e8e3e62f0a17d020f08def437ca1be95a6e86b6035c835dc0a8c04fe06c701b301aec0e266480228ec512a3f631c4f48f7453d0a2547ec62d4c0713a1c5512ec04c5274106346476234ed0d3c8d3e4655832b80cb00cee033d0356e2b8418d1348c48de429d0299891c08c070301031d94d8e8d5a4921bf6784ed244c6364c2e3d7e3c0b9f5fb2a33b919de8cab065701ab01a1e0d4f8ddd47292465a1e691cbec5e11e6f0ad642b522a9deccd216090f40485916148b457f18fd7d0cb0066c03430356e3634d1cc5fc647350d230fd7d0cb0066003360337c0d0c068806ad91b1814fc8a570493a8796364521d890fe07344733a395c0e620e5b642ca16a0579e0a3b0295025d8912a0e5e4535098245df611a32443a91111b2c86b6037401c040ad4961e7b334891053f26939b45c45d8d23414c491128bea05f5869194d8e8d3b524a3c92998f10c7e44049824123484811dd422ae80c5404d07755468c0c69487c62f0921ec77f41df909fc791614f40a7b243b11cb243ad1f1c39541001359a8cd643362336919560658032c832ec0ce40cee033f032bc19f4067604e39217912ec23d944eb21844111e840565614859642d317845ed41e265ed41e2a5ed41cba8e5847cb242681ca80e624851453d480182d40af3c8fb81cba0a3cd35e08008b8f431a32035095c051e240a21528152c054c03a281014101c05ca03d323d3d905c853a02990299874220c76460386b0519ac8cab065d833b81a9c061244479beea41611e0853f418d10a52052a052b83c39902e092748022335d19b68cab0657032d81a9c0cbf033d0357818ec860a1ef7a273c309418d18f02860a8ed534d7448f0100169ae88d6046b8101a37fd1f1c8ffc07a602d40af3c0f128a3b02950cc7890020a7e5f5bc7d8853b86b3582f51b7e08008b8f63f0a256812b60a77053d029ec170c1acd466b2335d0cd88cab0657019600ce40cee069583538197e067a069f0eba88fc847ae173f060804c70ecec27a517841e9e05a815e781e291476052a19370eb0114cd1b4a151c0a8f21c5070547072383d0d6c06b906bb8366c0d700d9a0ddcc6e985f502fac8f2cc7c5474bb17843a542e3d0c68c7bb03d302e7d0b502bcf069da34f98f181e2608008b8f63d5a2568170c1acd466b219b1195606580695834f8348c854a02a6016a18efd1784171e8f4f05cfa16a0579e0966069da34fd62ec078a46558196412368a3b0295025d864dc067e067d823790eb42e3d0c68872a0398816a0579e0b9f4397234ed1a7c8a3b0295032ac0cb00d0e06af819b01ab63c920d66bd75991d8d0e8247212888ed886c04360a1ad81ade0d96036706ee4126ea1e5047b0c8e908940cab066781a687ec285c4446f2fce831a31d9818ec8d5a465701a6191c431a90c940b7623a9236591b3486b606bb81c041c1e11a30321218800c6088f6059b218940d328c9b432c06b48200a12393772093742250119908ac323a4655834ac0d340d5602e22187816be0594446f012858e7a8d9b42aa1ff08250a1b391b3c8d6f035d01ba40ddc3d920ad10d3b469f21a8119560658065b0333c0cd8065a5f770761472bb178476341001171e85f405f7041e11bde86f9437d21ad80d720d770360036380d980d76235ba12d012d4096b075b81d851cae8ec6569ba6ee409fc0eae6384813711474075a42d42d4c831a219c919cc8cab0657019e40d580cef14820fa4863b4fd85199e86684334a32ac195c0658065f034ec0d5806b0034401aa0114c46ee429d0ea7debe42e3d0c688a7e5f8f0295dd0141005091c84a202dc024dd0b88844a05af811998d80ec6e0c688cd6466ba19b119b68cab065701960196c0d4e06b3834f81abcea820c688976218f8cebc18ec8c0702d8830e846bc3a980c2508f6235c094f9e57018d1820e05c4464d0253829a411597b2c18d114ae0c764493a2dd808f4365c5878b6448242816a048883f63048d2246d5a980478046f09bb88d308745079581cc51e9e8f0e478fac6280ef8852a04bb0297c098a04dc43392339d19560658066b01a20359a29fa0c68c66d0397239790e540e5f2340014a812ec431f198f0908d0a6246844655833a80d580c765b53af549e49419700ce4067e2188af1f853b829e8170c1acd466b2335d0cd88cab0657019600cb80672033f034581a560d06069f0bc7d856d0aba080096e20833a13f88cc0846c03a0239ed1cfc852a052f813147ab2c6fe8c8646504655833580d5806346325a14a812ec3763198f029f9820e05c4464d0f57863b419700ce4067e1b2d319240f08b9fe0ef3052a218f825d809b8b3c4215b077a853b86b3519ac866c466d232ac0cb006590339033b80cfc0caf067d019d88b6407845a908779831a216a816ac063a039003a680ec807a907c303ba909f845ea42fa041e11bde86f9437d21ad80d720d770360036380e0206cc06bb016a048883f63048d2246d5a980f16423c023784ddc07926191039a98bee85880833a13f80a540976077fa297c098a04dc43392339919560cae033e01a0819fc3c985e4b230dc0c4abbd6170e869a469b234dd19560cae032c032a819d4067c0677833f819cf16ca8ba443220735317410b10058902c503de90f70840142d4025987f1ebf8e57938c5d87674844a03742246908e40466435b0109920c428ec5ed43c5a8b8a8a7a053d816a0579e0f1645c3a1a6919560d3b0d233763885821a691a6c8d374655832b80cb00caa0675019f01a760cef067f0339c348c05a815e783c591476052a6561063444d50291c17ee43a42286a2b6c8b1285aa05ab02d5c0f5245a304fbc59e82c401624162c0f7a5f478e6a85c3a34d90d388cae032c8345c0d2c0cc603549164912bc2a391cd50b8f42d40f944794431df47352f2540aa4a75e437d0400431a314708a9c84fa02a3027f813f6456e443f021fc0880049103928385d1c4c895e1da6219850cc48cab0657019e40d580cef10f40c6c863b4f0148a3e895e02d402e3d0c68848522aea30b8185e075102e482e5c5cfe85f653268948c6a3c1001171ec4d5425a025ac0e720b9605cd03ab9527820105824834dd60d08658600b221b22a3a12440e4a0e1744af027e9dbcc2e3d13ee3c05228fa25788a74875102e482e5c5cfe85f646a3ab56035241001171e85a822978f561152c054c03a281014101c0485522d0b8f439c82e5817343e5115e781d6140208d37432c01a900bec31cb1e5a91445795a1d6a1cdc0e570398bd5882c401624162c450f228b027de28a4385d7d1e38fa780a45115f47c3cb876303d3defac39b97d1e3dfa898484fa04ff027ec8998450542c502c58733d13f912bc0e6e072b81cc41c2e0e5f7ab144e84200218d110fc087f0220012440e4a0e3b470ba389908bc86040330a198919560cae033c81ab019de21e80e1309da85c7a18d1780a44dd45cd81858185c0c2f03a881724172eb67a08008b8f4242913550968096b039c911d83b0c1001171ebd58454b015300e8a040504070a458398c18d10b5405ac03dc239a90b14095e030201118431642c288b8858804fb816a05ae644701f288246912368478046f1129112bc44ae431a22d5816ae07b861f88c82c7bd512a0780a44aa439ca9f89e20a1d154fc438ed1c2e8b1a19058e3e820031251101e0408043f021fc088204910249038ed875685b0058d02e394328c4251c7d0634624222d5816ae076403d481ee12160c3f1034d23de91956251d4c5f234bc0c030df6780a447f03d301d280ec2f2da08008b8f623a0f5610968096b039c911011634293c1d968e57820022e3d0a94054c875b0b8f431a21858185e0638031c81c940ea20f765f288246d11bc05b00593a34ad0d2c8cab0657033581a6c873e88b08926038b027ddf38d100c881e441622119109c3c8a09f72220110a58858840045c7a9475180c44461eac22a58152e90b20800887f02208385d7698a71a48c90b8f431a22e5817340ec643b0ab3bd4a3a869a469ba1a71180c0cab032c019640d5806a40354831d90becbd0e0f4c0e3b03a53cb687a7838f9eac416240b143dbe16dc05594e210b8f431a22e6c0c2c0c2e061781c940ea205c905cb83df90b1209f75b3d095a04af014f8879244104f228e6e8f22c3cb831a216a816ac05ac03b203e181ef487b842c490ff512bc1e451cd5063461f122d5816ae07b842c543f182e2a34d90d388cae032c81a480d5209f7030204189596c3d4d5f6b040142d40f9444a982d730735224691236895e023c099510c4a12011135043e84e342e3d0c68c3d14617030bc0e4a075107bb216280b503e5112a6039b90b60095e05c7299352e5d0f1d12b4095e029f10f244a980731072bbdf5944a8790c70bc16a05ae609f721e12c4221d5c1001171eab71048da953011bc43b31efaa12d012d6073903b0a395d0b14293c765b040045c7a15280a9807a642c50f2f00b602c9a0800887e043f838ed1c2e858a1da4845e8247231a90b520b5a02d702d780e420e9b03b283ce80f5407c40497018f00b510dfe4ed0275661c03e4d82e42f61d0bb08456037c235bddb2417210c1c31800bb10634434d2fcfd1956053a052b834ec0d580d66754109fa7895435704fbc37c93caa27982c843799eaa0897113a50d801cd68b1686e92b3d21b72ae3a1b710dbc514e27565dbea7d89e24a01082d802e39618e869a469b2f50c19560cae034701a487aa80ada1ea68fa0d13cc27f812cc433a42c402c6816360f7b43dca1811223c256812b6095e053b829e80a7c1acd4735a335919ae866c466da27f819560cae032c032d81a9c0d67069f035788658433a42c402c6816360f7b43dcaf0e104d410050b90908a084f810491ad686b606d501ba062c6904e4271215a917ceebf659ca858a1d94af0e01ef68b1a62f30f8e86490bc70c0b3ea503e3431084af02c584de217161a768d3e469fa1a8119560658032c832d80ce40cee033f033ac19f6065a656142b609b90f46861b0b165f553aea173f076c03d801f240ea8072803d881f200f940eaa03bc213f0853e895a02570257814ee0a7a053d86b350e708cd6466ba19b119b48cdb4655832b80cb00659065b019c819dc067e06a70359c195e0cfa069f019d81abc221a1d9481ef11edc8b1b216f0ccac3e050b716560c3960800840145c7a172118d48b7f215403ca9656035211a00a3c1d0990098f027f01160263a8b9f42052b4dc5fca06c042ec820980d6c05d8420921b681bbc06f6055d018307ede88fe1fb6ad9dd7d7806510b7d040045c7a1358084204c8021822e7d0828f0ae665484dc529b014140a083f621657417b05c7a18d180f40f075d2b0eba818ecbae5173f4165451b829d80a780a3b1379a3c6d84e4a21a47b7226d809b00d3b434f234f919560cae032c033b80d34067a03360356c850a07bc42c53f89a14101f010b12ed0e162e292e458b018440c20073844b3105ec80f409db4783a221c09e8844c023330438493d059915b63b2a039c225984eac858802c481f011edcbf4d20bd810010c68c18720cb901e81e0ec17d45af8170083e80c764356235691ab68d5e4655832b80cb00cb60339033b81a2c0d4e06ab033780cf40caf066d8249d0944410e0813a2a1c847c844c1f8d90459129ebf16423e244f820021239171e85c842332221c0892044a0b4fafcc8126eb178041f02aec35aa061e1363a36591b2e86cc420521849179e098e035b035bc0d72097705ff813d10da20dba037401bb00d7c06f904dd2251810ac85d85f4703e69154e0fb74575a3e7d0ad090a102f083e6d143687d443ef214541ffc07e147fd03f1d0ff407e647f703f3d0fd28fd647ed21fb91fbe87f147f32e5941fd687d247f7a2c19cb9c19280c1441ad4655835380c24860220f32335d0cd88cae032c0359c1a7ce95a16fe0927425110438838a869e4350232b8196c0cde06b38196819368625208921ad81b1c0d9b208b0bf4d08cc8d974224811282d3e8d6f18bc02aec1b7c0dee051b216f809a4ed92091c8b8f45bf8e959173e86b446b522f3c131c0626032c019641a8c0cf702f7213d10ab0044c023321128126e8d9746b7837b9ebec2e3d19540cd60337034ec1acc09275d2b2326d0944410e06a7a1898195c411245cfa33bc0d6c3f3246c70221c822c119a171e8634434d21a717e7e0cab032c83c1d1a7606ac06b301aa47f2e8c76430302dbdd29c16c4180e417d434e2fcfc0cb20f0743548fe5d0c0c184a0b8885b882e7055c7ed90cd64336232ac0cb00d3e06a70357dd4fc249d43ca8cd643362301c1956065806a70357c1a7c06125d4f81819fcc4d9bc3de4fed882c207bc42c53f8aa0ae81ce1162c26f10b8d08ba20ab81f010b122a46110d2756831a215e80b184108510d23db91a76869e469f21a8119560cae032c032d81a1c069a066f0359c0cd80d5b032d0171112cc05b120838249d18ec8a7e4251019280a540f1b42e422dfc548c8610064dafea861ca0c4e07952fd34821c318a0783b04490d6c0d8e06cd8bf4d1b2e8d6f06ef837b80b7c41160233211240894169f58bc02aec7edabb6a42f8bb6482260e858129e8478122d048e46cb024dd11ccebee0d8086c1435b035bc1b2c06ce5fa741061edd3b260c6906344242825987f5440854225102e10a740a57029503c6d61ca08e6206f0ff2c18ec85c446ad2356d1abc8b5f065701960196c18bc466f032bc19b60d9b436721ad81ade06c106c78c62808cc89164783a115808f0ec62171e864a20608c62808cc8f07422601828741e3f1e0493b032d19560d4e030921808139e0b9f48cc09e78200219b80cf2094f427a211e0084a09164a7da2099f8b431a90d8086c1435b035bc0e0a06ce032122d9cc5e5029014fc8d0e4344a1a29663c3fbf465581964196c0f1b469d835980d520d3a04730e9580b888f0745afc088831a301fc7f9605c445af816c418ec86ac46ada1ab91abc8cab032c01964196c06720677019f8195e0cfa033b0336c65600927478da14c811cc0f074c5e213f85e8ac6be0c68bffc4325031ac80ca40734298829981e548f07451f813f808b031af5eb18b4dc6cd83f5d4d75048e453f234390d128cab032c833581a760d6603548e9581e0e84fe1b3131af8247214e80a540f1b5872900c87ac62d3717f28409d6cd806c04360a1b091b0c84e4035b035bc0d7206ba06cb0367c0db406dc036f01c000e0a06bc036401b90126ebf634251022bc124e8cd6466ba19b1741e0cab0657019601e0e86720683033e87e6234a6428003ca90988ccaa091c8b8f45bf8150409fc0f075f5b81828741e0f2a4493a1288126e8d974366235bc0d720dbe06f701ae00b7c400b4655834ec1acc0c9b5d2b218940c4c06a845cfa196009780ce7026e2c4d10988082618bc0a368200a19700ce40d4e1cf42d1b0098804c6026f210c1104c041258bc02aec08acedaa0800848e45c7a18d17f963fbf02e2216c418ec86ac46ad2356d1abc8cab065701960196c06720350835381a36069806ab832bc1a7c0cdb0493a1288126e8d96435b01b0063140f0742990fadc14fcb9e85a3601318131c04de420522e7d769e0c4f0301016690b22fa420c68869a434e234e919560659065b034ec0d5806a903450fe7c63b418d11a1c868a4655832d80d580d3a063b216c42e2416e07f18858802c481628162c07c043de23db90e70bf9004b33fa882ae0fd81fc04249d43ca8cd64336232ac0cb00d0e06a7034f814ae0c07053f2184914bc06061d4c03c1d09fc045818d7ad9b00d8084e45ec92ce6173f1ae14435314202b524181eccc9d595874886a618ea21a45f502fac1a768d3e4655819600d34066c765907384242825980b4a3f6c1f7b23ca90aa83f0c5f71a151409fc04820783ac49d0be8fade113c87a208b404d160c104565e85096602d2824187dec85547dc7060804c709e6825e01808276414855794f5685c7c12b848742a99faf432bd7d5c2d1df5b41b010d828d86435b035bc0d740d9606cf81b680db806de038001c140d7806e402723f3182a082a18204e86c04360a36190d6c0d6f035d036581b3e0705036701b91bc3c18d10d348d36434e232ac195c0659069d81ab01acc06b003548f789ef8412f0e8c410050b908c6a4535040f113d689ef440b011240aa804d0060d04e300bb0864258950fc640ad085813755098e030405d81cf4422bc08ac5a7e18d48c8f032305488200a36390d9086b6035c835ac0d84311b08250456024096598200a172118d4902757f28c6ed0d808412451f81ad8157e0456024101bc41bce0700183022c785e6485a145f30327862d410054e12b08f4374237590a8a06b6035d099fc63108d6b03648fb495e5a246e4d7488af022b05a7c61649b0a080285c85f6481049157604561f66a1ad81af60def1f692151464b0bd631f3702b3d0bc41762123486c9435d037587d8a15aa0d800d8e0813a151448d435ad5fca86b602a293c28200a1721159e85e202aa0176108248bdf022b16598200a17211ad60d7b06f7af37993739fe8200a12394e1286e84374a1ba97ac686b606b781ae40a8c05410543835ac1b2c06ce0361325684d503aa813ee0f6e43e4be8c82e4231a917f4ed7a56fcf56208008b8f42a481528152e054c03d601eb8080a080e7d23060a609b05f4646f0551453109fe7ba50400420b055283b601ec01e8c07c6039401ec40f9007ca05233df5831a233580d580d660fae29c384af029e8359a8cd64655832ec19dca5060c688c764d6a8299819368b7621470796780b060422673016488f05c845ef82f7842b4f98910ae07481f328f991162c861612bc8616550eac0a50bd3e3944af02c580e90275642fa3e528655832b80cb20d3b0356035980d6006a91e4907d71456cf53d59fc911156e286cc48c224199e9808041514e2b3d034d234d919560cae065f033580cdc0d2f035281ab01acc06b00493af16179208a57639d0e6644ff0f8bd0b14060403a40a7e076fa366f5ea1bd499f16a162542f4f8a01edc8efb43d92ede07b34f8911edc87b258370f669f10a1ec90b183d9a7c10063447b721ec91ecc874804b30c0707bb22fe508712bf9c59a2078843c8a14706e7a9acd466b2336d19560cb606af83578792431da14cc060a03d923d990e90301c1eec8bf945fce2cd103c421e4516de052a028e031387b108c9b5eaa9acd9eac216200b12058a058b3dea9d4f8c7682002182843d0b04d442388a69eefa2fdc21d8afa6037ca1ae40d983de10e710a6674ad09fe0ddcbb0f9ee7227f810f43dcf5ee90a9d43e0436a90dac86b6035c835ac1b2c06c2791904015eba05c88d608a7e953a87bc8733a1cd110f63d891ec981ce1080285a815b88ece97b6e8aba055d8f61c15ac86e846eba1ad81aee0d6b06d3036bc639e104a080285c842b521ba10dd28dd646eba1ad81ade06ba06bb837bc0e0a06d203648381c1b5e11a3048d2319d18ccbd9e42e80179855d8f646080285c842ec22f985a9613860b908aba055d817617b0e173f1bdf2bbf0e7105820aed3d8702b421ba11bae86b606bb836981b5e69127b00f61616deca860802bd7f0b913d8242a30be4922241ce10b50f2b661e41ce20aa80aa7230305be76c906344667a19a519560658035601a20606031da60382fe516a28f5b509c485540553922a8200a172160382fe516a2827197ac60568455d02aed0c441ba95a2486b9025901b098c9430e87924850857e186b185df8552889785119e068f1047aa2f3ca7620335e44b8899e14ccedc2429219e2618ebd0b1ea189dc5ea5c2e3d0bb4f4c67a928c1e603d0b8f565b03099488e272f45dbbb8685c7a18d118d605b206030877c171cacb6122381a691a6c8cab065701a381a760692056d02e7d176e15ca171ea77102d8046093de8069a469b232ac195c0cd60697834ec0d58069603580f47511be3c5b1820a2798200218d10814bd10063b22dbc171e88f713ca82e7d0bb40bb71216bb8685c7a3018596c0b9f452bbb7b82002235811ae08da11e9018d1512c075455e78adc40b600e7e45c72f2f00d34b1df4593a32ac153c0c3a069781ab044f28c7645b7a79582002f2d911ac08d7046d0201c080c091e03a528f48512c3b6c42428f2880e548754431a2af3c56e20e7e5868216c476923cd0434d2f30419560e9743560f2b418ec874045b78313932a47fbc525c8e97435623569795a0cab065701d010cb80d0e065f810c4117cb1b008a90634434d2f281195605b943b50d2b434b232ac195c06ac069b292e9e48a756834d234e919560cb6066b01a2848468530124f30da131a8bbec123491a302408f2950a82eebe5f2404e242672f9c84ff025998e642e3d0d34a42d4655830780bb4068e02b621728507ac34428441470513c1001082c082f117f05b176e33c7f79170634463b2182414ceb30a3772c6ce4020a8a7034d2edf452780cab15e7233580d580d66159e8a7d94e5c1001171ea7710f7a0f1284020a8a7034d234d919560cae065f033580cdc0d2f035281ab01acc069603580249d0b7008f61e2c29e5444f285da1216a16c443c4bc5b429e014e811be2d3e4ca0894f85c7a2edc176c2cae171e85b8047b09e5444f285da1801aa2b40c688c17432603258129ea762114f30f44021069a434e232ac0cb20cd606630249d113e884612b4095b04af029dc14f4087b1e0baf0a853ee249e0c68a48c460f0301843588c7642dca99582d802e1d43ca8b6e06030b2d90e7430ec28441ca913fc3c2503a52a2758e6410050ea8a8961860895302370091a474ba940509c486010214089e5179e47363596872a44ff0f0380e94875452a603a5d0c08940644361d520be80bf703aa09d5912bc3b29039c2b4c43de418d10a4a052605270293c0a500e2f075b83ae81e56079e079f81e80123e3bd9072fa27f877dcafa403cc221e8148c09665f350a4617b983d1977ca895a161a81e610b5011645f270798443d0ecb80f1caf6e053f21a29196c0d3a02e322db84a983cde12bc0b1605230ef5110f61e620f30af6f07a32ef1d13f60ef65de427fbd08a00c16034d2447c4f3cef0c79bc16a056e23b9715e7878582d40af3c56e207855dcba2a380a8209fb077b2ee884846078e531a8246909023baf03cd216c0088c060432bd0b171dd422ae80c5404ce02b525cf9227410052a562f9c4209236590aa85cfe1a1c8d0f4344a32ac195c0659069d833bc0d523b4e54af91b79d970c3040f1c891a428e011e014fc8d0e465581a080a228a26426222a6838d01d18493c38bc0e449d5a402085b0034d234d919560cae034701a4815b415ca1a9cbb724ee305b14efb095e1da4bb4c980e0b5145fcac2fe13fc04fe1db71acd402124bb359b0c3a60fd0b6f193730da45550400420ab4298f210eb55db0c1af81b1e06d0042b02459095898de0c1c0ddf06fdacc186a70309d525a9d220b908c6a45d58174418f6c38e0d588d5e4655832d80d340cdb48910bf70ad30e7e429531bf851daf13969c0400830a2bda4613c100110fc087f08bd06614663232ac0cb206ac034e292e9453a21a85c7a13f81dec962605cfa1808097844ce634426ee0802891b4ffe236390d928554035b01ae81ad60dd6020922aec2b54be7876fc18111fec2e395f62171a162c9d5a76486b3653f01d48402105b114e08c76866b219b119b68cab032c032d81a9c0d3e06af35a98247211993178b44e0800840146b581049104c040a4493a16e1834c32b86b3c1005091cad30087623dbd1bde86f9437d21ad80d720d77036001b301aec04684234a1158115e46f2080291960b910d961d7b0245908f0048175e50d8f46b781b385fa6249e0800840146b581049104c040a4493a8795834c12f00c0404dc4309213b84ebc1820180e184a75ae843e070d838bc0e440e3a42d409d59162c070c44b30b9218404c3c8757ceb4e195606ac525d079807b381d200e383abf445d09d590b10058902c503d990f64b7df454701504150e09fe07732e790755a29fa755ceae212cc3aae03cc03d9c0e90071c07332c3d840181adc53a1a29f90d509f47032c01a1051f42c58733418d11a1c8d0f4344a32ac195c0659069d81ab01acc06b003548ea7c74ac31da69202e3e0a7405321d0a216c4180e18c075210b8f4304013c013be0b9f425e0275d273c13720ce4069a06a70357c0b8886124322a16d809e00c37026e212e8143e8dba435b01c140e14e48611cc047418bc0e85874ce853a02990e8510b620c070c5fa32ac19dc069a06a7017110c2485b604ef89bf913b486b6044381b0023342e3d0c68ba384655833581a7606ac06b30e94014fc8d0f4344a32b80cb206b003548d245171e8b6f03050326d0c24862621af048e45c7a17210c688a5710f28249d18ec84a203050326d4c6e89374312818981b2e86cc45cfa35bc0d7205d906df01be45e041762091c85c8468701a681a9c39e8453f21310131c0a5710f28e83c0b88892745af812884c6e893746cb2365d0d988d9a435b035bc0d720d77038401af80df20e0f1caa821594d8e85606ce104560457a637831a229980a647fa21abc8cb6413d0b8f431a233590cd88cdb465581960196c0d4e1cf4234f81abc098e063b22e7d0c1406020c250634452f813146a4239e84655819e40cf8068203560cd9d0a00332a4673a19600d100a7e452b8249d18ec8946030504f48339034381a9c354b09b90a76029e028ec1474078843c8ae4611b2c8d974366236690d6c0d6f035c835dc0d800d8e06fb01c040e100dbe035c01be41c1e04015c972221c0894044918bc01049122c883e046f09e09729e8cab0339033b80d340d4e06ab0e0490800840145c7a17210c688c6a42dc0171116be05b11caa831d91ab48d5b4657019600cf40caf069f0102912ee09db45ff8307c0c040b9f430f02f3c131c05d8427a226e90c440946020b019240fa88f9a432123ff81f6e862907fd028d90a34863043fd010a80a1405e207f703e6d1f3e87de43f0a3f1d0fcc8fcf43f4a3f591fb487ee47efa1fc51fcc8feb47f7ae5940fa4865007d3a1ff01fec87f803ff21fd81ffe07f407d521fc817b607f003e823f79c91c2e3d1fd40fe743f901fd90fe007f847ef03fdd1fb607fe43f603ffc0fd40faa45ed87d08635219280c14064243092188178dc1001171e863446352183819540cd6069d81ab01acc040a4493a25dc0b703933063b219280c140c9b4321218940c4c0620051b22e7d0c6084d202ec85fc82d88301c0b8889db48cc8d368200a1199089804560457898dc082489164413011e07234e34a1fb607ec0fd50c6a46430301c0c848612431481818329410010b70e3a270f688e602250e3f10d6c29345c8182d7c124e8cd6465581a681a9c0d5f02e228795180e06124322a18200c389c620d800d8e06cd81199122c844c023c38aa86b5836980dbc0def0382810010802b8a7423c01204082488261c69216e071ae86ce46b781b0408cc844c04a7a19b919bc86704655832b80cb20cbb0339033b80cac069e06ad033dc111e040a426338af82002bf4d7154869a42289edf820022e3d0b908927466b2335d0cd88cdb4655832b80cb00cb6065d819c819dc0cbf033d032bc1a7c0d5e044781029098c38af42260c68808cc89ba4360a12e809780d6f05cfa1af0179e40a60c68b1a7027a218285e9a31da5fa685b8129c869a8200a172118d4860e048b2363d0d9086ca46b781ae41aee06ce06ed01bf00d8407040250a119916be0b67022b01909082486290413028d9134c85d002f882f7c0c0a270d57b9216d8160e0c3702e222bb91a6c854e0657019940d2c04711657048e449ba1288115e08ff0200ae1990e0a8e0e435b01ae40d800d8e035c01199122c88870224823780824883e7025063446352e1251ad68d6e435b035bc0e1006d00256216d816f40642464301880124e8cd6466da32ac196c069a06a7035780b888c7645af818280c928bff0c25040142e4231a97038091646c72363d0d9086ca435b035bc0d720d77165e21b481b760709036101c100b6c0b7a02332190908920620020921439143e883e0850826190c6085e40312814540c92b06045af815600b88869a4655819981a5e047e16750401446f011d00824883e1bfba1ad80d80046644438249d08008b8f466b2335d0cd88cdb4655832b80cb00cb6065b819c819dc0cbf033d032bc1a7c0d5e045301029634e097704dd21065131c0551173f0634463521b78597885b605bd01909190c0927466ba336d195c0cb6065f819e81ace0d5e0453031d90c1404f4464da13100c4a28da5fca2d3716a2843890d8086c14361236190d6c0d6f035c81ae80d8a0d9606cf836980db006da036e01c140d8806ce0369036ec1bb406c80372013902346372345a7816986f64b7b703c4228ec0a380ee643c8a9065668cde1c0f228a3a0773290658e84123918d4b73d07732ddd9140e378703c8a28186f2609374251022bc6f2e8529053f829680c848b7a02562994c08f03665077da297c098a336914fd0548452f029b86abc3bee0802848e42e42125011cc052c048b214391434848442f3020584c34123918d4b77d049ba23980894052c0c5e2152116ceb52a18d488af047f829ac0958854845bd2d3f824721e210a04052a1b89025d8675e0791598f029f914bc05485bb18dd80126eb74a447f8112411de245a0d348d36598d8d378200a12390c688c6a453f824ec14b609164321212040c9406290209231d9104c05b106038c4d00b88861242db01819386c1005091c8c6a449ba23fc14d6275b448b2152111de8c8f0324020e82bcc90642f3a84e2545a0b34409882d5a077da1e450f108a5f1211a34390d148cab065b033580d0406ac069d0249d0c6888fa02dc0289d529817120802aaf216a6024691236878843c8a14706e2e0ee6520c843e8bcec26a85a982af203c8adb503c4414406cde36fc1b85adc211efe85894ead0f6642c4888358c8cdacc0b50275642c4016241edeaf270234ac6480b5031690224b16f82bd0db501eee07b2458d0c9b86d16877e452f011606d66040142e4211a10d8086c2435b01ae41b4c06d8036d037bc0e00070503750381809c809eb44f7a41e0234636654268810a81834302f02ec2316c0ad085e50c61058c1b5a21ed96cd804e404bb0c9b86d168f06452f011606cdc86c0435b01b6813d684c4026e26a0c0ce48ce64655832b819d406ac0677b6a786558196019dc0d0e06758356db53cda8510ae2f1f43392339919ce8cab06570196019d406ac067781a200c68897619370908d138e053160952d37087121b010d8286c246c321ad81ade06b9035d036980db006da038281b100d9006e408d1813906d120548452f014a8663c908e14fe31c00200a31a964dc0efb50de8d99513deacc4440b0306808500642448d2245914b60b4f11df0b8f42e421310099004f845cfa18300bb217620b14c31e204eb28f600106d8436ca1ad80d7206c0035c091b4813cb31113de860c134f0927436021288a45c3c3c1e342f200f130530023d094f84dda137912ecbc5a080285c84208825b812de04b8025c81ce81d740ebe03b301da01dac0ed7040d01038174c363642d407608200218d1137684de4487a333d19560caa033701ab018ec8a6704a7a25dd2bc4d2e0696a3622451b829ec14760a3a03aca3ad96562072c59510cac865a232bd435b036380e02091a558335499b100cd48396412391174350b02920d6186b1e0ec75add0ca886bfe849413ab21d810b14076242250c6494d8486c04361224ec0d6c06b919d321b140d9006ea070302a181234acd40633228b82424d75c6548848e42c60cb780ec0b4a6194403abd6bc68a5e1af80d70862c6b4bf08d10a0719688286d1d6c862002628cb8d0d6c0d8e1aaea24690ce4847866d133655aafad5f1143486b608d1a1b001b1c0e0f448d235dc1b34419e0a520544053f81d814eac8b1a02c50b4480ec4a74419b2a281c14b435c4435b036380e02091b450b8c67995e8cde875b41b050d848d6f035c81b100d90091b42c808ef853b829e8359a8cd643362336919560658032c819c819dc067e06a7032bc19f406761acb35a782c50c9ad0dd46b296560058803aca1d81087832de1a5303abd6a420eb659688d5150a880a1b50f7818b828cc41886560076243aca1d81089408e64d85058913ab26b3519ac866c466da32ac0cb00cb6618d0a8e02a082a1c09fc0eaf5abe03b1d0b120c1610dd27569abb81d890b141acb44adb0c782c60d4806a8a32a203b02ca206abe86b606c7036e80e0231635aaea246914368a070339211e00c400cab1aa483ad914be04c566cf340a091d3521124f0d8e06dd01c0462c6891a450da281c08f006201aa483ad914be04c519b3a137119560d0e06a7029f914aed1b2091c8c6a5932023fd237c29dc14f41acd466b2335d0cd88cda4d65232ac195c0658032c817080ce40cee033f01a60195e0cfa033b01d816560043c1a9083ad9657a86b606c701ba00e02091a42b52319908f0055803128b3a8262b4019a86a29e8359a8cd643362336919560658032c819c819dc067e0657833e80cec07605958010f065641d66654433e30ec104ae13ab216200b12058a03b023b1d0ec4b501427f34d886352d2f45f8434731a73a11285faa34d70757ac0010d8086c2435b01ae40db4070507030ca7123460c67452f029bc14fc86424295018803accd35c696234e24757a1ad9a14436fc1b8c07011a6a815212346870646b7836d865380eaf57e10d1cda53c31a90a5205440633a323865362fc21a398d2a9694608570757a26ed09bcb29c44bb812f01b6c957606b783ad90e0cc9aa0d6c08af48a105400291014800eb2b2991d6d059002920d2c912b432b104b3072c996db44f9a54229a8694c8eb6442b826ed5e2a137a691634a60757ad211a51c13f86850919f263b04005a4f87f905b628a4a171e86344655232bd0cb48cab032c032d81a1c0d5f06ad81a8014fc8a66063b216c4180e06124322a1821164c112868d2afd5027f03abd6908325f14fd0b8f431a2295c68d804dc514922638195e865a432c032d81ab606a0063b22e7d0c1406025f750672433a232ac0cb20caa066b019a97ddc12f009d21ad50c250c6a4234a1b010d8286c246c321ad81ade06b9035d01b680e0a0dfe070301b90653811a302a423abd0a520a5b02960c9840c84862417818eb682428cd6066ba335203962d09914ee0a7a0d66a33590cd88cda4655819600cb206720677019f8195e0cfa069f019d8664a32b0020022e3d0eb2b2d0075b2d005098a098f02640271c08148b9f425f01379104e275a091c8d96234b076059ce0cf8c4eac858802c483b1d681e32de19b2a286d14348c5f02a4237191b8e86e4435b01ae40d740d9603640361938f4123909fc0eaf59fba1ad81b2c32bd049ba3ad90944326e02628297c124e8cd6466ba19b119560cae032c019c81a0c0cfa0280332a86c70c58d12348a071968011e01d6c84c5052f8cd9d1956067206870137114fc84bc052b8139409d21ad55ffd32b203acace9909fc0eaf5937014a84eac8976075b216200b14076242250cebc677486b603600363808cc891a448da113008f008de19e2232ac19ac066e0493a14c9859c19c80cfc0d0e026e2142114fc898e061d830e814cc9b1e0c688c6a436f01c140a328625031481909190c21e519508c76820021ab11ab6acca46558196008e006720657a72393ab216280ec4b1924360236190d6c06ba038281b908d8c12390a520a8702a20ce511276093e136132a493ab216241d8eb36545038cb4014b40eb659bd21ad80d800d8e038084c741234891b4757a11e0142e04c5052f818c514fc862506872449c513c123918d48d9606cf81b680e0a0937594e01909115e0eaf45bd0131414be04ac453f211e01a1c8cab033e01a0980141d6562c686b6036d0caf465380eb659370eaf842b8ca880e58895e058b2ef1852f029fc0a82335203962ca899a8c2579958c22e866468a7a0d66a335919ae866c466d2336d19560cae032c01964196c06720677019f81a9c0d060657833e81a7c067606af0cc9466488a07195c814001d6cb32a426283abd14dc25fa03b024c741d8e85894135040044dda94d80a228420628b32b21958075999892cac80eb2852a053f234391a1e86884655832b80cb00caa0675019f019de0cfe0673b2b0824729d590b1005890763acc1462c686b606cb024dd115e04a910150468995c812390ec0a75642c4016241d8eb2de050d2286d0c400c5e1971a1ad80d800d8e023424c74123484a80833a365d0d988d6f035c81b180dc406f40379012110a728b1e02ae02ddc2d04123918d48d96038289c4449bc12391b74a7221b770a7b051d828e80eb28eb6595881cb1654432b21968229fd95cc123918d4b2bd435b036381b74091a447f824dd1b2e8d9a46b7835dc1b7c0e0f028ca31780c522d3f1437048e46cb01b78631224de091c8a6b1784a24dd0c400d9653a28a1b8473312d858b30ef8200225d809b8a51e026f210290828082718dfa27590a0284c5138f076242c52756821e076083050299814fc8c9b514a8d0e822c2cc48623030fc297414a864c20eaf422c0b3110db486b603600c6bd119e88570443825d80a5404de43392692c6734123912cc0524021e08fb44e888759437421ba91bac8a3b035b01ae40d740d96036101b2464ae891a448da13f811ce0eaf449ba23fc1d6c8a5f02629ab384ff311798618614993206428d2321478603086a04ab79fe48653018a46334c00077dc131414be4c6e14cc05320493a19b15b50865806579fe498a8b17c98c92d1298d7324282e4231a9175605d605d702fe817f605fe05ff0391c0e480750076781e780ba20ba7063b831ec3a7ec1b6126e844a05b30119909428456047704128655834bc200885b863ad23f8190d213e80a8c29f8148b8c7544020869a469b234dd19560cae032c01ab00d2c06a4031a21ec10becafff07872c77d0a540a3b02d8829f918ec8a672009320a44ad0256c12bc053e080221cc5195606911907ac0c94e74b55063980f4f43d32181128ec1ec10c6885a815e783c3963b60771427e028ec63da8a8f1222236590d6c07010633a3199186e0625100821a691a6c8cab0657034bc0d580696148eaa2782c9418d163aa2010434d234d919560cae035601a5863be85b10802231d914ce908a164c8592446f030dd1f5c26a80bec86a4432c034dd008423d859b434390d148cab065b034e8fc44bf34bcec1070d224301c0b628d0a1636790e0c68a771030a2309d636a0c070304831d90d588cab034d2448883c221b84bb050685c7217190b629102091c858c08712c5610928044a633306144603a2a29691040186038295c4ed4297d211c163098e41005091c84940457816f05978acf808cd0a76026d026bc09e8af4713b7306a0801040146f7a1be90d6c0d770374035d837362b3e08d286c2435c81b201236891a424130b2822521e6830a218080c288c27460381824181e9b1e09fc4c7611fe14620ab8314d159f05c857240468c0ad4906013890c6686f7a1ad80dd80df760e70401539387fc42b54c468200c120411febce61b1c86c9435b01ae81ad60def06eb2f208200a1239404e31660209244617904bca54dc2b0aa4e330d6b574d01ad81b0e0d8e0477891b8200a35ac1bbc71b61ad69070435b2f05822b0585883c1060824721b010d8486b6035c836580d90c51a1636055402248c288234c12390dd08dd6435b01ae81b2c06c9104e893782002102922d410c2091c86e8437523759404e86b6035c81ae83ffe0d96036101b2408cc9e0c126f040046a721aa11956065806550339d391c14840a582728123705c845e30178820f4100559a8855c0374237595a2286b6035d035ac0d9204124239091b822b046693938427c3fe2c1f62f3a8daa436b236b90d6c06b9035d036580d8406c920d305c845d783a9c1cde8f7f44ff30758655232bd0cb48cab032c032d986ec32a9195e865a465581960196c0d4e06ad81a800c28b0c3184f0d0e4f200689834d292ed82bc16a1752c1001107e229e5de29f474655232bd19560658034d035381ab62748184f052402908f1b82e4231a917f605fe05ff031dd869c35381ab606a041350daa46d721ad80d740d6b06cb01b2574dc1ee94dc41efa0a381406171e8b8e469b232b81a2e0696059322c9d177c154a617c460a1a9c0d3e06af209a85c7a9c9431a436395f6eb5ce48329172171e8634434d21a7119560659069d81ab00d52061453928c2782dc094f8200a123908d290700360210490d6c047248a108fe2d17069a434e232ac0cb20d3b035601aa504d41b0920f22b3e0be8b1da12bc1acd466b2335d0cd88cdb4655832b80cb00cb606a70357c1ace0d3e06af07765846c15705f8a2b3e3a820ee7472d2c2210878aff60ef085240d6523b99443684fe076daacf5456c98d448dc9b14d234295d49bc10050b908ad642b522aac15540aba055d91818523025996aa41814575c172118d48bab03202f2c980e241982e4231a91756bcb2107e229a08a2253e0c68869a434e232ac0cb206ac03548c13063b410051ad60d7b4a430634582b8171916de0c76537920a7834d234dd0d388cab032c0196419540669066307bdd81b42998279427d80c14309e18ec89f7520905b23eb90d6e435c235bc0d720db6036caf7082f4817a981cc172118d48bab0320019040c08b302124e88f602dc0b3a82002b10d117eac41124f05b00302057285330a7e8200a15700b482cd457a08bced0dd084b2035b09c9c601411a608008b8f425a025a81d5684fc136f0604184d06200c6106fa569ba35dc1aecafd66018b013548d0634514ba30197404c0311a768d3e465581960199e066c57cb04fc0d232ef1822424188535054882002209c082c2b9a0d4817da2e7c35ae4ed0309a0a0014464de48f6209fcbc460b50ad460800861246a72353d0d508cab06570196019540cd6033c833bc19ce092742990279d08a2040a44bb8929c276425980a4225fa08d104e256ad09c686b5ab4d435c41a695a7c8cab06551fe48200233590cd8afcc46558196011be0ccf065787f90dde434395f801a22091c84a202dc024dd5ec0171216be12865ab4138a19ac866c465581960199e0caf0ff20488837528f508714196067fc35390d508cab032c032a819ac06690ff21ff48309235395f5c1aa20d6c0def48330b8f43d4842c131ba2e7e0b6426c745bb092786558196019541fe45b61095e11622bbc54dca343a21d8917f4897058802c502c580f34879856980e5f97c90be6c3cc454ad7ba491117c3c16240b140b16079ba1e691cbead4517c404e28200a17211b2c86cc435b01ae41b5406b8037c8b3344e3413110dbc17215eec8d6b435c235d90d6c06b906bb836a80e020e0e037d01389099c05d847a3216a0b0f43d190b5026355a992f6f0f3107051780acb8827209eb85fb8f46828e03d190f0a887b02d42bcf85c7a27ec1dec860821af0476082506b6036d09ef82e42175137642d7c0894052c047304a18200a12390b908a9a054d83d391e1e8b1b0567a1ba11bac86b6035d036580d9297ce171e860805cfa12f0520884ee13750b8f4fbe86348367235bc360c1824613c2aec587c1b010d8486b6035c837bc0dd49bbe5a242d1c0ad50401480f848e820921761090408ab026888568200a35ac1bce041242410b46823924958320ace7974321430477c12395e34990e0d8086c2435b01ae41ad60def0375041e110cc13791376897b04bd157685ff8649883c2b9210df288e748370784425e025dcabb425d85e20137a08b0233e0ce48ce74655819601a7606ac03541abc8247231a914d6053648df0701054706318314863182690a3682e4231a91bde070502ec2315c321438391c1e86b906bb81ae01b34ba6e0c62863248d1a9d5c83c41001171eaee9425a025a81d6e0764175d09ba977301f181e8c9d5a0a482eca1770216a01ece10314ead2ede47abaed68200abb6d0822bb5a5db02ec84797aed682e422ebc5da685a9079d2756976821e801f0e9d5a5d9a8eba03b327569762a14941e769d5a1d0e074e4ead2ec543cb03d593ab4baed0e4407c1085827a2114760a3a078b21e495d4a3d9e5d609d5a0c6886724673a32ac0cb00d37035402e390b8cac420c290634471781e780c6c0c6f1749a28ec1474078543c721e615d341db315e7a41e11bde86f9435b01ae41b1c06cc12222d4c86bb290bd5a0c397d12cc043c0b7122fb95e7c2e3d45888d0e434421a2519560658032c834ec4d4c0ce7035489bd85cfc37bc0e0a1078237b0a8f1222286ec318c9bd034d42e3d0c688b9b02e7018540c2c0c2e0617818600c700639072701d441d4c0ed603d083d780f880f8f02e482e5c18dc2d9e56ee2b88c5b722e4611fb81f25124e8cd6466ba19b119560cae032c019840d340d4e0353032bc184e8b8e42e322db8182ead490737225980b600f6b483c210f01bde91244cbd1078421e1126825101f2547ee2e2d451d81e310b70265442e3211e03cb00e6e44b30b8cc12348d8e435b037bc20f03dae57ae886606b5a98dc0d6c0d8e122f0f6b483c21be50df486b906bb81b301aec24440ed9a685842b8b8515b7207c951fb8b53c3e8e0e6e47b5a259820f08def435b036380b7099a25bda23f716dc81f25318205c6480387d1c1cdc8f6b44b3041e11bde86f9437d21ad80d720d770360036380d980d7605b7024691236ad4c157903df91e4e878c458d0419d4d1284fe033f21e0919560a5f03412651851b828ec147407c94793a94dc200e1f47073723dad12cc107845f7037bd2e1886b6024093c296e9a28dc147607c943c6294dc5b46ab410ed98f6b96e18b7310f92a3f7129b83dad4d88b5460f92a3f7129b862fd1956069a02e329a694a909b5a10ae2dbb11fb8b6e4317e8cab033f0b6803e4cb6e447eeb6e24a6e1f260f92a1d74655832a83e8e0e6e44b3264d92a489bb8200219a419ce04884487a1379137684184a4b0cd64655819c809bca6d413770a3b03e4aaf3c3c64af3c4d121e321ddc8a4616cd221ec7b5cb5385aa607c9529b8af3c0f18ad7d44fd81e090a54264d12e2216c0214c8cd6466ba32ac195c0d0e068b034ac0d340d1b034c07fbc4c24a6350793a1471385499345ae6091a448da11e011bc265445b7099790b6094ce1b1c917802e4236390d9286ca51f521ad80d740d770382836b80e0811a304e3213894e92319a19548caf4655819600d34066c02e3216e0853410052458172219560658066b034dcfc3c2c68f21c1f254a6eadc61cdc9e583ec921d8195507c945fb8f6b93588401820e0987829b06428200222fd5886889b3b170daa436b21ad80d720d96036121e4852d0642834d234dd195606580655033593a84108855bc37bd0df286b6035c81b000d9887921636040144ff021e821d88def437ca1be90d6c06b906bb81b000d980d760ddc811a5211eb4761cf48bf71d550469422484128247241e11bde86f9435b01ae40d8006cc135ea22bc49bcb3dc247412390b908c6a430702c6859a886e8437521ad80d720d9603788379c1bf42cee4361024dd37720b1e02de022bc0b40846842f8019396744112529241ba10dd486b6035c836580d8409374ddca71b914d87618247236581bbc093742de022bc587c13f860dc31ed66cc12f8205418380f728b1b1669a2a980dd28d6f06ed037980df80aeb5137060582e421758175c072403a8295c858d2bd3858d82a9856b410050b9089fe0bcea1389099c099b431106ac46ada32ac0cb0067e067d21d6827f09eb825d050895418c26860d8b0f82e421758175c0724596f048e46cb0367c095824de234618c20ea0adfa171e8c2642f4061491e9acad8d232b2bd162ca29e595a843c1c2f2c98434d21a7119560659066b034681a5e0d3b06630249d348c23ad5621a826c094c0946044d076cd2402862558792c9511d6a2c59008469191a76869e469f232ac195c065806870359c0cd80d5b0493ab111514e8b1603080170058fe8a3b0ed9aad0408781cba0c68ac52431a214e80c880c76464da1894240276ce58042c3847b723dac0f3007a407b501d801ece0799075f81d20348c8d3b434f234f919560cae032c034380d340d6703360356c0a482c56451d81e2156822bd7073322c595f1c18d157f8ac445628029f914ce853e0c68853a0322031d916ec2bd8458b018401ccc8c9b55eba1894900c16e02e242c5845f4321cfae425181134274a090d063454820c76859d29e5455bc34f9526ca91a1dcc8f6b161a2185843b8e5f858b01c70148c0748020022e3d5820896704b5012d81d6e075c03b203b3c455286b843b621ae424028e0e03128468c4020869a434e232ac0cb20cd6034103318117c89274252825180a2822ac0eb50f6703cc01d800f480f6a159fa80410b60069a434e232ac0cb20cd60663274b84ad8257857f8aff61d5688771caf21851dcd0beb05f503dac0e380ebf03a4271895fa07b69238840195f683bbd48968d6b435b01c040c641f2a348c87ca431921c050d6c0d6b123687594737c243d0948249e57a42bd615ef238b81d0caf4256822bda4235038695e8476cc0e90071c57a1247708030e1e039d2bd092222af282ae056a838d01d18359aa29e56b81722577c846a070d81ce81d0c0746074d83a7c0ea40754439e21d211cfca3d20523816a15d64aeed0a480a460ef12bab421f038681c3c0e2e038d01c841c8e0726038e21ca10e228e27544a821ec56e2ad460802848e42e42adfd12dc096f0388039dc1d760ece03b403b5c0eac8760476d21d6550c0087b0270a36a90dac8dae435b01ae40d740d9603828371c0d920e0712220468c1234891b4633a2398142e093742548152113fc072c44af0acf5571cacf558ac172118d48bfa05fd817f817fc05d1063b831ec0f74a14e039b22579588c1721151e05461222236590d9886b6035c836a80e0206f904e32138918cca74918cf05c843b801c480ef0877603b72ad45151e244446cb21b311b3486b6035c835dc0e0206f955c92aff08d18abac55ec05c846c701c0455e48c674366236690c440620035c835dc0df295e60d70954e55d70799140787b294fc28a98200a12390b908a9a054d838dc1d1e0f2f03d2a3d5c1eb407b1440f02ea80ee48f0f5474815a50dd08dd646eba1ad80d740d7706cb036980e0a06c90703836bc488811a3048d2246d18ce88e60286024dd11fe691255a2895e55c70eef443d87b682e4231a917f40bfb02ff02ff80c8205d1063b831ec56081eea194e062018cf0f6a504a22c5c0f7ca16a427b070547072383d0d6c06b906bb836380d700d9a55e506b606cb037bc550a04014247224691236847404731f25821404e182e4235ad1aec86b606bb81c040df4275318cf2768149e0a29c0b8c869a469b21a7119560cae032c832a819d4068e069381ab01acc06b0066328e28200a1721550e2ac21552a39181d3c0f5703e101f140f7287b447c7239ad556c3bae080285c8438c01d101e5e0f3e03d103cd90f328f4743b821cc10b5009fe04b302c6c2114109f0209235ad1aec86b606bb836a80dd006fa0271241804e5215aa091c85c8553922a3c0a8c096604af812c40e180e56039b01ce10e640e5a473321cb91cde093742d4036590d9886b6035c836a80e0206f904e32138918cc84c044f7218511d68ee68365235dd3aac2e3d0c688c070301031d944f285ea14caa359d1ad48cae032c834781a54859e13fc254c110d8f6f95230a9a90d588d5e4655832d80d340cdb43b30401424721721539c29f8151c2a4b94ed00a9a054d838dc1d1e07a547a721dc90e64869a469b215a513fc0b1b0848a32ac195c06e84375211281acc06b0035b01ae4515a0d96036103be94b9424de1a768d3e4655819600d34066c43b30e4f075383ddd1dde8e6f43db21f2913fc886e08008b8f431a2a73853f02768149e0a29c0b8c869a469b234dd1a74a9f60655832b80cb00cb6066b019b80ce2067c0341034681a5e06ac06b3019780d2c06b0034201a280a0028ad14e6889e50bb405dc14afa309909d8a904029e014e8111ea42d063b21008192c04ca055b814481674847814f22393c1d4e0f77478323bbd1cde87b643e5227ed10dc6b353fcca6320d348d364655832b819d406ac06b301ac0515a271e0ea00e7f475528a211b1c86ca435b035dc1bde9d5612348d8e4364a1b290d6c06ba06bb835ac1bde0dae14e828ee053a629c043a8039fd4eaa3aaa0e48072953aa871483d281d253b7ca46542f42e3d538c18d2171e863442950a57c173e85e806132301c18eca99545338927828001001091c8b8f431a2249d094429934294814f00a740a57063b2a654173e85da05db01770176e0c26427623258110e088f53b1020b809940ab70595a144816748b5f023c024694d5c8d8e435b03658126e88e6078da1e111e2e98d6171e85e842910b8f54af82e7d4f2a8947047d028f853f42e3d12b604ae04af029dc14f41acd466b2335d0cd88cda4655832b80cb00659065d8199019dc0691069581a681a8e0d4e06af833380d300d67069f019d85282295b0d5e2a5a50b8227dc43cb0b8f431a22e1d0b620c7654568271c52be0b9f42f4271d85c7a17680bb8275e4e0e1eea08008b8f431a21528152c054c0202820380b9405cc14a582cd9170ea91d423f231390a7c170443ca8c07030a28b20111e09db54a1225d82fb411c459341001171e84b404b5810108b4433b919de8cab0657034d8fc44301c322c19600b706b7e091c8d8e06cd82459317808ff126f28a00c690b8f4356235691ab68cab0657019601a9c0698069f01851184e860205cfa2f5c0bd8167208008b8f454b015302cd417d0520c85a80f61095e100821a691a6e869c4655819600cb20d2f065d03318086208be4802216e0128c2cda520685a80ed90c074141289d14538691850c02896144a880414ed0069a469b21a7119560cae032c832a819d4068e069381ab01acc0cef03580331813ee28d7547428e382d407b1831a22db816de27b218ed05a80ef128d742b60a2b4138e0b8f53ec29df04bb4a21145cfa22ec0bb489a2515605c6434d234d90d388cab0657019640d580d66035801aa40b5023ad110d21ec40f90073843e503aa80e520f8e07a381ef113fc0a4604b302c6c515a0f07545a011a108d288ae0455969f836021b090d6c06b906b5837bc0dac9172171ea7ed0c6905a803aa080414e9c1a6a0c688d3b469f232ac0cb0069a06ad81719171c8b6f429f095a04ad8257814ee053e144a8a2510b501d520b501ca2359a8cd6466ba19b119b48cdb4655832b80cb00659065b01a681a9c0d5f065f819e80d280698069f01a401abc1a4602b60a17c50c0040042d408eb40f6207c803bc21f010e7087ca075501ca41f1c0f4703de2291813fc10e2436021b090d6c06b906b5837bc0dac245c02712a060783c16a076d4a0a831a418d10e3807a503d203da80ec007b4071d01e640f648ebf03a401ed80e92278242fa0a03d12b4095b04af029dc0a7c1acd47332335919ae866c466d2336d19560cae032c01964196c069a06a70357c197e067a034a01a601a7c069006af069180ad80f6e477321490430a09fe1412a2db84ef80b8750d6216c5149c10011ecc90e2436021b090d6c06b906b5837bc0dac245c027123bed098827e6027a286b1184c88a646038211843ca9e564ed0279407b3280410d348d364655832b81a7606ac06b301ac0348c0ee64523027dc171e863453ec03999430a096604ff043890d8086c2435b01ae41ad60def036b091701df6a76313f303099180e05da063b22e7d14cc8522171e8634460f017a00c140b9f463b22ed80b620a570c8b0c0710f1030990bd02e7e08008b8f431a29ec84e9e869a469b21a7119560cae032c832a819ac066e0675034bc0d580cef0663031d916de27b8460f017a00c140c96032602e7d138e05dc0276211113b542e3d184c85da05cfa9e554ef4249e171e86344635816c4171c869a469b21a7119560cae032c832a819ac066e069781a940d600cc60493a16e04ef4279505cfa176843c48c26429d0305d113c253e3d142e3e171e9fef45b701a691a6c8cab065701a381a4e0d3b0358015b04ef80b9f42ed027dc485a85b14773277542d8887544eee2772171d060043e10c0f02ac857c84a30251c4a8622fa0a7c0c070c292773429f1acc93a7a27dcf21435393ff01aa61c740efb43c8a3b9945528aaa0814a762124f0d4e4354a32ac0cb2069c3f1105b8317f0400423e0253d08482cea171e8bbb05dd0592863521b780e0a16190a3511841c1d1e42402105c851f5218800c4495e60a389d360cd27fd243ca171a0b7063021d54a6350e832563124f082e081505e644f7063445c727afc2e341ad86dd42a99371c10013aca27360d5e21ab11ab68d5e465581960196c066106578336ceadc10011a9c86aa4655832d819540cd63ae30b8f431a22e7d4d8e8d3b464ba19685f385d891ea8a1a855d8115883e41804180c6ada4a3c102a0d6c0d6f06cb01b0538e4419c48d4189864dc24dd115e11a2195619864e269c52171e87a40851a7eb45cfc1491321c1491221c17c82ec414e032142be90b8a92861a4f0c6a438281c29138c297c53f41570162e2b3e0b908c6a45fd02fec0bfc0bfe02e8831dc429c1cda0802848e46b5836581b3e041253298937936b8cd684dda2f68613c9a6c63b428e879541298493c1a694dca7a2220f015aa14760a3a0f0905c84635218380c32061a02e9017f0319432ac19547d1e162e2b5a162e82520802a4431321a41e11bde86fa435b035dc1b1c0d76482b0cab0ce50e6e53620f6b82002335919ae866c4655832b80cb00ccf0342832bc482e040a420c048885c7a6b4431a4196069f4259808789a161636043c048da11a547a81b2208d0856a4b779bb98200a41c008d086c0436121ad80d720d96036402469279804810825048e448ba36391b1e86b606b7836580d9c6a56171e8634469d81ab018eca2c4522f21a210bbc0658067384de865586ac85c7a18d1172e0c6e13460429919ac8cd74655832b84d0486a606730353d2b7416e04d0e25310b8d097602950a0e92bb825382e3497581eeca66f4ca1067206870353929441005091c8def437ca1be90d6c06b906bb836380d980d76048da24690900048212fd8937933322db81ed6907846f7a1ad81b1c091a423c265487b5a41e11bde86b606c70246908f0265508532335919ae8cab0657034581a560d1b034c261282dc091482e3423f808b212b2098a144a4be40f7e5314a16e00b8c869a4655834bc166e8478047d024694c6a3c9e0802848e42e4290f04b04091b448d223a811ce0412447f25909291867e8200a5348247417211b1c86ca435b035dc1bde070503820468c18cc961e031505d882e423dad162e10a6466b2335d19560cae068b034ac1a3606981309236390d9286b6035d037bc1bac056a456b22ae8154e17620800891b448d2237808f0059442ce2154908042ade0b908d8e4364a1b290d6c06ba06bb837bc0e0a0dd60382015a92c3c0aba0bb104720825048e436021b090d6c06b906cb01b203c1c24de4bb885ba0ff7a3dad0d34869c4655819641a5e0cc6059ba166908f0094602ac02469117c06c9473721ae816360dd60ad510a650d88cd68200222fd117c844e3b1725c942d801001428e869a469b232ac195c0caa069781a592904948c34d422b823443df94ad685f402d80970c4ad2429a4b6425b60737296ec14fc868a465b034e92a6c14c80f0484fe07b5a2c68f22c958d4ab40cc652b30a7e829d096501ddc8f6b4d6c0958c1cdc8b1a0f22a181009fc078252d1a32b81a6c953608008656068f01a4815b422be0573a1029139c04e8026301144136e84f1488f86728d6c0958c1cdc89fe4ad5093746cb21b311b3486b6035c835dc0e0206f907078468c18ce8621061fa57982e4236390d94a3ea435b035dc0c420c3f06f7890fc2ec4211c20541a691a6e869c4655819600cb206a5067381aa413768c2742780c1792a9256892a60f6b90c48cd688312948c6a741964129c069c0b8b0400521d822f9094c089a02e2a10290d348cab19550689434521964196c0cc6069d022f9094c171620c486a9432c81a700b6005b80b8b0b1a05fb9e45855d8412826325328330835384a8822fa0cb2331a15ee309e0800869a434e232ac0cb2066e06630253d08bc84203f41094f4655866e82d40f6b8200226ed082a137248aa2e3a12ee102a1a6e869c469d219600cb20cb6067381aa40d1404de430a213a453f410942054241c209432ac19ac429a10ac104a46d28a9f0b2517ef0801244744ad0256c12bc0a77053d093fc0c288d4e4655833584a208725459504005285a203c08100e4749752507439c83adc0ec86b360800a50143a283cac080a080e200924be43cf24ba831a293b90a4a0a4f029401c581c5e0e87075b83ae81e560796079d01e781e7e07a012530e5f820022e3d49c884b404b581c380e7207640d66a8be466b4100149aa871903a281ea41eb604050407040111956069106a708b21184c8609430724d2472381c9525d42e3d0c68a4be430b030b8185e075108532335919ae866c4655832b80cb00691069581a60195e040042d823da925d23a7c0f8292321956335a496a872603a901e801f0e92320c68a49342928293c0a500716071783a1c1d740796079d0397d494c18be216d082709bd05f41251816c1251414907a3492791a768cab034d24758d2303d191dbe8798443b827f8237004e2426212178241041286558d5f924022e3d0c6885aa05ab016b048d42e1e124e8cd643362336d45488cab032c032d81a9c0d5f069f035790cfc2e3d0b60247845b702e1d1a6ca365523a242d8c5f247584370219820942db85c3c32b8176c06b00c8b086f04338412849ba89b03214100508700434082518be469b28d95195c0bb703490572831a2349c0d580c764304816e42bf48b11348c4886080285c844fd8271909c4899a026621888593a34d9195c1a5a0d34a424166f0d96126f0826081506dc036f0140828cc100510ec043608251a4c0b8d05b04827079e07c7a4308f6d048e8ed9a35d9485e90f243d218d218d487040707a210921d05c8822288bf86b5a35d9456a9201435b035dc194c0628038081be9104490b514dc35dc0df441e2484218d20c688b6e0ff7a1a6919560d27035608a4c2be432ac697c14700a5429fa0d34869c4655819640d5806a9468706b903660937882f05c886b5841284c78131829a4104911d4246e08008b8f431a28fed0968096b075b81d900ed2229b434d234d90d388cab0657019640d580cef0354830990c1220a018ed044609d905240ed922ce42fa08ead1fb414903d8414903e4c2e3d0c68a3d645cd81858185c0c2f039281d451f24311811d6091b46c721b290d6c0d77038281c108dec8c640800a147434d234d919560cae0655034bc0d2c23d746d3097644f91f47117d22c1080123d1428f1e921b7706b90d85087b0e23087b0e790b8f431a21a691a6c869c469d232ac195c0659065b01ab00d2406b0035481a2845900c26516208d950c120bb702b922b5c18ec8a5743c5040142e422a6815360772477d21e410ad2a2aa46eba35dc6d7c21ec0878396a08008b8f431a228dc0a78238944030201c080a239511cb2154017d60bb602ee08d590a502147469b232b819de89ea46ca851e08008b8f431a21858185e0a9f05b7017151a6c8cae034901a5916048ca8470ca31945910b8f431a28dd509240725115da1a450d248d26516da32ac195c065905db01ab01a9e06b246892342420022e3d0c688c2e061781d44428e869a4655832a81a5e040a45b7015682cd411d020942e3d0d34869c4655819641a7606a945a9063446a72353d19560cae035601ac00c8a31da46a005724349232b81a6c10b0451b0634456b8868d45228cab069b21a710d580cae032c81ac00d52064511498c2685c7a18d1171c869a469b21a7119560cae032c834ec0d580696035801aa4348c0c2643048303c44f28bb705db087880b248b5718ed0400431a214940a500716071781d081d0e0eba079581e581e740f3f03cc28bc00814a3164349232b81a6c851e171ea30602b92868d19560d3b0d2302db80b8a869c432c81aa4184c8c0f113ca177116942e3d176e22f842b703d1945fa89b61173a21ec76fc2e3d45d20b9f469da32ac8f542e3d15cea1a34655834ec173e8c0f08cd0c2686552196919560cb60348835380d40881a181e22cf184d04ba04db03b7d44f2a2b8060782ad81cbe8c2642270353940562bee171e86914349232ac195c0d3b06a782e7d181e309a45a091ba1a6d22ab48dd0d4f830a21aa50cb2069c428f0751214d061c173f040045c7a1528152e15ca0c68852605270a7e854f815d1105c2caa0800857244178ae78200221f808822b9e13fc096608dc179d8635235ad0d7086b6035c81c041c1c064248d1a26d8315152b90a60c2684fda27d8200a10e410d4104a09c4862544d50cd6514d018d119ac8cdb4655832d81a9c0d5e45290b6e45090cab0603119b84bf05e082e3216e50d7c32ac6b34309d0c1231da3fc8137a451a9a465111218250d7c2e3d44e88609060783079141c1005091c88db0237048c82d805c5913ca2edc42948cab0348816c10a64265c271414a84ebc2f982ec4223827642e3d173e85f6469da32ac6a3c16c00b8a85ba443906520c850760443d072c83108596861f8c678707a35dc6cd436a943ec36ba0bb813b20d34869c46558196419ac0d27069d81ab00d520c26504da145820022e3d0c6886090607830784472869a469b21a7119560cae032c832a819ac066e069d81ab00d2406b0066301aa4173e8c765080a16c8088a209b10f121029117c8927506c814e80840253e0c68a22a10a5232ac0cc2069106a7088190b642183463b2227c08bca0a70222a0e9869da34f91956065803360356c413621fd44010d3b469f232ac0cb00d4e06ada16e85b72181858d9e458d2307788200a172120c00ad642b5217610aa80abe0825213608bd064248d1818a063341aa50cb2069c43e51a464ab81f478633a18842ec42e3d43460c2642b92303c176e2e7e0c6885c542d9216b833081a440d34045e50652303c183c83660d6c06ba03828381c8fdc17190b746b7a0c3819160dbc8dbe435b035bc1b8c0706236305b918ed060a053309e7858d8469900086348ddc90e282d421bd85c7a1800432e18520c688d4e50eaa32ac0b6406ac18ed1acd0b8d0cab034d1f648280850686a721aa519560659066b01a70359a2e3a171e8691034d02e390a7c1acd4336233690cb00659069f01a40173e8ada0300815c9176e18521ecc84581df721861b2d053e0d66a86c8613c18d10a4c0a4f02940486496144d1466b432ac0d347fbe0b8c8b8e42dd218385c7a14f8359a8c264613a19b10bb40658069f0b9f834d035380b8a8af6184d0b8f431a230990c120c0f063b2860c173e8bb60c8b0cab034d05c685c7a1a691a6c8cab0657034ec0d240b9f43008ae78573a670469b44a185c741049098217620d6c1c0610f608771ccd063442d91fe885c7a1715124e8cd6466ba32ac195c0d4706a701a50184c85da056f017d90bd415f2171e8d27069d8827c2be418d1184c8c0610a30c7683dd2855842cc7fba0ad815f2171e869a434e232ac0cb20cd603470349c1a7606a902b6030990bb40b9f42f5069302be42bdc0b8c869a4655885380e6c889f317f05b118ed0f6a458da09482e2a2bd82b9483bc31a41964359417a464dc2db82e2c16e42e342e3d0c6885da060302e7d18ec85ea02dc8afe909c01179198c8659034e1fee909307fb90800869a434e232ac0cb20caa03470349c198c056c045f2209c08148422057d216e8c5fc1001171e8634507c211140d348d36469ba1a7119560cae032c0196419540cd603370349c0d5806b003520331808148927445f21080084405ba04a7a2be915fc853a0326015c015be0c0f063b28270322c2e3d0c688c0f030483078173e8c7645db816c82ba418d1088a20ba10652303c0c120c1e1074a32ac19ac06ac0493a31d90b7405b20b8b0400431a219700cc20691045f210c5084420d902e2a16c815be0c76457d23569195c1a52171e863442dd02bd8124e866c466da1960196c0d3e06af02e7d18ec8bb702d90572831a282f50b7205ba0493a335919b68cab065b035381abc0c2646030c7682e2a15c415be82c20c68a0a71056a16e80b8a85b202b882b7c18ec86090613215f94056353a124e9010466b210b019560661117d06ac46ada32ac0cb00661065787bdc45f4295c4ebc17a85cfc336c493c120048d42ed82fb4227c493c2e3d0c688c27430a2303c0c127dee3b6e1fe3444387b0040fe895e0d66a1cd919ac866c466da32ac0cb00cb606a7034f81abc1abc4f56017d03c8a1f220800a010434d21a71195606590655033580d1c0d27069d81ab0198c06a902b6081a9104c0449020521cd9400622fe0802848e502c810491ad686b8435b01ae41b1c06cc102ea127012be24de091c9c79048da24e8df8480e038f2204c42250249d0e6c9abc422f2227c0be8044c03df22aecf4641005091ca027101ca1560109e0429055d824690f7c8d8e45b701ad80af88d96100ea3058126e8a6e0f031dd90ad5048e424e015080a8c096604af81cd9126e845e46cba35bc1b6c0ddf3b790cab1a4f06c2448d21ae436441005091c86e846eb21ad80d740d6b06cb01b242224104a0802848e45bf835ac1b2c0d9f037b01049126e842902af02aec16f612b20c688b8e500105c68fa3a32a9195e865a465581960196c0d4e06ad81a80d5e420fc22f416c40b700b6f3fd1040142aa0106815ac891b46eb21ae8364c32ac0cb2069c0ff98b8e8f48892782d887d702e341ba12166104a16dc171a0c688b8e42e3216c40b7405b90493a31d919b68cb61abd131108011ebd0f5527b003dd21f7942a302a3808029f9f03bb227f813f6073643c0a7eed0d34869c46558196419540cc6035486b710be807c842d407cf90aa81fc54fdf8d8e848d2246d08029f2c0577a1bb10d6c0d6b06ef07eb0209410053a8086ec46ed21ad81ade0d6b06c781ba43f108cab06a706b710be87e9a200a34fa0800883e02052209c08bc844c3b7307c842d4024690ad48ad642149b9b8413840a8fb907d1c0e6c84fe03c0a75203a8086ec46ed2376d0d6c0d6f035c836580d820d8f0381037fc08cc9f860d6e2353919560cd60fb209278247217d00f9085a80633a246912368624425416e3830401828173e860018ed1f150f9201cd93ea21f6903bb27d1d19548caf432d232ac0cb00cb606a70356c0d4075063eb01f640c60035383ec6249e0b70171a0cd88cdb432c032d81a7c0d5e3e890d5e18ed0634466b01ab03b00249e0d34869c4655819641a7606ac03549f44824722dfc12be04b1049ba36590d6c06ec06f502da8577c100110b4085e08151abc42fa01f210b501f3a42aa02bb915ac8dda46b786e98200a7a741234891b4f9602bbd0dd88dda435b035bc1ad606e90209210a42b541005091c9ea4424f01ad81ad60d9608888412845d0259808d286c14dcd235bc107c0dda0577a2d7c171c9d48069ba10c90cb032ea08009ef40f7b81cd93df6869a4655833583e0004694360a6e691ade083e06ed0102915de885f05af81dd93cea249e3ca01bb94577a36590d6c1bb23a809ed3437624470ddcc1001085c042c081506344655232bd19560658034d019b01ab60b8e42e327604493c2a9815dc86ec46ed21ad81ade0d6b06cb0363c0dd27b7a195659ba091c8b4e0567a7b6112be04b1126f0401448d2246d085208ea08250400431a27501171c85c646ed216c41ade06c1023481cd9085c042c020524041195e8b76032c0356c63b414903e4416c4192e31da12bc1acd439b233590cd88cdb465581960196c0d4e069f035783d581abc42fa01f210a48791613fc1d410eed1e3b057722bbd154c0b5f0f4218c2824722dfc1b1c0dea05b5212c4093c246e08028d8e4364a1ad80d740d6b06d703758082484e24215056a86b78d8f820021221121e88df023c840a82b5279442c3417a80bd22cea0d348cab069d86918ed8479640e6c9e500f3c21514377007be42dd017153a900776452387c88f3a81dd93a902e3a13fc1bb80234a1ef90d849b9a42dd01ae40b8a86d6034d21a7119560659033c834ec0d5806a90d5e217d03c9404e24793213100998053003c0a1148d4242e390800869a434e232ac0cb20caa06631d8e8b9f0dde85bf812c837728b6a46cb21ad86f541b09373486b904cd81b58271416a012cc108a3665069a434e232ac0cb20d3b035601aa4d5e412390dd88dda46eda1ad81ade06b906b5836580db40dde037b01b041b1e0dab037481c081bfe1e0a039b26ee408d28545027f027f80f0287764f06a12880a6409374f0b232ac1a761a460eaba78443e4434380f909e11053f214a8f08428ec1e2e85a80473091b8eac1e0b8254091a8d6f1adc8eb2875ec0eec9df50ef102dfc117c88bf4226011102020844e044d81ef90f02858645872157013f605be453709ef85bf812883be008be42261dde8200a1985198e8cab065b01ab00d541abc42fa01f21148e1dd802d40778427146300330c15a915ac842a3737089f03df21619161c855c0b7d05f4357905460547027ec0f029dce045f222fd1136089e02221010824721985198e8cab065b033580d5409274d6e212880be8093743e4216a012368c6744730239c3124113013de07814228071ac3df4215c0878073644af1da38200a10e810d6104a171e8d37434e219600cb20ce70354826ed09bc86144613a2f680bbc2e7e080084014eb2875ec0eec8436043b010491ad686b60376075fd19560caa066b01ab03b141d40434e21964198c756e117c88bf444d01110205418d1110e08bf46632249d0cb2069c05c7217190b620b7618ed0661034d022fd110e750208009a460eb8232ac19540cd6035606af10d548cb606639d5b85c7a19840ce40d4e045fa1851184e8602027502e7d17b426ea08008d3b469f21a8119560658065b019840cd8065a045f222fd0888646635c2691a08008b8f4655034ec0d581abc43542196019ce04de44dda25dc0978040a42648b9f834d21a7119560659069d81ab00d521a4635791ab415df058802c481628162c07be43dd23da90e6c9c780ddc810f008008b8f4ddc22a1c0a8a04fe04ff01e050eec9d17453d029ec359a8cd64336232ac0cb006720677034f8348c1c6a44bb8137109bc898e041382e7d0c04276e0802848e4e4386e68392a1cd00e2a2209812ee041246b5a35b90d6c0d6f06c701b441b7406ec06f50377c1bdc09860e7c81199161c8586422505a7d09540b7f37b9048e45bf81180115e0aee4577a24dd0a9c049e0e7401371098a0f26499e8246d0b7c0ac60b090b8f43392339919ce8cab06570196019ac0679069d81ab00d4406880493a6f610a64098e053f22e7d0a54060202f023c5d186e287e08028610030886f2d348c8fa747d32209812ee0d3b434f234f91ff604124655832b80cb007f906b5a34380cf4066c068f81fd80d6c0ada03fa01b440fa287f204c301fc01f368fde07ed83f5c0fd207e807e701f941f8c0fbf07dd03ed80fb21c96023321130377484d907cb2249d1f56853207d7029f913ce89ce1f2f1bef2d3f0401451d828e837da87c842fa06f2d0b5008260d97a10492e560d6b4892091b8247211581576058646ef21ad80d800d8e02332112838f624de318019ca11fc091a42d407c88200a36591b2e86cc435b035bc0d7206ec06ef81ae037240412422b02aec2c341001171e895b053b829ec359a9010466b2335d0cd884c60655832b80cb00672033d034f8137684dc441f812f021c613d20800848e431a26fb437fe1b9a0e08a113008c008af049ba70d408149010465521959195e85320655832b80cb00d0e06a7019e81ab60a7e452b831d90c14061244e789e7831a21318384a04dc4d41819c919560cd6033c81ab0124e9bba42990182814fc8a5718ed0401425d025d81e2e88e60e0c21ad81ad6041242aa02bb9083c91831bb70d8e06dd01bf812368a1f42d402d38623c1005091c8b7f0233211240894169f4209235ad1adc86b606b7836380dd80dea06ef82c3937ba161a0800848e441f011581576040a42c3232bd1bbc8658035b019b00d8004664225024dd0944249e13be276a14760a3a079321f210b501be1422b02aec09020586448d244906ef410052e9c8d8e4dcb8d8f825502469169c0ac605b50aeb85c7a18d108c01bba45772307c3580060a02a702e7d18ec84bc030e05e082fa018400c220fa747d323fec0ff207f603fa01fc80fe00fde07ed86e4008786ee2081488f7121f044c368d1bac091d048e4dd5211581576058646ef2377d0d6c0d6f03600365c204e84b0025909378200a1239373410274258012c82d3e093746cb21b310d6c06b9037601ae015dc855408250401436021b050d6c0d6f06b5837680824855402248aee8200210050a8c0545027f027f80f0287764d2321f211a76869e469f21a8119560cae032c032d80ce40d0e033d019b01a3e065a0d6682b68081487d1441f013181fae07e903f403f380fca1b630209210e00aa804490577237691ade06e902d40ad686b5a35b90d6c0d6f06c701bb01b4e0ddf04d301f390fc40fbe07dd03ed80fb21b4f44638118815dc85640b0d1b480da2a28ec147405a8048d25cac48dc1001107e1ac109e90f9644dba3ead0fac8fae07d7a1f600fb487dc47dda1f810fc80f9e42728139814fc8f9744ef011803e64100520e0109f08250401448d236391b1e86c84364a1b290d6c0d6f035c81ae81aee0d6b06bf836581b3e0da6036d01b700dbc06e1037301bc41bce06f6038001af01afc06ce0369036ec0dc00dda06f3037ac1bfc06c206db8371c0de00e1606d7037580e0804124413027dc35f4858802c501ee91ed4855415ad0401424722dfc35ba8474020d011c811d4041c041d024dd16d4062402bc012880f7486040d6f0185135c21a4603bb21f21138c8a8e18cf0d3e432c019b0493c63006a746ac07b541851184e860206039ad5866325fc85c7411604f7c2e3d0c688608030502e7d18ec8d3e432c0d5b84ad892784ad8249d19ac866c466da32ac0cb00cb606a7034f81abc6af20a64249e0c100c0f03c0a11603df42e3d0c6886144613a1808180e0b9f46070c7685af8b8e8295025d8350629fa0802848e4cdd828181e4c9a41078ba147034f48aab041d820dc2f0c06240d2201dd9134e04fc0d3e014a812ec1a9403c0a27b909ec8a7f04ab0128449bc297c098a1a83053f2256c12bc0927439b2335d213e8b1a0232a32b80f7c844c033d0305827a434390d108cab032c034ec19ce1a4609b90a8e063387c882b4a2b590b320b1f02b0a5f0418b60580058b81cd90f74895e04fd069ad151c643e091c9a5d020f26910134e09ee0d31214e50928225e091c97f7049ba24fc34a01f22097404c24271213510a5406040223027bd13b68a5e0677a29f9195c343e0c648b2e0c491a4648bb0d0e82dd09278655832b819d40cef04e389d685c7a2fa8a3bc271909c289fb09a90401424726855106e083602b4a2b59143c8a1a429482a1c0a880a7f049f02718126e877644d385fdc13ee0a3a027b01ef90ac28781452f81314182c1a1e039b2257808a00a7e427a2447c68742dfc1636046105b5812b1167c0b3b063302cb8623c679c0ad28ad6420f216200974097f03bb2269c09f81a0942cc97c1839b22578340405614cab02c5c315c1eea0c1c0b7f02ae016390af087c8424722dfc33d40b1e05b5212500a580b7e045b014390b44862e0cf6a150413dc14e60c1c0548427c89ff862302cbd0b3c5c6a0802848e42a702aac0aa8083b0bc302c780f748a1e450d262f00b60058a0623a14a4150e0544053f824dd138c0c6643bb2269c18b689f70302028e809ec0781452f867000e6c895e0223029f90ae88d0f46570692824721195213e895702b105a18200a123931ac98fe4ccb25ef8335487c84bc9024dd14d61794441d8158832e60466445785618200a14083340883b02b105e74213e8541027f0269828c4183816fe0ad64be0a1079163417ed45430195118ac146a0e6c895e04fd02c5832d6855c0cc68140831b2644608028b7f0cbf81f2118ac0c66431922a18188c175e458f020ec0b44997316fd040142472183816fe0837041b02b590b1c8896049ba29ac0f90848e462b031990c648a36454703118138c61c208028b1f02b0a15e8327e99564443820dc15ac8b1703dd218100b600b8e434d234d919560cae034701a4815b42b9e08008b8f4ca002b59083c8b1704bf81ee90eec8bea05f581118173e8d3b4350232ac196c0661032d01179117e883f081518c9091d040142472140832620ad642aa020dc0f7485b005c726305094409374beb87c8820021005171e8562058b8645d110e08360c17027180eec8bea05f582e7d1a768d3e4350232ac0cb00cb60330819b00cb4045e4493a226820541239083c99114316264382ff624de0a348a86063307c88247218b132028b2e4597a12800c5c190342a08145809c4130a0a3098100a910b7f0312016d0bea41005091c856a42b4a162015560554041d820dc2f0c0b1e03dd216c031b418e60c6e21288126e84a14c5e029fc0a0417d70316051a85c7a5e741634077643df22fa817d60b6e0c6c0b9f89430d3b839b22578c6142d1918ac1f221a769286170f048e4bf881cd912bc09fa058b06115314418cc0c6485698247262ec15ac85540bc301ee90b6018bc049ba1288171c869a465583358493c1a6925061a720a5812860ac4041e425d025fc0eec98ae03dd22c5c0ac287c84baf23158150c319a080090624c00235390d50853c06558196019540ce702052216826f41005091c860e05bf820dc106c0569456b261f5151c054105438287d31020c474c46024dd112c093f02c722cb90ab82c7e0c1c0b7f0bfb816390ac28aea059722cec0b3c04ac4c0f8a368247261b018cc97f9126f048e44e3061ad30d80937453585fed2fee05614c26818c9146c8c4604d322c7813de89570b4508962fe7048e430702dfc0ca8185e444b024f8127e058e450fa1570188e8b1f165d048e449ba29ac0a908897457502c5c0ac29849428481660163c184d051b21689134c895713df0515059f013d8116e12b2143c851a4623a167859741005091c860e05bf83c5d0a041816441b820d80ad28ad64c17027180eec9833049ba5fec0ca860be112c07ba4295025d8c0045fa8247412390c1c0b7f0547015040a30851a4c0f018b10ab80b3e02c722258126e84ac44f508b7824725fec18ce8c56049ba1891163e093f165d04014bfaa12e8107605694c078ad684df04c2824722dfc0f9097fb049ba14a8300007ba42bc22d98162e0b1e02b0a2df818ac168a0c08106242230353d2332276e14d6051a462b015850b000aff0959041e42aa05bf43dd4196434e45ef82fc21f2209b8842109bd048e4bf385f9909280a6b0297054884ff04c28232a117114d404f644cb84c2824725f48126e9792028105f5c2f828c56063322a1828d42aac2f0c06240250a1510633c29ac2f9e89f72f6b04014281014610a348c560be0a2aac107606240bce8319d134c8a8e045709ef82b4a2b59163415860802848e4224020dc106c0937456b25e7414d65eae0802848e4bc9024dd14d617aa441b820d815ac979d058d17588200a5e510aa8083b03dd216282f3a07764bcf8427d2ef815aa1634179c0f7d09fe138d09aa0bc1a29dc20c486a9432c82db80d38171a15ac8b1a2ebd0b7f02960112009429786056b22c6c163405b44baf23118150c319e16fe0aab02aa05b48200a29ac2ef00ad6484fa15a9106e0a8e023323199115e4f3608008588058d82c680f7487be4b53810292eb01768427f02a38118c09a6063323158b1241195089808ae083121e051a9c8c160263032ac0cf213d20ad2841e42b0a31580a348a160c650401441b8119008c2056944f7812b10ac289a6059f0a368200a24691236972b0b8605cf408248474041d01e111e36958049e622c681b2c8ad6435b06e88247217211ad686b846bb21ad80d720d77038081b301c1c06fa02ec25b992c3c11a30633a18883c241005091c8f174a698f268200a12390b908c6a430c81868186c07ca478d21e512e34091a4a69891b8200a36391b1e86ca435b035bc1aee0d6b06dd81c1008248631423a01510287410050b9096f846c721ad81ad60def02092176120f00bc6078da40d00f78858a083121aa50cb205b0034e0b8e8200a2469123696ee0209211d00f088f1b49e62468083c412390d708d76435c835dc0d9806fa083c03ca91e3688ff047309378200a18d10a4c0a4e0527814a00e2c0e2f03a103a1c1d6e0eba079581e580f3c0f3f03d00247c28ec163a42fa0591c1dbe84fc0b4e05af51474078e47a3241e11bde86f9437d21ad80d720d7706c714c38b5d85a8448d4100508f016a10b59810491aec8d77037d130987a3241e10df29162435c813f80d980ef649e601e39098a148a0a230caa432d232ac196c0d4e0350111086c721ad8b4ec10052042123a1bde4c26107c168f0b48216200b120f37422b02aec2caa9659427f059b477b44384b45428e80f1c8f4642408479083c410010b909669427f03bd92cda091a4b2ca36390d908abb02b281ad80d720f3746f781b08182c05d842332309d0bb2088706a7245d013ac8cab04bb832a8205411e00902078e426295ec8247259550aca1659447f03d1920f08def437ca1ad80d7206c006c701b3008ca904f1237091a442b236390d6c35ee080285c8483aa11a10d6c06c246f781ae40bb086c803750178812348429159f09fe0883843dc21d88def48b121ad820ea89f7058d843840f34962508cb15ab441f058d41dbe89fe22cb05c8427e058600f1c8481048d236390d9486b606bb837bc0e0a070402ec258787a342638891c221c972c31a916fe0a6b0256228d9193c2dee18d491a30633a3199187c06290c850b8f451d05790123484780b0322fa817d60b9f434f232b81a0c0511426283bd909fc108a42c415f182e4257b1098a04c8077b213f821148588058d82c680f348f3749a2028990c4a0f464af8a17640bb08def48ff86f985c7a2e7d1a768cab034d10ba8200214450d048d064655832b80ce40656270505c846c721b250d9486b6035d035dc0db40def0382837580e0805d84830017640f34858a0ade843841e8c85c846352468c18ce8c6642f2830f80c4a0ad6432122c68193e064e079ba56180a2484c5077b213f827c41001171e8bea05cfa3d191a7686a048d1832ac196c0c67433f01968186e0622020521e1512f4283a080285c84aa38459022c404e202ec23b7d0bb204fc0aac055b808248826084fa15580b100b1b058d01e691e6e8f464ac001e392aec15860288a144908f00625048d236390d9486b606bb81c140e0847ee171e8d0649a2232b817d4069e173f13da09e624cf41b2c8d97435b035bc0dd00dce02b08569820022e3d0990098f05cfa10290d408cb60cb50d6b46b721ae120e086b606b781ae416340d8e037401c041b9c0e0e048d23d190b90920148d18319d0bca0569459f85618200a28e81476078e43c2a3d192a980412435c252d50d720e0e23470474084fa155812368b1a27b504004200a13e809fc09fe054703bd91dbe94ee44c701318098a078e4a930542913560f464a9581049104c040a4655232ac19760cee06a70275920c4223e0b908d764a5a835dc0df417620800840145c7a2fac236e89ae05cfa32ac0d3c86a04677032b8196c09d644eba19e80cb408870302030780814879a44f3a20981636044c0209242d0233410050b9094fb4413010491ad68d76435b035dc0dd006fa02ec241800f34858a2701040045c7a10291954865a4655832d80cb806720350010c0173e84bc09bd040142e42537d1b1c86c9435b01ae81ad60def06eb010490bb0855608300507456b4246912368478046f0536429a03d1a0802848e451d028ec0f1c8785447f8239808e8407e080285c84a45014440f1c88ff0a55053000bb086f9437d21ae41aee06cc06bb04f3020941005296a041242ab011d0083812e303c2a13710a0c917519cd0c6a46b5a1ae1240286b6035c818a40e020e0e0321230f8633c1001091c8b8f45f502fac236e8b9f465581a790ce40cee0657032fc0cf411090278a13c91e6e844c0453220fc183c0b1a04dba276912ec088703c2a119911cc06c0488e0937820022e3d0d048d064683a32ac195c0658033901a780cc00cf60884813c509e488a6441f8182013768beb173f0401424721721098814340a1e0515109f404fe04ff026991dec8da646d3a1b510d6c0d6f06bb836380dd00d6e06cb81be01b9e091a448da10490bb0855602390507d15ac8937458d138d82e424b6c22c40edf42ec213f028148a3a051d81e390f0a8f464a20a36390d9486b606bb81c140e0850520802891a448da28bc08e8480a28741162261304fe04ff026991b4e8d6f037c13098200a17210850042a048d236390d9286ca435b01ae81aee0def0382837580e0805d84a0a213e809fc0ef64984841800ad4879a42c402c680c080f374884a30580cf29345184d12db076fa13f028148a3b03c2a3d1920f011a303110c678200a2e3d0b9093ab42fa02fa817d60b9f47a3234ed0d3c86a04655832b8196c069a033d034180cb405a809e084f8d0850042a048d236390d9286ca435b01ae81aee0def0382837580e0805d848d1815a50bca319e080293c749ed810491ad69201435b028bc9e14430084fc36390d9286ca435b01ae81aee06e60382837580e0811a302b4a319918ac1586091c891a448da23fc08e424de0f1c89a74288a369908f0478e1b1c246a0800840142e422f98240213b0020922098213e840a458d03cdd22120ef6426801e3911f6144609a2108a477b22c6822123cde26f486c0436121ad80d720d6b06cb01b981bde06c80375139d826e227592332339a261210c10200a12390b90891a448da10a00824909f441d011c816340569449ba2f9c09001586091c8c6a4244811d008e40502049ba146909588c9e0c5909bb497784dc85c7a181020c4913346a7212f08bbc1005091c8b8f42e4243582610130f0995826ed09b8933e45e78174017ce13520234211a5243c8d6b435c241c10d6c06b905a701b940dd006cc02b4220dc155e9027022503cdd126e84bc045702e7d1dec869e49219109820022c6c1634079a479ba4be108401344028881e3909a00ef6486e110986558d4e83412341919560cae06a701a788884434499dc24180b4a246a091c84684234a4879110e0d6e435c235bc0d720da7036602699115c0937422504b943cd42e3d0ce48ce74655819601a7606a80613a185121ae8c0f030403cdd1dec8b1a022c04688200212b814fc8d0e4344232ac0cb00caa0673826ed10b6085f08151309437d245891aee056606bb121e883c0f468200a20f8109c0468458d82c680f348f37497c013710ce48ce74655819601a7606a8222104004977044411a7686a04655832d80ce4065a25cf04150815040046a721aa11956065806550339c081484151377060408cd106288cf025d80f0a8474048da10791b1e8d6f0d7909aa090c84b09137e10ec480d81be921ac0d7706bb027dc243c8b1b058d015980f348f374961a18040c288d4e4655819e42236458a249a458a13ee12a6495904ad40f0a9228425d04ac1098006b603600435824ac48d60a380f4648f1078e82e421740957435ac255a120f1e8d04014260813000824878544cd814703c7410050b908f46493f8490824fa9285436021b090d6c06b906b5837bc0e0a06ea070301761234604c102f302f380824863044cd810a80c4a078e42b4214490b1010ba4341232ac34d44358249a473619560659069d81aa48884176424f811b8138d040142e4212e824d286c0436121ad80d720d6b06f781ba80bb0899e05f38104910760568430101620899c10050b9090d6092b22668133c0be6077b24649106c041246b5a1ae10d6c06b9038083838234605a818cd05c842ec21be91aee0d76090f22c6c0f34860122670b8f4266043841dec8468489182c68173e8f3748ca069e8657067a820022e3d179e099a026702e7d1dec878e434f232b8197e067a068311ee82e4213002266860403cd24518163605d848bf921e8260025fc0bb0899e0825101b04e3243581b5486b606b58434490f41a250c2886590d5304014234211a5109c119e082505f404fb847401dec8f4648fd2483d237011e2088609c68200a1721237005a808f1047a5138c878e44cf02f980a38078544bf810491ad686b8435b01ae40e020e0e08d18c6685c7a47810bb405dc0200247880f1c91ea4655832f80cf206820884813c50a228846114d0cee13af040142e4247350bb0842806f7a449048d4266c099c4736236e8cab06a382e3d1e8c85f645e7817a00bd211cd42792266c19ec878e432c0341c2894133013340f464200a1721237005a804e3245880bb084c102f3010491ad686b8435b01ae40e020e0e08d18c6782092112049bc32b819de275e0b504592171e8679069d82e7d0bd00bd609e511a30a910b8f46872343d19560cae069d8197819de0b9f4447818084ed424dd115c44b218d48ca706530642880e06f9835b06c084438112422fa443e1a9c18522262276a195c33be0cf48cae0d3d097f026011818657019e888dc119508d2844c0278a19e50cf48cab0657035380d3c0c27430a243a4182c3cde0d721be60d7235ea0b602e3a082485d846bb235dc37d41e691a9e86040657033bc4ed41ad86f7c2e7d195634ee195c33fa171e8cee4677a32ac195c0d3b06a782e7d184e8bda22470caa4655865c84eb2275d0c08223e09c4911e22ad082e111f04014247237bd0df286fa435b01ae41aee06c006c701b301aec452a0802848e46d521b591b5c86b6035c81ae81ad60d96036101b240824891a448da1068896c1001171e8bcf04cd02e7d1dec8d3b434f232ac195c0cbb0677032fc0cf409d64278a4424111e8402114d09d7430a233bd195c353e0d048cab0cfd04722165048e46cb01b68126e8a6e13d70cab0d05091b46f7a1ad86c741820184e84f246a7232ac33cc36a920b886b61b2d04c402660442477b437bd0df286b6035c836380d98091a447f093788628b8f822481e6913ee418a0f1c851c0260078584fb03058279410050d8086c2480da1ad80d720d6b06f781b200dac10ec048d2246d09c4841c021404128200a162021ac907003cc21b010d6c0def08760427c2114104a0b908bf602fc05d885c7a163008b0079a477b218040c102e7e0b18409e11560456086c23bd91e6e8679460b032ac1a9c309e089842fe0c042e7e0b10058902c503cdd204e1e6a171e8b1a058d83cdd0f3490ba434d21a7119560659069d81aa4184e86144607818045cfc16a07a34162085d422ac08ac0ef6479ba30584f3c2c6816360f3743cd22db80b602e1e0d8086b61ad7093742540465831a216a816ac17160800843c03d201029195e8658033610a3831a218e00c72249e1ece0798124f05c845e309868200a4250123686c84364a1ae40d7406c206eb011a5106e2b5a0802841a041d011a520f42b5a091c8469423421128115424de0802907f048d21b210d9286b9035d01b081bac04684427856a8200a10980852046842b521b090d721baa0b9085f905f705d88200a1b001b1c04684213091a86b5a1ae10d6c06b90360036380d98091a448da123908d28468449d012a049bc16280c08185216360aa715ad05fa05f785d88200a12390dac8dae435c81ae80d8406c9048d2246d084c08fe0232a24e849bc10051b1c0daa048d2271909c08bef0214010490b908d6b46bb21ad81aee0daa037d027190bf4176208028d6b036c01b68082484e404cf822ac4f5c112408e81030123705a80f3105c846c72363d0d6c0d6f06f781af00bb08aae083d04014247211a108d2845604578112408940412449ba1ae10d721b320b9086c0436121ad80d720def036b0271909c08bdf05fb05d8820021e780f5807c120110400476f81dc41dd4040a4493a32bd0cb019b208008caa066b010290f52249e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18148 22243 == neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18148 22243 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), ⟨(sz.holeEC 4 (by decide)), (sz.holeEC 5 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 16 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩, ⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scStep1C 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩, ⟨(sz.scIncC 5 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 7 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 12 2 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 15 2 (by decide))⟩, ⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 2 (by decide)), (sz.scIncC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 17 2 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 18 3 (by decide)), (sz.scIncC 18 4 (by decide))⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scIncC 19 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 19 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96)) (b13 : f 13 = true) (b14 : f 14 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b76 : f 76 = true) (b86 : f 86 = false) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [27, 28, 45, 65, 72, 85, 87, 88, 97, 106, 113, 120, 128, 153, 172, 193] := by
    by_contra hno
    have : (neg 13 ||| pos 14 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 76 ||| pos 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 172/2=86 by decide, show 172%2=0 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, false, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b13 b14 b22 b32 b36 b42 b43 b44 b48 b53 b56 b60 b64 b76 b86 b96

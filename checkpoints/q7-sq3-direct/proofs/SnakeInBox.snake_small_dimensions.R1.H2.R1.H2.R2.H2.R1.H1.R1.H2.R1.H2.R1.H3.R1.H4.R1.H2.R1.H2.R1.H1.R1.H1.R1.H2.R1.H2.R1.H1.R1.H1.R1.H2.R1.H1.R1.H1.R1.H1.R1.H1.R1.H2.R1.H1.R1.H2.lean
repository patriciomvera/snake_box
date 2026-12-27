import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 1171471) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113810124955783)))) (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 97316511015053) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (leaf 30238650327047)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628003266567) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085293949090)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489))))) (.fork (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 57727112241161) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61027123585067) (leaf 61027123585063)) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834789) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702591025301) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258007)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 135802102669463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117023)) (.fork (leaf 4362592317) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))) (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992707948676)) (.fork (leaf 43435608825863) (.fork (leaf 98530627489893313900199942) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))) (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 57730333745223)))))) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 128107668906181))))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107668971721) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 50033081294923) (leaf 99740291233316286277107722))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59928551710789)))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 59929625468997) (leaf 59929625468941))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945543) (leaf 113813078204559))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 64327403610181) (leaf 64327672045637))))) (.fork (.fork (.fork (leaf 51132995510293) (leaf 64327672045589)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 122610110881943) (leaf 135804250415255))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332690018385))) (.fork (leaf 53332690018337) (.fork (leaf 53332555800657) (leaf 53332555800609)))))) (.fork (.fork (.fork (.fork (leaf 53332555735073) (leaf 53332287299617)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 130307497681061)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147498100659037338361987240) (.fork (leaf 147498100659037338227769512) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 62129856913457) (.fork (leaf 62129722695761) (leaf 62129454063665))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 66528440393833)) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599019) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 17114816731) (leaf 17114816699)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 154147487882384119948886206) (leaf 154751987681179281534091488)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4505991) (leaf 4407695)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4489643)))))) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))))) (.fork (.fork (.fork (leaf 4555191) (leaf 4473273)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063))))) (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4522451)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4456937)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4588009)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 12080341044)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 13422518344)))))) (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37716295688) (leaf 37850546188)) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38790381618)))) (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39461732434) (leaf 39998783592))))) (.fork (.fork (.fork (leaf 40133034092) (leaf 40267268206)) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195)))) (.fork (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 44297167421))) (.fork (leaf 5456447) (.fork (leaf 5489301) (leaf 5538459)))))) (.fork (.fork (.fork (.fork (leaf 5571231) (leaf 46176444995)) (.fork (leaf 5653161) (.fork (leaf 46981849669) (leaf 5735091)))) (.fork (.fork (leaf 5817021) (.fork (leaf 47787254343) (leaf 48458424905))) (.fork (leaf 5915337) (.fork (leaf 5997267) (leaf 6079197))))) (.fork (.fork (.fork (leaf 49935000141) (leaf 6161127)) (.fork (leaf 6177513) (.fork (leaf 6243057) (leaf 6259443)))) (.fork (.fork (leaf 6324987) (.fork (leaf 6341373) (leaf 6406917))) (.fork (leaf 6349397) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2e35b5e80b8d68a56073501d480ef40ef707b781ee00f7c07c22ef3b70f4b8d68a56073501d480ef40f6f03df01f08af8a8ade2f0181e310a52052603b523d7916dc3e482bbbb1a500b3d0212181e5d412e35a1da9149c0f5e6e35a29581cd4075203bd03dbc0f7c07c22392177b90b3c05b420c7906187c5f31feb8d68a5603a901de81ede07be03e13c2dae35a1de81ede07c22e3a95f1515bc04652e35a29581cd4073603a901de81dee0f6f03dc01ef80f840f862ee2177340f1884452bdea2d9abbbd71ad14ac0e6a03a901de81ede07be03e10303d921d71ad0e6c0ea7077b81ee01676059e059f03de91eeedd2203c637629085c044411a2a1da91b1e86c8037882da8b8d68a56073501d480ef40f6f03df01f08af865c6b473501d480ef40f6f277e219a00d3206ba049ba323db8d68a560297014c01cd4075203bd03dbc0f7c07c22c6a0d8740f2c89db450d01160099027debad086012ea0971ad0ed484c102da02dbcad665c6b452b039a80e6c0752075381de81dee0f6f03dc01ef80f840f8620c7906187c5e4c7f02b483d792ecc8917036e21b201b1e07118ead5c6b6ea122a7c14340796479db75280ed48b6f2b59971ad0e6c0ea703bd03bdc1ede07b803e103e18a9e48dfa46ff21b201b340d8f036f09a982ecc0f4f5af00f5eae35a29581cd4075203bd03dbc0f7c07c2af895d2d45b5171ad14ac0e6a03a901de81ede07be03e11538c33c65c6b452b039a80ea4077a07b781ef80f845a6db8415c6b439b03a9c1dee07b803b521304b8fc86c806c782dbebe0d5accb8d68736075381de81dee0f6f03dc01f081f0c09cf050d81114af7a8b662e7fa1804ba10076a42608855821aa8796479da1ac133cf723eb8d68a56073501d480ef40f6f03df01f087c913beaad665c6b452b01de81dee0f6f03dc01ef80f840f862e402247cb9ae921a430501c450d903e48036c837a81c7c09374647b71ad14ac052e052f839a80ea40ea703bd03dbc0f7c07c207c302538193e408420af818e6bbe41005126e8c8f6b59971ad14ac052e0298039a80e6c0752075381de81dee0f6f03dc01ef80f840f862e5881e594260045818678852013ee846c42680267c08c414d742082363d0d903d15427103d797c910212b8d68a5603bd03dbc0f7c07c21f179063c7c904186079da24d9b8d68a56073501d480ef40f6f03df01f08b9320a8e453d139d4252571ad14ac0e6a03a901de81ede07be03e1029a881091b06ad665c6b439b03a9c1dee07b807c3152e4b8fc86c806c781c44510a2e992aed8f5eae35a2dbc3b5424dd191e8c4605cb971ad0a5c0a5e064f819459eed71ad14ac0e6a03a901de81dee0f6f03dc01ef80f8570f6b8c284c2072b83a3c1dec0efa078383c3cb5e2471cb0830401449bb6f5d103c088e044b0225c089804a8039401cb01cd60738073f83a1c0e8804a62d7881194b880842e2e2321110088a072a4397225eac2fc39d9167e566f175395cd5110e1cbab87a57ca456f5c3a84bb025e8b0ef5986b83e891f05b715dd97c905a6d059d81678167c5c2f4607dc2083972286c08d886d646d7a1b201b2e0711037615acc8cc0408403992399d8170da963cc76142191e8b97039521304b80686011ba6a2cec0b3c0b3e046ba39ed0e7886d646d721b200d9407050388838181c3e5c06058d22c6d0cb417120bacd6b3057533f6ab5996fa40e5c8a1b02948cbe10dac8dae46d7a40950d9006ca06cb81c140e220e060376013c1b60885d66b5982cec0b3c0b3e073db6f7839e4303cb7be8b47046ba36bd1b2e06fe1ba6a16786d9639ee6d901cf2b7b405e642b5017f859bc17590ac405f116375bd4475703e5ac3943239b73485dc05dd031680c5c064c064d01d080ec0076203ef16e7408ca5bb544bd068210ee08cf6433e219940cd00ccf2a67210b8b75a26f7422201f49167e0b675c315ba903ed36bc00fac8b3e157b35339b74e0770537ba11100c101f4a0b3c5ba355ed5ba444e788b0d72ad547879356e7c0fa4d54306078f26856f01821f63c1424142c0546af935b3f2d7896d711676059e059f02cfc0b405b6a2dc196d80b7165b8a475d16e1c76f43a9adb456e1911bc074644bd5b7fadb296dfd12f56d8e1c9e0e7e073d36bb873bd5339085c5b7743af01f241dbcdb6e2c2f8791adb9a1d580f8adaed1f1d5b706c2f81d1adb1d6db540a20445b6c30f1f478f23a5ad7741d201e0d6c5e1ef607bc6d770f7683acb6bc075b43b6db5dc3b6a0fa16bd20b700ebb07d7b6bb83ea55cf4b1965b482da7a1cf80eb807c807cfa42ed0edcd5430357359f03c8424d9191cdb49452b814b00f6cee960b695dda0800881a04c30261c09880e56074701de40f0559ee123e5b2e446f0393c0e900ea603ab03aecb5e25b33459f962683ac559bca99cd777422202dac3ac55339085c5b284284828580a8d5c020800db12440d02618130e04c4072b03a380ef2078207830203c176e5b172aac225dc097962320b3c0b3e02d001e01b5e03bfab6068e6e03db01f200f925b0742cf02cf80b400f8e6d7807c5ab3795d6516d693560b6955f208ca58a002220221c8ade3e771f3c8f8e8a974078e460796bc91676059e059f03e79b5da1f3aacdeceaa0a8d5f3a163e05a2058316294a99c842e2c739655515bc0445022201104468a887b06c7a1b251b2c86cc46cda1b200d940d9706cd01b380dac0dc6037401bc41bd40dfa0381036dc1b9c06ea070d01b801bbe0722037a0385c0e281a462d5016b040edc0729076b5a9d849b2323916dc5ab542dc816e80e7c075c03c101f201f7454d50f2104006d5816a7108140742b55f0e6eb4cd0400449b35accb538888f0224011241cb6d8ce060793e7c95f809db4264169eec66c1de40ed28b6eaa4b05b4020023239b5108bba062d0316c0ec00f2643b821911181e0d7a46bf235fd0cca0669066b019901a1e067a550356b32d3a969c81d8e274b460793e7c95f809db44ed21320b4f08a1a022c1636d14dc98660ecc84ca2c680ece82002205c9e22dd3ab4d6077227888f8bc4c5e8ccf4d04cf08820036015130c098702625542820035acc154e055402ab02eec0ea807b603e60101408100bb6078d23b59181e0b6e2ace29b280b4c07a847e7369050a4a0f5f43cf224d914ec04da04ed21a150d0c86650667033d86bfa86aa0483d4e4849ba3239ad665a27450d011604ae28a6e04f3822d8118c59f85303a27dd09528665065b8132009540d7703600193913b6b6651bd9297c4687c24dd1e5cd9d6457b015e00aec0fcf43f221f950ffc079e47fd03fdc0ff407f807f701fd81fd40fe62cf1a28d8b0ba04a94cb7012a814de59f84332835dcb4048678433d219a019ac06ae06bf8decacf84323dad6604944493a23ac090419d545c38329d18fcf4fe19dc068506bd0125113b6b215447581320dea432390d801e21032722e99187c05be0258a2c7911d60610024a2cc54314c3d7d0a2004e4026d03f1913b487ee4342a3f7d0cca07f1068d814387e3d67341ebea6c443cf218e814ec04da0322a4c89ea4c24ddad660a3603cf366e50d328d364334033580cf00d5f2c2e815a4092889274254a65b811d60482266c99d5849bb669d1ab486ae5ac1219940cd004b2067b019e00d7c04a96cba21251642a8a6f084a823acdea424d9126e85d66b5996600b2e885790577161740952996e0255029bc996404a442f3229e817ee05b042d7212080b8a092745d3233b90cf0867942df019940cd00669058f233fc0d740d0f0308025b913b485020c530936467b233dd0cca0cce0677035e80cec04944493ac855b250243a126c89376b59961740ad204a9457ba12a87a2e84a4463f829e80b6085ae4547212080b8a09274677219e10cf286650334019a419fe06ba0687825b913b689da42815851ab5f165390f6c07cc07c3a2cfc16d75606126c89376c90a273c4da488871f638363d0d928d9662c08f9e47cee58a722b79632cab0086c803650365c7c5e4f1120c31063c40a086d606e701b80092889274d2301208b24e04a94255012914e943d02425a4161849b212c8118c04a46c6489d12c5dd64710e8407d2479321821ae84f9e47cee58a722b7964587c741e3a181e2ea715d3361400ed884c1135f3630cb1700d8f4364a36590d9006ca06cb81bc41b9c06e006ef816d07c5e4f9f257e0276d13b484c80200224ddad664c7f03d836174095284aa2c58a279c1e7ed8ca04db826d8151cbf1a029893c0c56b0081b42650f2f831603a180ec20f0e03e083e681f7645774222811101e4ed85f0ee356b3022088d1510f60d8f436401b59b375538c6c3a09db6c2b89da84db026dcc27428681cbcd51b1cbf0b3fae7d0a7a1e7f09374255014d009528f2f4463585e8697a1a650cca0668033201ac01a1c19e3b0ed0a8e45d3214e9537c35690d5c86650334019900d600d0eb0ed0936425229b6419ec867c4332819a00d0a0ccf03595876877da2cfebdfc25dc0978097a2c4fa1db9b1355afab13287b603e001da58ade8444a99d588c46472316818b6074203b00427119ec866506bd15339190e8c0f4def09366a67210b8b0f8844404438f9dc7cf204a4467b219940d0a2f9c2b37a2cfc0ba2fc3aae7a8ec7039481d141dac05d18d25042e04ed2276db0b43cfe154c0e6f03aa81df01edc07ca07cd9619912f40546076bb57a6be3d5f38af8ed5ed6a67210b8088a0f1b4607d850850d257182e5023181236acc2080089b604dbd3109b2782658a9de05de454722fbc09ec18a608008b6e277e33c449f3e4afc033401251124e89da44eda1b08105e04262781881b8200a1759098404c604c70263c1cae0e5a074781d241dec0efa03c201784178c57f207733604caf9e8ade060796058afec0764426082dbc8e48324342cf01e050b683e2f20c31063c188c4c7f03bc25d990dbc8d9a06ff038d8182ea28a085c35e52c020764854d81538152e57d042d002cec0b3c0b3e03c0a3bfdaffc842e1af281d91181e0b6e27cf8f8bc9e224efc43344f60abfa81dd1181e57f603b2229380ef0c71d1dd70b6e9ecb09375b29a1295b2b4273caf9e8ade2bf2214a4149e567e03b223bb9aba2c6941f2401678167d1982126ea1bf050d827791bac86ec43640365c1b7c0daf0d2315f411676059e059f0236d0f028eff44630d004254c16d2ae8cf8e83bf41424142c0eeb039857c99f1d0e76aa67210bab8041f11167f58267c741eea6c9e8b6a2a7119e38200a130492a439580ef35592126e89cf2bdca253ea67424dd191ed4ce452b014b814bc0a5f073501d480ef40f6f03df02538193e06512bbc21678167c0b3f02d003de91eee87ba450d95e7d0a123cee188c0b972b5995e40abb486fe6af0a365c831e8df6072702db8198e076a42608552862302e5cad66060a090d21c450d9006d906f501be81c7c07260663815490982076a45b70f9200c72466007a7a14610a3284d211fd05b42528557c820035db1102c088e039d35dbd142d5dbaaeda55431cb709cf6e5b09366ba9a273c142c56092bac92945127c3b614677219e10cca066806ab01ac00d8006ae035d0678dae8d5acc0e70075403ab01f241f355672ae9c873803aa01f24ab003c6aae92ca50439401d29aa863abeae8e8728aaf90400449b35cfdabb288df023801d159e233dbe0e95294615bd5cd612f40546039483b5c1d8e076903b701d92b37d5c5416ce57282b9515c440eca8f1a03b901d281cb60f178ab104c2077d3e3a850b15c8109840e57074783bd81df4530f0ec9571e43db5581820035675130c09870262039580e580e8e03bcd67b83c101f204e06567f0edd0b672b8721eda2b7c1001ae14840a040b3e3aab59955907c748aa6039c01d500eac07c907cd155a6b3cd5ad515bc0b3f2b7815b9509840e57074783bd81df40f07078783b9994a0888702db0764852b039a80ea4077a07b781ef80f84078c65282221c0b6c1daaad7a88872b6c15b810fbd5b3aad9c85b8073f03ae81e0c0f7b03e495b3c76f422380e50072c073581ce01cfe0e870395216da528416daad2c32398b0256be2b61a316818b60c9a03a101d800ee0af640c893e771f3c915d08ade5564ab010fba7cfb0f1a03b901d281cb60790079303c5c16cf29460f1284451e7f05d64647a2f1c0bc805e5060d81838183c0c1f0329032980e800741075f03afc0f0a0f7e07cb83edc1f7e0bbf064f15a411676059e059f02cfc38c087d947d5a1f450a100a160d22a11143c955a19142c0546252821e49a99c8887022283b7d0b6c1f46acde3e3a03e8b5339aaf88b6e02220edf82db3b59829482db83b2419a190bc203c176f5562ace856762b37d59c859f9550c7c3d59c816d43b5aa99c8b6b02230f878200225d812ee04bc04bd159850e70075407b78101408100ed66a67210b885bd58f1aca487520d04233d90cf88cfb4332819a019ac06b803590361833c632501e7756400d04233d90cf88cfb4332819a019ac0685035c01ac81b0c19e3062bac940643a842e039854ce839401d15a99c84447cbd5631446f01ca00ea40eba075f01d840e94874542948f8e5f2e4682119ec867c467da19940cd00cd6035c01ac81b0c5611439b03a9c1efe0f8603c621da90a520a1b044391a4941e610d521f082d9816d60f7a4d0283ddd0f7487964937472c9f1d1582d4d4a54ce486a8c94039841ca84e97533a154c073903aa83ab80f700f962afa225e834108cf6433e233ed0cca0668066b01ae00d640d861dcf2678c64a03cfaaaf8d5e86af6216d85df28ed74217378eaaf48ed785b503b5d0f88844486750f1b6af12247c16ce07c44223433a85b50ed794508f08079980f3b47af21e5968383d3e0b4353caa99cd5d503ac01f12ad1c1118aba445a3ab4345a30e55040142eb21318131c0e5a03a483bdc0f0855ab1b96af8e80efc8a1b22d181d910a5204c104ef237590dd88dda43640365c1b340dbe06d781b78ab680b6f20b10b4705a303bfd4c26878150f9af170a9a031e71dd7042e2ad303b99a61e2ea74d7b3e3a437f4a516ad055a183e883e9aacf43b7aac04c1d90c4ced660fa156720c10ed660800d5802528a2a9c0aac0405020401760176c0f1a450b156041f0e8c0f295cb0d08085c558902220ed686472c1d95ec80645432e019390d80bb851b0d5577191d09cf2ab4950adaaf43b59619ac297aabc2d175f6dc11147c3cd17460f6869e469fa19940cd006c0035701ae80ba885d5462ba31590cbc807e0a1205442a15b172d088b15fe0800881a026102618130e04c4039603a380ef4080f05db8df1caa9cd55203b935339085c0c0f574d54ce559fa111816d63beeaa8407726a67210b84dc88445172b8c1d91df6aea521a13ee28222d4ce849b2273c142c5526459f83beda99c842e022203b1d5f38868546872343d0cca06680334833d81a2e0d56034c81ab80cf2092767828129112ce096687e30c0faa39073403a881ed80f800f17450b153e1101c2da85d2a8ad6566c275e191cd510435821ac50d6486650667019a00d14068c036154d286472678caa048542053d954110c280c2603272940d0d829674a08504fa49ae54dca721017799f96868a468b21994199c06c0034c01ae6a70434bd0d328665033401ac033c73bf20afc8afb42b13d8485b50ba549df88668033e034b80d5806c229891536da99f50165f3c129216d40d675ae9271f864722a399c840a6a6d3136a10c530936464734c48174c8cbf025b0a7eaa02a2e9933b2678e41cc341e0c9d0615490b053c4b7509374647b50ad0b7005bc05bd02dec1cfc0eba03af03c181ef607c907cb01f700fbc0fbe0328152bd0a123d1a7c741f4208028dd6437621b201b2e0d8f06d78236d08dc84625261548e43008303c21aa86020302030380f2286b0435921f410cca06680336035680cf81a082a4da2d9816df524e0b6854934294952586da90a5e0b3c07d8450da923876f31a507836859e059f4efaaa2181e45a8d405b423490db207c90374c47d522cec0b3c0b3f02d001f610fa08a1b2a38b1980810840b807b3a15a45246921a43892d04d0d94048e070d0b5e876f214a40982126e046da11880ad2cfd216cc46921b64106187c903e2f27889063c6e98859e059f816800fa0d4346a2301001126c8c8e633010210816c418705473511057800536424a33dbd093852d9421093f48121c864e4675a32e9e85c349d8ee81a528d823d1a139e05b423490db20830c3e2f27889063c6bea372d43e8216780fb0d4336a1902dbc76f550c59ec53bf21dbc84c1263f815a41ece8a4e67c90936464731c6ca70685b902dd02dd81936073e03ae03aec0f0407c803e503edc1f740fbb024f012840f20be7d450b0303c15bc5402459d82cf80fa885b42a0281db9a7f48a8705d3235690cca06b029dbd3d384bd13bf1339c2e9aa80053fe0edd097a05b7372d848f94fe9150e05b46e5b046529eca29380a500f6647aba16d0a7e007d4459f44708583031ac0c8c8d7a46bda35f90cca0cce033481ac00d20069c03550336c1a1e53b745aba16a956c88545047b0f2b4a634275ea7600b6f223a22d1c0b6853d007b32ed650b3d4e1aa76e854529d9a35e91af68d7e4332833380cd20664067b01a201a360691068b01a400d540d0f29c2a143918d635f305aba402111d6ad02174c86ae433401af80c8a8646431e37f0835821ac50d648d6646b3a1994199c06680334833580d0a068a068f81aa41ab40692033e01a241a3c066a29cca15140b682e9aa71a850e5af9840211434447303ea22dbc4c9488eb02da031ac5abd11d1168e538507b334e190b3c05b40ba553131f5f35fb426d07a2849b23239a61c8a570296029680e680751075301de40f6c0f6e07bf01f000f82093b078bb15bd142c0c0f056f0b6ac0ed2d36529b403dd9167cef16a6360b4729b207bc82d02d52826094d25149c052803d723d39a6a8535546bd235f90cca0669033201a441a1f4cee0b68edc6080086b04358a359d0cca0cce066b01a141a3e0692033523f182da0ed65a67486b04358a359d0cca0cce066b01a140d24066a298981eb931d6d7ee721e8d7a46bda1af91afc86650667019a00cd20664034881a400d320d0f1101a1740a64085110bb7231ac499808f603caa8fb414342e4d0f5d0b6f0ce022f9c0bbc8634839b059e778b04004274010881374043942ef22099e06415a6918424d96da4323a5198177a6baac94e191cd2d842ee02ee80c580c5a062d831780e84076003b103e6c1f7e0c96079322858181e0c8746bd21af91afe86650334033580cc80cf60348835580d5c067a0d040d74155ec8b3b02cf02cf80fb487d6696da16d05d0c0770426082dbc0ad25230243523da9158c24c842414767884e217200b689d220800d0a8455302a9c0aac0bbb073701d500eac0f9707cd01014081005d805db03c69142c0c0f295c83e1d167e0b6b183da1a791a7e86650334033d80d8006ae0d0425a4856f016d0a54a07c5459f099a8a54e43c64647225dc09781a085051a401563a406651f2ba35e94aad0f0543d86822191c8b062944225dc0978097a0d04240151dac8cfb433282d1c19ac06b806bd036180c8a8646694703e390b3c21ec432a8c578647231980c9c8c7702b4948c07afd4a0d18cc0b7f03232ca002d543239a4a0064e436021b050d848d864332833380cd00cd6033601a080d0a0d2f06ad01ae01af4069206ab81af00d1c0cfb0322a191918d6050e292ca168018f4879e449b229d809b40a8e546ca27691474899e421ca14d0120e1292126cb44302ea2315918f485c852dd012d03e18f9ca196e523807c72168408ca523607afa31dc0c8a8d7a435f235f90cca0668033481b000d5c0cdb068789691a456043904ed213683cf416780c3cc7f6163e0569291803b59a452d22b4b1304c105b78245c90d48ac68ecf091f285e015a4a44c8c3e0f3d517e4332833fc0d100d170363142fda2a0d0bd0259014f813cc84f247afa198109e8063a28e4a2a7c0a92054c054d948210dac8daf43640365c1b1e0711037f51a08200a24dd191ed1ce28f4a22d808c44db9050721364148e86f646f721be10d9006ca036701c080d920dbf070b01c840e1c04104254a1698194e8ac605c3816c90b302c6a126e85d6446ba1158115e196e4254b32091b7e86e0436401b281b2e06d90374037a81bf4071806d3037b81bce0e26047f0216d0a4489c728d08a1f82410123812dc996e045b08d794af0ba5c79a251a00818a9a0d0a940a9a02a7013001b7c8dbf437021b200d940d97036c81ba01bd4071806f70379ca35a84820247025b932dc08b608d905d668aba148909b20a1f4507222d808d884560cb7223f8138e4d956cdf0401449ba1759191e86d646d721b200d9406d206df01c801b8e0deb07030691809528ca74457814e4170e04b1447592cc40f508525023f0104108c4048e042da271c0bcc856226590afa8647233b80d0a0d2f06ad035a80d700d7a05d3218a50c8a864642df016a40c200616431d032ec18ee0631063593dbd151c8f5f43d4212080a6204f602928275d09b2515328aba1b591b5c86c8036501bd85656e2622062a68342a50ad406dfc15400a922b5071310936449ba337c1a0e0d170363142f41ebed0bf4259014f80cc0863a289522a7c0a92079e507321411116c0966026c944c811ae88af0cb7212a5091c0dbf6871085b849ba323d0dac86c806c7836f80e40510ca1c309374647aba5ca21685be05d32356d0d5c8d5e46afa33380cd00669066b035ac1a1c0d76069b018a5151c8616427b0275d09c0a0e66872a1b590d900dbe03900c93c254c1005126c893743cf283990a0888b604b301364a1ca86d646d721b61a1c286c8036503668151e054802a502a581b7c0dde03900371c0de40df70254a22bc6cee04b14797223ac966207a8423f01041091cc51e4d06d0b146dfa1b286d341005126e8c8f436b236b90d9006ca06df01bd80e400dc70d23012a5194e88af029c812c511d64f6f4677a19e1199c0668035501ae80b5886294318831ac0c20389843d422a7808fcae8a6b042748200b053c8e410c8e42e602e3c1974064546bd235ed0cca0cce0802a1aa97cec22d8117e88be4236229e80a08996e426c8123842dc1001191cd08f44c30261c09880772450b0303c51b286854687a19940cd20d170360035f80b6806454323231980c9c865c065d8141077541001126ccfb542048223c089004490727839bc0e800e86040301018127e0e5b5f3ba2858181e0ade1de2a2cec0b3c0b3e02d0039e91ceed04644bb025e8150e054502e8817400e52be48273b810e4a0b2504e45b7815a490d48ac623b3b2511122e0a1a07332397d1cbc8c77026d027bd0992f54e18cc064646bd235ed0cca0cce06a781a700d5406c41dc8c36186472fc4d0c9c86c0433281a141af44f9513b505b420c3139dc9e234102187609b70a0b0c8e67e4b40d10d7086ba4332819a00d6006c0035f0f31568601916191cd021435821ac50d6486650667019a01af406760361019150c8ccc5c0633024380c9ccf6f465d4161864733ff8a0105010280b019394bf806c04314a19947728f42a16fe0c6605d32f3150b9086680d590bae031a0fc4d798a8b7f033402e990d581722191c86482800a18d0798a8668068d4ff582ef2fd200c3818a69f9605de67f533fd118ec064546bd219941a2e20e61cbf0c8e5efb019390d8286c24667019a01aae3cc542e441618647224990928cb3127e90f87d1af48d7b43328333819d60d1b06a781a700d54090e428701694817c09ba1f2b016b116ac86560c9d06c04360a1994199c0d7a033b1317048742658184c13e60e5284c105b7815a490d48ac623b3b28e09288891602448245c1434196e07332397d1cbccb071af009ae4398c1001126ccf6e446f0237c08e0047103aa83af80ec2074a5f2f22858181e05b4278893dbc0e8acf8444bb0151416df3e520d748668068701af813b689da4323219150bd805f949e105f90c8b3b594bb70c9b81676059e059f01d391d6c8759535ca15a40db8c86a436402b18900f2c1e6e5a8b3b02cf02cf81d6c8759426082dbc0ad2486a456311d9d9470333442448d028115e0e97658392cc44d721d3a12f4249a8e384ef745b711a509ebc3e3a03c72303c142c4efc5f1793c440cd006ba036113c0d74341001126c8ade277c8dcb5830c418f1f240f8bc0b3c0b3e278893bec9e72849c27a01021011de0494449321084121c8ceb433b21994199c06b806bd01ac40d82f87e9df88668035601ae80d844f0567819e63849b212919e62cefc433401ae80d844f03456f40842330102d8830e0a8e6794a1b010ccb3c6608008c8e6784019394c5e8b8f05d333c5810368414278ca19940d6006c615c30f5a5f8a4349c0a6cc6c10f13090622eea24990d0285a97aa90cee433c219e90cca0668066b01ac00d8006ba9dfb0664433281ae2781c24d909389d820cc8866a4332833581af40d677c3f0d7f7c3f0ccf5b470c0f2022c65e8284828583c4c16d09de68b3e219abb59a529211949dd48e9643a322858181e35f505b78758a5cda2b789d144e842744adcb56b8e418620c78f8bc0a940a9a02a702a7c098204c004bf069191676059e03b2a3b5c0ee20edb476d2a4b81b7c8dbf437021b8552bc2e97036401b281b2e0d9a036b01b640dd006f106f501c081c3c071806d3037b81bce06f00200a175998fe056903b433a69116c046226dc83b3913ce041045630f4619d4807665b29a848009a805e6450f831fd4abc24d90bacce24273a817990948b6be453d012089c8e2a3a0bac846c422c0115832dc8766447f0123810b689c702f323b390ac44d901e8c33654767c303e73ed3a106e5a8b3b02cf13a0deee4285a73ecdcb56b8e418620c78f8bc9cf80b6f0ecb4c5805b783b5c0ee24e701db5068a63ba0d168647214d09c248648030a3ca3a6e4a12089bd84e68663f81da1091c091b32dd4e0d445b0231808c40ece66e521005126c85d642b482d6c9c8084aa0252229e8151cce4703b3228686780472c52c22d9b05d2e06d644f3810410d9014e545630135015f48bfa455d0a6a27210fc687e268b8f90e509b7061dce25849ba17590952ab8346df21b8108220ac603640365c0dac0dfa0381038781c4c472c1e8c21d999c4805e645f3861397e3409b623a6a29ec187c19c86cf7093642eb22e5c179c05ee058f216f80b888ba6432a1384809489e21453d02e3c0cca250344dbb67b849b212700a680a8e453dc178846ba1b591b5c8daf436401b281b2e0d8f06df01c140e2206d0070301bf80e344dca449baa1ad0802893742eb231180ad20b5a024702ce908208ac61e8c3302117ec04b019bf8c178200a24dd191e853a054781524152c04b805472d9b05d2e1031436b236b90db086c80365036681b7c072006e381bc81bee04a94457937290a8036770653a1d99170e05320258aae80767d31fc3b4424d9126ecd89422c01158115e076666dc936ed0a74054905472ae040a68f43297464db70ed108c60231196ea55421b200dac06d90374037a81bf407180818a15301d9c88fe19a7220fc9b200ecf66ca8f4610ac409ae028d218c40c8c8d7a46bdb2d250cca0cce04db81ac00d68184e42ef2309a123c1759188c109526c6097d428d424d996628532023d2e919b5f2f93181be37be0802893742b4931fc0ed0cd6126a3a1c450e248e264713a1c5152bc86c803650365c1b3406ce02a4815300dac0dc60375037b81c3406e0039101bd01c2e0d9b046ba1698118c04620254a10418edcccd9050fa11f8258c10051bf48dfb437f2f3450d9006ca06cb815240a980a1a06c781c280e18072025542371c1b5e076642d313364096288d74475811889663336e0802893642eb2323d995884aa025233465151e0549054b015006cd82e970818a1b591b5c86d8436401b281b3406d2038501c300e400dc7037901c901bee05a6266c8329d0962b677047581d9996620ecf423f010419744046203232216d0c6209c7565b040142eb333f115de0ac602b10179917ce3d3e5f8d01364138e474d47672104114f60c3e06c7a36595d2e86c806cb828680dac06e003b32235d6cf692c6349d040142eb22be999a486c806c781bd80e14070c03900daf80b4c05e642f713364163ca9e5470321c110a980a1a0365036681d9c876646d701b9414f408d74258a2a3908c405320208211f8767c323d0b7c0b8705d32329d0b8a0c7e0b65040142eb21b581b8c0dea0381040c58e5808d742a603b390ecc8462053d02a390a640a6a0767b32c80bcc8be71b5f2fc4d1bdc8b8f036502e990d920dbf02df0104108fcdb3a126e85d642f8017b817bc32380a35093742eb332090d900d9f036b01c08206288d742a48231808c404a955c1a36fd08220ac6036502be90dd40dee1b5f0179909cc0bce19bfa17b8148e88eb058f218e80b7c064546bd235ed0cca0cce06a781a700d5405a502b08b56849ba36f82b8f2aa2126c8c8e63b502a3998b88d7a46bda1994199c066406758346c0d2206b0036001b180d2806b423a6a192018ee25b50200224d909489e21127381981570c081b4312017794512063402b00bdb8323219150c680c6698530401454d82a780a900a9705b783b5c0ee20eda5e688a5785d2e1031436b236b91b5e86c803650365c1b6c0dbe06f301bd80e0a070a038601c800da006da06e381bc81c0c06f925fe0104108c40ad6261392e880c8c86454635818d018cc0ecf429281da118ee063c4a070937660f21160115e07664254a12301d9cc71d0ed10936449ba175916b4048e048d02ce9166c87684295212a58ed40511025501291980804b1451713021162e05621b38389882eb22be9163c8bf629eb05be05d322e3c8e9a8ece5f8d213680c78f51a0802893742eb2103808ac0ac625e332f650a4a0a3f0767b2f9c7a30891b05ad0cdfc095285e64258a2fd8170e97d211d6093742eb2323d7a3088ff65988246c16b404b003b32ee410c3205ee63ab093642eb21da1123ccba702b482d68096408c61e8c22ce90948c76a05fb02a390bcc853402f7027f83b352ec511d64bc10295211fa554424dd191e85250767a169811fecb3102b481294096007665dc8218640c300ca755a7bd3f841f32e9d0a4a0a1f1e8c2175966fe16d945fd02fdc29241da10a5484d403b331c74767410050820883f023102b58969284d9628f040162bb0f8e80ed887ce43c721f101f4c04c1050b0303c6e5ac18620c78f8bc8eec0b3b02cf03e7995fe4b67454d81520152e092e024b0ba5c20628410436b236b908c406c8036501c140e14070c03900371c6b9a8c8f4457812c50b7c0b8705d321698194e85c5056d816c90cc22cea0802cb42174b840c557020410436b236bd107e046203640365c0e14070c06dd824dd0b4c0916056d8c51d125e84d925a4819190c8a8c6b031d01ea50b6488fa4bed040046bd235f90cca066903320343cbdac152414344ad6079fa3cbd0f608917259712c1c125e88eb259881ea511f4369a2554256f446bc14c809920c6b6efd0936449ba17591134046a04578cd3995508adb036401b70125e88eb1a058129109640a7a0254a2a391b7e86e0453501b281b2e0da607130216d09b209c71b3da17990cca0bce035801b000d8c1e2102ef2ae1a3a6c10050db88dbb43640365c1b1e0daf1992841082088115894a72bda0d0a8d0f4332819a40d6006c07c7f0401449ba1759191ecabd441d81590083c4ad342448245c0f60c76a0547214c495ac046e54af01b591b5c85e6436401b2817ce0dbe03900371c7e3404a94258b1d35170e821214340f3f638e8f2f8647a24bd0db88dba46dda40e90d9006ca06cb82f9c1b7c072006e3836bc7e3420d963a6a15240a980cb725542c93c258d2a0d0aa0054902a6028681e7e8f2f638e81ec1122e4aa2255421b200db8092f4475823ec0f528c6b02990f440323424dd1b7c06e60254a1728118c12ea126c85d64647a12a808f804a44497a29e80db88dba46dda2a390d9006ca06cb814c80e22072003680371c1b5e07a9441f212c511ae84d605c381799569e0ca74310b6c7849b224dd08dc86d646d7236bd0d9006ca06cb836f80da00dc706dd9297909120917024a812a50f60883e425511da8099004a44547214c4096285be05d322e3c8e9ac1eb1f89a1b01137406650342a8d9849ba24bd08f808fb0254a1ea5096408c6084c2d73514cca4e693281002949e372d42a245cb859d81678167e05a0251383c6c0f240f27074b01e390eca8f1e478fa1304947c8ac602b4c8d2a3b3b28e0947485089289418f1f17ca37854dc9448200a8e29126c8d8f574ba1b20143406dc03c42ccd12ecc26b9025503c590f14b65909490a16060790618831e3e2f1ae391cfc867404014647a311893920fa743e723eb81db484c124f1210380ad249fa19bf2cddd152e0a4e029401b200f6287aa59ab327998ed40454023e036b9450e33b6436501e61158e041e06e381bc80e382b7813fd0549054d82868666287a043cc31c740f629766448b81b711b7486c8036501bd866ac86d01b5f0115008f91c8608dc87a0422a91c743cc415a493ae8a9b050d01e810f30c71d03d8a5d990dbcb39266672b8119f92cd7d149c052803d8acdc90f54c76a036408a1c0dac07985e4e08db82eb32681153e04c10260025f8348c876c43b883b6d525c0dbe46dfaa5785d2e06c80365085450dac07020383126a84bde856205630179957068bf6023102cdd0b1811b2080285d642b502b582db284104cb7017b8343e8b2f08d9492e07d301db11f3c84004200b2565081c0411022b1260868548a4e029401ec10f52c76a063582a390c8c8d7a46bf219940cd2066403488343c1036a3ed42892486849ba323d0a92054c054d828681e7e8f2f638e81ec1122e474c23a8a12650d900dba46dda36f80dd20de6037b01c280e18072003650365c8edc85a606e3836bc143eb41b047d812a5096285be05c382e99194e85c5063f0b5f8200b251115360a1a079fa3cbd8e3a07b0448b91d308ea28499420821b201b768adb02310f8f51b2e08af06d788d78200a1759191e9031574b8d0a90dac8410452701b2015b60462048b01c280e180e3f18a3a169856d68b5e45ff0198832052171914e0fb6247ca1588158c49050f4c1248d0ad80ad77a2f093642eb22bed2db28bfa05fb82f9c7e34474d465b92429149c052803d923d590a780a8e5143829980f3284a44b9d212c80dac86c856ed0401482f81041122c471e20c905d6454d82868498e07a143cca17998e3a07b2448b85d9918ff1c7e0802c8cb4207011580bacc8d2456b923800afc96d942f8017b867848a9b050d040f40f42879947ab31c74099205321b0302a3914f71d36126e8dfa437f21b201b2e0d8f036a836f81b5e341f446ba2a6c08c884a5676b057c59dca37f915360d9a19daa1b7999341005917e057c46fd237f93d3086c806cd02a6c1b1e06de11c504998200a175915ae056c02082363d1b2c86c806cb81b640db80dfa038107db10e02104f42c1017b8163688af199a0cf5109308528090305d64647a15a491148c5f0318017800bc4488e45630cee54be0ab890fb622a6c1bfc879c436401e951b34471d06c7836f80dbc29b01ed72b6b59cd81b201bf4db2e08028936643522b188ece8482048b01224666884105e8ba65b809540d8f45f3812910d903f1a036b11d3511ae8b8f029f022d812dc8cff434021994199c06b806bd01ac5f0fc10054be0b22246fd237f9153606c806cd0931c67f08d8f036f11d5956cc126a126c893743b883b6d0ad248334563011586772a5f042a4828681bf48dfb437f23b390ecc86c803650365c8e3a0d8f06df01b401b8e0daf03b42d06c095284aa0252229e8151c85320767a11f8107cb6ce426b02e1c569eae96126ec7cb23f8a1188900a86c806c781b481b7c0705038881c80903a25f0591121bf90a920d9706d78235d683608af0953093742eb2323d0ac405e645f38fc688e9a8cb70653b201c11ae8dae46d7a1b281b2e0dc7037f02bed7ca204a9429c94c184578163149d417590dac0dfa23960235d0af88afb43b323b390b180bdf238e85b650ed08bfa05fb01238166e885b61e40e0e8200a175908208d8f4364a36590d98ae97436401b281b2e0d9a02a482a6c143406d606e3037e81c3406e0070b83b390ecc857c457da16988e3a3d176395a1da117f40bf7048d8b3810b5c996e02e2870bdb6741005126c893742eb31e7c08208d8f4364a1b310d9006ca06cd01b580db20dfa0381038681c2e0ece447f215f115f685a60255022bc09603d176395a129111ae8be705fb8120814f408b61f8d016b98e9a85c502cc030f812dc858e5e8d8cff82eb211888efc057c457da2f7c2db28be705fd02fd87e34474d63c7a1b200dac06d98ef1314759f021208091c058c03b42235d8ed40c7706d7219150d940d7a436d01994090085117afd0dfb437f21b281b2e06da06d7823f9115e235e0cfc8cfe4332833380d6006c0035c835edf0fc17590a40852245ff04e6829e029dc83d705e2080285d663a60104115ac046223a8a1b200da4071123ab22a6c6b9cbcd11f26015f117be179a093286de46cd037f88e902bee0dac06dc0818a2a6c24cd1b306474363d5d2e86c8054d97d98200a17590af88bdf05630179908208bfa023119338200a24dd103e08e60473823a81d8c074643ac21d691d6e84c1024c21b710dbc86c806cd01c301bfd1cae1434d9520bac856912f8216c14d768bdf05fb96d9859f02858181eceae66fe5b6618ee19820db886c856ad35e06d2905b48d250401449ba273c8c78881f046f0239811ce0474072781d201d4c0756075d83afc0ec40ec623840f8e83ac42b788d2a074c4285016d08d24418620c78f9207c5e4681236581d198db08601086aa1ac10d628665066701a280d1846f0459f4335a14ba2cec189c0625050d81304125e8dbb436f2365c1b340daf06ed0236d08dc99c9427823a6d116c089a026401364141c854213ed3b4042cf03add0982092f436e21b790d900d9a0388837f82434db2e83d6193a8d2845a342cf02cf8810840b6206f1061c151c8e9b449b232390a840534025231ab80c9cbf13436021b0518760665066701ae01af4068c0314a19150bf2f81a126c8b8f061f02e997bfc8c761f022fc680cca0cee035c035e80c5286465f0fa27ac0b5206b1449323338120c0966034201a30137e14160a191a42142e05a0624f05461f179a0882da11a048d04075a459f0ed6521aa86b04359219940cd00d5a033e06821e2542c1a338414a4149e052603a323a790ea0897a22d1af49408f205a004932f65d7ab68a37053390788bb7519648cba0e9e6335a142474dcf9207c5e1a08214ba16780b400eb7633001d19098232f96ca9408420afb02da06f4267c14dc0a2f50f904f1830084869768087114389238990b3c05a0036401b281b2e0eb7436b01bc41bdc0ddf022c05ce912ec054a0260882b50e8c8e9b4277014240a403e4820420750a29ca14200a12050a050b81518150c054422f522cec0b3c0b3e059f8313c1e7c461503ca83cbd1cbc0ee7079b83cd80f38079a074b83cb80f30879954aa0f6fd5f2e3cd117bd8ba5c42a2852903ca22d988be41d9a1e7e85d64647b17e00f4a07a043d0b17787c4a845817bd85ce96cd80a9e02a402a5c0dac8dae44f381b200d940720039281bc813ee89fb42688186466a4179a0bac8c8f460d81838183c1ee21f57047906358f4942edc864644932f441146ef65e0f4845e04553039bc0eaa077c07b701f2886748b6e8b4745b042da45d782a73b5a8200224d9084204200493225b9316c1e788ba68782223790bb872f83a688b6445cd478701f062e5d16ec1dd409365c71a18080c0810d5435821ac94d46866503340df001ab4067c1281a1755171e7e6e0ef20f7e03caa1da50a5204c11c5483dd96d92ed021e740eea8b473e771f3c8f9f48afa85290527814988afe456f22c0916600ed88efb1daca435540b086b0435929a8d0cca066806ad019f00d849c2e08008c8e5f1d23038130c0987026283b1d0eec8eef4a392319c7cac064e436021b051b0c86650667033581a3e0692067db10385b582db83b643e1d16d715d20b68457422a623df80f8245578ae13e3a1f4d07851f1d07d183db03e1d5cb0454560f7456d43bc8f8e83dcd15a81d8e3e3a0ed90eea1f1d03cbd76b28601086aa816142562130035821ac90cca066806ad019f0789431fa106cbcf29729bb59848f91531126c8c8e452d0296c0ef207b6049d812800c94ee760800c53b4553815501f0eae5802b8a1a791a7e86a04332819a00cd206b60360035f876fa19161e7e8eea7c750c8e6008a2b7889c085dc05dd018b018b40c5b0317031780c980c9a03a101d801f360fbf02ed0325889f045144294816d06dc42af643008286c0982451503ed2a9480facb6df4357219a00d7c19126efa19120ee0897a05b70a68d0c88860106bd21af95ec8866503340199019ec0691035707768143644fd1a218db7c0fb487d645a33dbf849b214981ed4a92d115a04a4859d81678167c07da43eb2a55014363dbf574b8f34452bc2f970294885451eb4877045b3019111af68cce0355015a415f4847956290400449b311f8890044ba225e11309102c0946074302018080c44b8459d81678167c05a0073d239dd52a80a1b1edfabe5c44a8873144bd02db87a4a3e48021d3d0982002f9e888ae840c03b09121df1cc39581d1d115e1cde075588af0400449b31229111e0448022481128128c0e86040301018893e85b4050d8ed650c0210d54358a33380d180d3b06a7112807b3039ea4206397e0e52897a05b70dd31830c3e4803010181021aaae7e0359210e80cd00a1b1e1921b08685a0479104ca39e95f2e1cc67cf444575e31a14a4149e074543a7225e816dc3d2576c30740075f4457849b232390b7205ba03c101f200f940fb707dd911c80fa88b3e88e3446b02da017491ab48665035804355dacc2cec0b3c0faf450d8a5505ef62e9717cb8f3447b7ea15147aba14a416cc076e44bd02e990d5c86680635bcc582002f9e887c0897604bb812f012f4097b05438151434108cf6467ba19f119f686650667019a019ac066e033a01a281a8e06a906ad01ae00ce0068c069d835380d640d86221522cf80ba205d0221622a9c0aac040502d522d5918d623de6b8e44027c5f43fa2206b10946b8e440241e70400455302a9c0aa8055502ab02eec1f2e0f9a0202810200bb00bb6076b21f150a520a1b05a38a55071523442479722d986b6cd086880a8aa607cb83e681f1c8ed643e2a2d1a0ddcd71c880405b47c5f077c078703b1d4d380ee7477f214a41436e2a6080085b421f610fc087c2898702620203c117c0a071dd50400455381554080ac0320800a48550f72309c188e06021e0c817490b0a278542aa0b26886ab31a8200309e0877ac3cc44c381310879ac3d705a3078086472921543e68c2706ad219941a2e06c003272187a1c942d1c77f50f14878e05b4219cc29786cb8da785a30f8ea194b6dfa1df22d1c0f8a85b418fe10ce057090d820b690eb286488b1f21d4810010b6831fc21d622a9c0aac05d805db10ccc18ac861e06472df18855e193a41e6324258fd3c5e820022068130c0987026201df00f0a0f0e020201764176e43710763a14a40b68438121c8a87cd86c0be5406ad219941a2e30d81dd5438d02eaa17510b80f066191c8d5a46ada8a290cca0cce0360035ac0c9c8616430f01719448432390c904360077f30ded0c030d0a41d08d5b46670345861860ee742860badc426022932e750c8e45b70c7f086be864821b007b8d16fe0c6606ad2356d0cca0cce06a781a700d540561339b2f50490b30780f71a35691ab686ae4332833380cd00ceb067b033fc0d220d3a03508353c0d6c06c003630788419bc0d16034801a900d540d6b066d019e01a7e06be62250c8e531901755417006ae462ba19a00caacbea6f1c3b5e67568602030210ccc21aa99d978950400455302a9c0aa8055502ab03e5c1f340405020442b086af2c72c0cd23e7206bb0c568200216d04c5242ad5b6fa2df81ab48d5b435721994199c06680675833d819fe0d170348834e80d420d4f035801ad80d8006c6066f034580d2006a40355035ac0d880cda033c034fc0d7c42d9617790619154c0aa702aa015540aac0f9707cd01014081005d805db10ac0855e0c5658e5be72820022068130c04c503be01e141e1c310318892160085b6a66a46330c82c773486010773a22680a183b5a85810c8e5897864e820023239857c0580215fa261c0988077c03c283c381d8e8529050d81304858e064e4775230f986c499a918cc320b1dcd218041dce889a1098046e886ab3ab8200224d9154e055502ab01014440c85aa45ab216250c2a0c6b04ab0db78228c1805adb42dfc18cc928a0800c2931ae390a5d130c04c503be03c381dfc878060e02286c5f2e07764635811e40a2a8d1f434821994199c0d5b3db9093646472e00d784c435608008aa60553815500aaa055605dd83e5c1f340405020401760176c07c547c72a550143635b617cb8f6fd0f5085290635819191dac8d7b423ca4c98200210050bac8b3b02cf02cf80b40424b455302a9c0aac0f9707cd01f151f1ca954050d8f3445f2e2f7b174b8f6fd0f50a15142a7014a416cc11cf476b21b590d9006d202b482be9158c05620635811e4082085e642d621188138c085b60ca06aa9ae3906e0838005b4848d056043c5418620c78f8bc191cc2034324108d121aa86b04332835e8842485290527881391d9e8c77063586448647308291af48d7b435f21994199c066806a781b180d540d6b035d108750b800ba6465f832e80cbc05a50314af7f84c98185a126c84a44f10814f884268c770330230f8842485291d9d204e1dcf0f8410ee28fae47db2286c09820b6f685506464322a31ac0c740c7710270ee7a0f8c323983d6064e436021b090cca066806bd01ac85e8490d5031d019197e26bb9e0635818f0409c3e1043b8a3d6d1ed684c105b7ab9885bf83198174cc1df453582a3983c4064660090d7a8627043554712f21a080089364252212d8151c8a6720e6a19941a6e06a906bd019190c0810d546b3219a40d5005a54cb3040046a781ac00b4a10d50323235ed199c0cea0355016a916ae841811ef077c078703b1d1dfc878054aa014a41436f6fe0800840142eb22db883228986026281df01e1c0efe43c02a55014363dbf5e688be5c5ef62e9702a701dd9239e86d64364015a415f48ac602b1031ac08f2041042f32145508c409c603482c51d199c0482067789269f241061a0c6434bd0d32c1830d354084205b1037882be416060b7c17c86ad21ab91abc86650334019a40d6006c0035f035d9f0fc323982f0c129465dbd0b849b232390c9c86c146c32333819ac0d57067dbe07849b232390a7c04b604b3819390d8086c24332819a019dc0d5a1e62a24990b522e9a7125053e08008c6b1e92811e44d9486464493235e91af6842103328333808748d1b03480209d73a432398170413703272fc4d0d8086c146c322eb80cca0cce066b034bc0d700d7a03460355c19f6064542fc817d80c52bf485f0540e1849b23239822041294332835e80c8c8645431a032e818ec0ba642ef21700f2b424d9191c8664067b0353c094885c005d3232e80cbc064546bda1af91afe8cce0334033580d3806aa035d019e8818a86295317a2f5a05f41001126c849c05c782e9981f28665067f81ac00d8c2b8602ef218d00c8cbd0246bfb02f019ac067a049321084087484147ad309364647233b81a4e0d2f035c035e8151c86464322a14d90c6805a9063b019700bbc89264314a1ac512cc09eb066701a3041cc0f3e03d2be1086cd06d4849b218940c040604086aa940d0d6086b14359235994e3e86650667019a00cd20d37035481a001b1c067c0354102f8818a04a4429f40c382e0023bcba5c2e3c0cc0c0bc0320816942d641001082815860800847802480cd8021d4293c0a4c1e9a191c864805bf8319879863cc5433401a241a340699035601ab81ade06ba027902e99813a8602086aa1ac10d6286650667035e80d788c7a080089364647219197a048d7a46bda1994199c0d4f034e01aa80b4a05c852dd016a912d60a8e420a032bc0ac2843a4314a2eb80844deae08008c8e6022901990c900b7f06330f3150c8cbd024334035e91af686ac035701994199c0ba646a781aa80b4a05c852dd016a916ae8907020a011e46bfa842208750400449b232397ab63dab0322a35e91af68d7f43328333819ac0664067b0346c0d220d4f036001aa80cf4050e0327298bd7cac853c02d2810884566043a5e6081291082805c016ad0c8e46270180821aa86b04358a1ac91acca71f4332833380cd0066906770347c0d520d7a06c3819c00d08068c034901a240d840d1e0354100600a1c401f03272f56c0a783d5351598f5ec76de09be42793e2485bf83198790c854202d28edbc77502d5e18d60479032222499146e21ff7ab73b9b4b753ec71f3b8f9e47cfa3e7a02da0ffc90c022e580607018080c080efb03e883e980f883f0e02ef21ac10d6286b24332833380cd00d2f06ad0361c1b1c067c03610faadbaecfc0c1df607d107d301f101f0e3f0e1b6401f3976b28b3b02cf016801f3c8a1b14d48bdec5d2e0c8e5feba1ae10d748665033401ac00d8006be68650c8e5fd9a192016fe0c660323235e91af686be590981994199c06680797a35580d6006c4034c81ab8174cbfbc02ef2fef40c528caf12dd0a8e861d8f3f82eb22f38772285e6453381ea5149e2e9944cfbe499fd6214a4149e052603b621ea57b561ec2080085d646472fd497ee63f135f8d0fe191af48d7b435f21994199c0668034401ac019bc0d16035a01a640bbcbe9f45e7030980c6805e64314a2fe8187c0cbe04ef22798151c84c8029a013e517b6882e08a50c8e4323219157d6286341dca031dc197606b04358a18a50cca0cce069781a100d180a8e44f58dbb479fc3239175c3f5e0322a31d80bec05f90327218a50d8086c146c321994199c0cd60697835680d180d57067d8f82879fc32391af486be4332819a019ec06c0036301a640c9c8c761f428f3f864723cbd4d0abf4245d70fd200c5285f6030e0c9b4322c18594bf88d6b463b033381af619160800840142eb2fc4d7e408d7a46bda1af90cca0cce03340199019ec0d1b035801b180d20069902ef22f380c6805e645fd027797e1e04c804cf813400f5284105f45820fc143c24a910370c8e4323219150c68065c15a18629836021b090cca066806bd01ac86fe0191a191c864e5281ae710360430f879fc682119ec867c467da19940cd00cd6035c035e80d640d867d630400459f8fb6d1034098604c3813100808080f05db8ee4c18ae8c565f72a12f012f4097b02a28682119ec86650336019b80d14069e06bd010e04d38057442ad322086472fb89195efaba7d5e33145a208f9c961a631cb1bd505d48200232397c748aa702aa010140810307b5a2201a791a7e8665033401b000d5c06ba02eaa175118ae8cae6f9f0c8e42ee02ee80c580c5a062d818b818bc064c064d01d080ec00f9b07df81768192c07d2459f8303816d62a6e5df98c86877d83e1df0fcf98df3ac99a86628861426bd0b3b02cf02cf8189c062507cf21f3914362f7b14d48ba5c7d30268514428ba641e7e8f2f43d82d0703d4c24d9191c8a4f029301ea50f60be8b03272319c14ce0659454722e19e57c31dc0a780660454722e3c14cc4262191c864e4d07829ec0cc08a8e45c7814d084c41e080f903e3a1f3f0f6e77e50400440bbe5e820021029f304f9c47ce4267018ad3e5b191d093646472c748639605d542ea217084b1232f202522193918ac8a7a105d37af858f8c7f07ca8315a102c3e3a0e75040042060f8e8757cf95d0cbc065c0cea05d4905e8c8e829e031dcbd9c1e010c3c2f5046c5093742eb217f017ec3e4a02eb22fe9f1f412e459d42fe84ef419b119b48cdb4332819a00cd206b0036001ae81afcf87e0bf8216e0bacb34845df33a9859fbbd5856f0f18d1676059e059f0168078fe3e104d042174419ec867c467da19940cd00cd6035c035e80d640d867c3f36bb79f10400461f0839961b08424117d0c8e57a1243540c8cbe150327231d80cb805de42f506298647218c80caa05de42fb06299ef9a4869590a0e2646cb81b81efac24d97c0c8a7a12dd3d088547227ac28241ac01aee05de5b54a18d07aa81aea774806454547235e90a68066503630788433041851e524286c348cdaee7a0e0a1b02228f3e10b683dbd5edf81e857b8c04f04278a136409903dcc42990f7580f64a8a10271013847a2e057e5eed82dbc76dc31ac08f205165bbf257d068fc29d8450e8d2f434ca19940cd006b0036001af821aaedd6191c8f565e5e01ec914ec3d5a7aa70dd6437621b201b2e0d8f06df036bde10c100579c6175a1f4ebdae03d8aa284080285d642b48f68815f484f04278a1388083c05f21e3005e69ed4af6601db484791eadbd9782b48f56c7b4404f0426c8f54d14ec1e8208028dd6437621b201b2e0d8f06df0cd591b5e1a4666310b6f64070400449b231ac7a4a06445e62a249909288d7b433401084120e0cce033e0f4ad0948869004138299828b417590ad40ad602f32f45c338c1c461a3606910287051e849b219155e848604031281ac10d6286b25281a1994199c06680697836380cf80a8e4330214d1727410011af48d7b4332833380cc80d4f035801aa8103685a502ef211e00c6816b2191c8c77031e019394a0686c2431a019a1e62cf5250cca0d7a17a121ac51acc8cce033481a481a3cf51e1a36069102870a3b85d7018080c8a8d7a43328346c0a1c53720b9216ca08028c7f0523a37b91bde86f84365036680d9c06c9070b01b501c5e070e02082169810b6860042cc85b282002206d0cc886650336033b91a4c33b90cf48665066b01ac00d800d7f086a8191976f019160c200665035c062982b48afa8200af4382eb41ba01bac04f044efa143026c435e9519635ee158c056229a72eb80953066506bd0645823c84948fcd8ba686472192079e28614050dbcf883232f3151af48d7f43340199419ac067c0332019e9317c10050bac84451e792f2cc79c61e6279d41e66795c8b6e02228f3a014363cea1e5207999098084ad06fc10050bac8a1b1e598f3715ef62e9714d48f36d09e08ac602b116519e5207988200a17595ef62e9714d4813c579a20afa42b502b59029c1bf9525c8d970260036bda00c37e91bfe86c803670363c0e220ddb5d3306b2035f20e999098f27d905c1001126c8664067b0d78440dcaff857949a4606eb21bb10d900d9706c7836bda0fc84c0425620a05dad3c9c853b84a48222bcac85ed05619e4d22d98793a8b6f076da286c4d0a076645350319816fe3c8659098361d2be8191a16de3b6a08dc88c641c93c9707d3acc9076d4f0b01db6bc85450d8ba5c52bc268514d481b11510a2e9903b3233380ed08ece4767a1a61a0e43198d0843b6d14360c6605bf89a1464161d9a08008936446f811c008e20759475b2a56014360445174b8a6a44d0a2f7b0278a13c1510a2e99074ba132009b20e9f474d21d390a640a76051324cf851d4efd0782e36ca788b07115a00056582eaa57d06ad432390c9005c10613883100baaa866114d835691ab68665066701a840d6006a402c0017790bd2162221aa8604030101ac92012db52080089365e172237c08e007595e1a0f0e0778a85b41e1601d150c08f0de16ccf0da0c049a5664bc0b6f0e8b042e1119a2db80928b74c4afa0cee9e15016d1c42c286c0982d10a126c8c8e486aa16d00d64a6825351a19a03a2ede76348cd07e1bf48dff436401b381b1ecc8263e08b6e626b09364f348c8e849b225d812ee04bc04bd025ec150e054502228efd57816810618de145a08008936446f811c40e8a8a1b1e0101d6516ded10a21aa86b043328347c16de320309fd83ad948ce84f1430a8132076fe3a5e0b68ed020c02ef166dc06822126c8c8e452b0295c0a580a5a052d839ac0ef20ef603db03df80f8007c1049d8128077883ba61deba180477b2ac8516aa01da516dee25a0f728b6776b33bd403dca2daddd3c286c5aa80769422302dbc77920a8e44bb025ec27f63b6b09e10d2f433281ac021aa05b476b3059e059f02cfc58b807bc47bb21ee5088a0a1b14af0a6a45d2e2e9b07a72eeb0582a84f14278225d8098204c8026c81da55842593e0a52076944bd0b085c68411e021d43039dacc14a45aa81da61a5e86994332819a00d6006be5e850eae773904c177133b971daf06651aad05c10613881682eac1ce41f2c3b801e373b8b191d06b85dc6262985bf9f9a8200ad95153ca841e56c124233411065c02fb2503850d8273c4e0a05292bd50665066b033b81ab40cfb5d3908876f1d099f0513074e835701ae80baa85d4509a3b6a86472319c18d4bdf6191c86454323231dd731c191576b8191a080084840493a108851d41364b69c32391974064e46570df48191c864806570188031441001126c88df0238024983a2c3d3963fc1eba5d6e691a126c8c8e5da0216e40b740b7602e9235691ab686ae46af21994199c0668033481ac00d5406be06bb0ed110a121e8a18ae8c56532604f142ef41001126cb8e344bb025dc0978097a04bd82a1c0a8a05461ce30e93d15bc3afe4447025181c9e0e570735039bc1cfc0740074302018080c07295cfa8111075a204391d8cae7410d7c8d7e4334019a40d740d0f21450e5b512a0286c761406454323231ac0c68073142ef22dbc0c7826b959ab89a30733435e90d7c8665033401b000d740c57462b267ec64a20e5e5c548e778200224d97590274c1d1a8e7d43b4c88de046f811c40e500e8f03a901d541d740ebe03b081d290e8ab26e0bb70286c0e9cbada46bd21af90cca0668036001ae818ae8c564cfd8c9441d2eb8a90eb306454323218d00bbc8b6f031e09ae566ae268c1d3f066c466d2336d0cca0668033481b000d740d7e3a8b093646472273c74f23aa7452b0296814b60e6b03a883a981dec0f6e07bd83df80f82064a064b81da56dd23a9642220e6bd0a500a4e07a721eb918d6147356b98191909d038ba1af51da65ce8223780e500e8f03a901d541d74074546bd21af90cca0668036001ae816de19fb65d5093646472295814b40a5b073581d441d4c0ef607b703dec1efc07c103250325c0ed2b6e902220e6bd0a500a4e07a721eb928e6ad7304cb8ad91315e38ba0d0b0400449b232390d6086b15cfaa1994199c0a56052d0296c1cd60751075303bd81edc0f7b07bf01f040c940c9703b4a1a140d700d7a033801a3008880c564323231ac1e9c85281cd7a28681e748795461f8d84d730e09b6124709db9d022e9150d60b9f5433281cd00ea2066c1d1aae8edce141001744c8d7e5ce0219a419b63a3b440301018740610e20800b9f41d1a87699100e080e0871093646472295814b40a5b073581d441d4c0ef607b703dec1efc07c103250e8143b4c24d9191c86454323231980c6805de42fb031d80bf00c56435c21ae90cca06680360034fc0c9c8ae7452b0296814b60734073581d441d4c0ef607b703dec1efc07c103b4ae7d071d63c5e0e74e79e126cb9f444a30e7d473a08d7a435f219940cd006c0035d0315d18acab941cbf39ee191d093646472e79d4b5cb9e6425101ac10d648665033401ae01af406c26f670eaf4b3309364647296b9094438921ce8235e90d7c8d7e4332819a00cd20d3a06ab01b000d7406a0062b2ca400c9cb28a05bf85d28647219150c8c8c66031a0177918ec05f603272876d807419915c2c8665031a25749cda0e6e90d7c8d7e4334019a40d7406a0236706454323218d00bbc85f612ee300e83582359d0cca0cd603352e18856f0b80472e807955cc78e6690d6086b14332833380d0a06b806bd097940d2406bc04eda315d0c8a8bd7026539789c87a1af91afc8668033481ae81a1e0c57462b22769184c979a730e390f435f219a00d740c57462b230988f341ac10d628665066701a280d700d7a034901af018ae8c564322a30980bec39770c5c0c7a82002209c082427be080084f41c962e5690d608d6646b3a19940cd20cd6034101a140d5206b806bd096750d50066a062ba191916fc061206358926d157c08262e97390f46bd235ed0d7c8d7e4332833380cd00669033201a441a0c0d6b035d0343c18ae8c565c9fa18480bbc85f605f7828ec493c07ae524da1445726c10050bac8f76430b25ce9179c0bd7036b292180d9033ae46c781b480e22041102f32104123640ada570f391207bb25ce90dac8daf43640365c1b1e0dbe06dd8e4591af686be46bf233380cd0066906b581ae81a1e0c5752d689db832322dbc18d626ac1e9d0b7e1c808e42c0c8c8b6f031a05164ce041af91afc8668033481ae81a1e0c57462b227690c24979a080086b046b32359d0cca0669066b01a080d0a06a9035c035e80d50066a04eda315d0c8c8bd706358926d4940082f2e9709cf1382814a4143615ea45b78648427f6b03e126c8c8e5c4d2295814ae052c052d01cd01cd60751075303bd81edc0f7b07bf01f04719e0769487c2c22823c976e848f8e31c7172842e1c64a2859c644ae984e0a3c5e0a520528052703c5d1e9c87ae450b0ae995ae614735101a13a01a5e866529b938b446afa33581a6c10f8440736df07bb2e2a10a10050a050b0285c0f2a8f1742608d77952b0855a2bb8866503580880d0d32869a4334019a40d7c0d760322a191918ac85f66fe138855c49b74c8647a1c8589f4cd5d243495c2452705091d350c8e46ad21ab90cca0668035801b000d8c06be0323231980c682f626f050400449b2e00d111c088f0224011281c9e0e570735039bc1cfc0740074302018080c093f1c0a839dd70b0b74c5c33235691ab686ae46af21994199c0668033481ac1bcc432390baa85d445bf8171845d0864e433281b091ad406b806bd019a00d64df621cf4b74c4647214200a140a16050b839791cb685a21c112e0c50cca0d3a06ab01ac00d8038281316017550ba88b7f02e4232e80c8a8d7b435f235f9199c06680334835ac0d7406a0031421859175c055c02b40571864721a781ab40d7a02eaa17510c8c864545bfb79b86ada1ab91abc8cce0334019a5bcbc1ce952b004451342a8951149e0731463589b290c8c843a46bf219a466dc323916fc36df5034a35691ab686ae4332833380cd006b0036001a900d7c21fd43232bd090caabdf2191cb7d113148dfbd6d90b6df4543035690d5caf620332819a04d4606c0036301af80c9c864655c3018d02ef4df9d1ab48d5b435721994199c0668035837db82eaa17510b8037cf4f10a1b090cca066806b5035e80d6437d8648506c006b581af9bca414280c8caf42431a017790c2c05f60c510c6605bfb2fc8647219391974064557b1035e90baa866568b905091dd506c046c32199419ac0d5a067db44385bf817551ab48d5b4332833381a9e06b0035501b100b4a05de53261f99985a0c5686472192018cc999a0d180d5706b709940140e1882191caf620327217554b4a86c14332833380d3c0d7a069d819190ad0bace0cf806c26849063405a7832e9bc041b001ad606be06bb032395e8486464633018d0617e193a080285d6455302ab8155e0558073781d540ef837771bb4a142479f41779570c193a4a0685f80ae325f70c8d0d7a435f219940cd00cf603573443859d81678167c0b3f07c7a1f190f888b6f02608dd6d0af88a9b1497222bd9db47698648690d5435821ac90cca06680697835680cf806c202da09a8d64041756126ea5ef42d0837ed1bfcb3b54365036681c0c06de024d27e2009602c6a085c93e60e50c90e191cb73602eaa17514b12373c433281ae01af40c57462b219150c8c865502fb017a9581c32390d6006c003272195833d299ee191c8d5a46af2a2bc0cca0669035801b001aeca2466dfe371f485da1ab91abc8668033481af81aec06454323231590bec06345cef0400449b2323964c03716446f811c8127c32676e23093646472c90d127e370302eaa175116fe2589032721b010d828665066701ae04b3a8d57062b2cffd3bdc1ab957668668063332fa849b2303c21aa860403010396c0f20074a035821ac94d4686650334035680cf805d542e002dfd727c10010a088506421209bf850d01e551e74990702ef23098132c4d7a3410864449910cf682da14d885bf017551ab68cce067501a900d54058945ab2227c47bc17555ca4175216fe05c00327214f8252424dd11ae99d5525f0b6f514536c845bf2061859f33ab862301b901c0e0e3a0258a2e1c186c25f442cc0b1b82eb22fe817ee291e0802893754aa048691f4e8711471321c510d900d97036701b580dc00d9b046da11b908c408c62be50bae0613031e9187c18a60bac8a1b0812a48694d5430ec0a02050002ef2265809f097ce13af0462046324b4832721779187c0c260c5309364647229d809b436501b3da19940cc80d17068d81a440d8035fd42870d7ed1a1c8668034c82a390a680a6a02522193912cc0c3e141d0685069781ae06ca4275e191e853802a92150013ce0ca7430c99ca831085e692590afa837401bc5758437791bbe86c806cb81b581b2c2345206309364342a343d0cca0669067b033fc0cf204a45b2c2241c1736249e14ee8a1e14ee090712dd08ae0a72846e82d117399b2635e28547229a9b0b41369b08c2da85d1a361d6c8f09374378aad250d9008c6456d362d02002d9003cc621cc44ed21329254432390cc88ccf4335219940cd00cd606978361c0d840d670547229ec0c9c8b7f030a018a50cb28c3b43c70c8e45350d85813aea1cc44db8333d0cd48668066b01b081ace064e42ef230f8184cba160d0a8d0f4332819a40cc80cf6033cae8684cb013d8341e18a613b4b414140f0cf6467ba19f10cca0cce033401a140d240ccf034701439afdc10010d8086c2543f219940cd008f603428333d30a4346c0d22bac6080089da524f028e94b5c0421675d0b3f1af3b22f82002132413aea48604eda206d104c04121a17227bd143c84da13cd0b3f0f7aaeb28217011105d4e1dfa08b027de08ec129214ec04da33e9093646472295c0a580a5a052d824ec0940064a2bd519e357bba359d3152798e651417520fa48b3f55ed33b967e50937446da1b590d900dbe12fb286a82eb2323d178e05e402f28306c0c1c0c1e060f81d000e820ebf03c283df8177e0c9e0e3031d99a52a25e86b588a16050b8189860ec843a4336298e866d4d6456b3c8c0f078d2293c0a4c07a847afa11e418d6090702d62249949121aaa126cb5820e5c079bc0ba884a45abe292c15ce68c0f029903c69149e1ea2181e26290f7083c696a6835820f3787b710ba886651abe219b01af43571021d300886ad2356d0cca0cce0802a1aa97cf424d9191c9e6f0f6e21755456a1cb80332812914288865e4961093646472d16c1f1c85691a9d87b710baa85d4515a872e00cca05be02e281f1509488cee06bd033dd49608cce065f8b9cd0cbc0cba033801a300a6205320315219110f5089ee04f5816a4119cb2f74493222d80a08b18642410286c09b20a9602a8813c11bac8dd7436401b2850d4b14743682bc486ad2356d0cca0cce0802a33f8113c79ca126c8c8e424e0d4300baa8d5a46ada357d0cca0cce066b033fc0d1006c00363034181a2c06940355034d80b548b5646330190418d634b44f1081939099c2996429f01240151c866044b72af01188e0c3e02330279827cc32390b7c0b7e05bf81f156968b4eb46ad2356d0d5c8d5f4332833380cd00cd60360033780d280678069b019390a7c0a8e5a78024d965e6853644b32ebc83cf21170187c08ce44f7062a849b232393cde1edc42ea219940b8a0b8f04b5812d80968066e0677034bc1af4064e44672cbcd151c89264360a36190a6409ee04f5016a4199c0cd603d4218a90c88868c06b7033ec186e063a03102281d63868a1b026c815440a9404f046eb2375d0d9006ca12fa287e50e2a056204d3030b80c702f9a695e1edc4332819b00874a9f21ab486ae4332819a00d4c06c0066d0d124087430221f1d0ed6512b0d281181e0a1b1e35348744bb025dc0978097b02a306821200a8cf74332833380cdc0d4706a702dbc5446344207c721f15490a8615062381144164c8b9a0b130c0f078d2130416de2e8207afad1fd0a121e7a68c08d5a46ada357d0cca0cce066b01b0019d406aa069b0d1a41e5cb45f05ab216a911d606310635812690f508a6e573d0c8e5a2f82d590b548c6606358193911ee853c494705d545bf0d1083e2c2b7972c41700f10c79bd1ab48d5b4332833380d4c06c0068301b1068928614053502dfc0c548659461f831b8099cc82a191ca28a43272311c0b8c2c9a12f68332686a24da168e738a126c8c8e53148315d18acb421030a018780c9c86c04332835680baa85d442e019e48322a19190c680c665efb04c9144d05d542ea22dfd145c24dd0b4411cf59eda1294115ed0220baa8b7f02e01e1d862ba18510f64a518200c185014d413ea14ec8a1e080289374252823180b94286a547988d798eb04008200a1c450e2886c80367037e81b361a280af9053439810a1a0457011b91b5e8d9706dd8126909328916646f08af41b506c80df90c5746130315d18ac8614030f030e9281c15a4676a15f2166e8bdf260b040159dcb3ef8200a98603d5e2bee08208d8f545ca1759188c06c9436501c180e3c059a45fb06228bb32245c0db8a14916bd040146c781c14dacc1be80e4c679a126e86d646d7a1b201b2e0dbe06dd9f4d8200a24dd0bacb3b5024ca1b710d900d8f0369036f8082084a942b6011840af8885b45ef82fe8b6cc1158528811ba1bf486fe43640365c1b1e0dbe06d7b32385a382b1808ac322508dd093746fd237f90d900d9a06df01b78fa6c100110369425087305b464c1334565d90401449ba363c1b7c06e60386038fc082084a942e5092dd0b628541053f864082eb2323d188c0c174b6ca1c6118be063003642b6b8200a1759188c06dc43640363c0da407000382838ec08208581048b0118810b69b57459b22fe80b92188a66a8175a66ee86c803800160452748454023e24fc8200a1b581bf4046e420e057c8200a17591b1e0700038281c280e180e3f0eb1a10410b0205a602e48245808c41b5742d822fd8320410804b7410050bac905f02082245808c4192f45fd19338294aa6883800160549d417c017be20fa194e85c9063d81884663410050820ab834364a23180b9485d208028d8f1922334382170ae99352c1005126e85d646c781b481b7c070c038881041095285e644638172810b68bfe0b63091664370d9a06ff28a28200aa2890ad20dfa46ff2a4190d900d9a06c781b780820847c0935046211af0a1b6407093742372a501042c1c441bb6040142eb213c1524e13c618aeb25118ad046e446da11515bcc746035d43239648485d91985235794b9a86690324035d86600315e0baaa62905bf8315d18aca5fc4647219200cbc25cd0ba90c8e52fe232b80caa05d552c506ae835f0646927d092f8260901582002233908d0842008c132ee080106b846bb219940cd2988a119cae7f119f042e15d3274b8200224d911be04700238811c81d7c0761049f03a5d65ba074544bd325e9968a14a064dc874e42a28299c64c0259d55d9819940ba886c0658304c1050d0cae50d7086b946bb21994199c0669036001aa81abc32bf5960a2dfc18cc2d5e191ca5890c9d05d442e92151416fc0759422c328886472315d18acb2ac435821ac90cca066806ad0ca5d0d840b7e0613a5b986472ca8d184e0caf03acaca5d08b0066503603288994ca1b010d82866506670356864d88d5705bf04441911c32396516193a191c86a9035c0c9b118ae8b7f032a8b57830f018700bbca9b902ae057198698e9a862b27e353bdc5db80e9c8a6e193fa2dfc18cc0b574323256f8355432390c9c8cb7193d2981d35f4323d4d72a6b5036e236e9194e86c80365018641bbc06f204f389fb8294257392ee8d7a8354835a80d700c575931061686adaaecd199c0b7f0633236682f502f582d642df8649c1756124c8cee433c219e90cca0668066b01ac00d8006ba06bf9d45990d2c93915ac98586474c89862bc2e1c653c32391ab48d5e4332819a40d6006c006bb0315d4c2c315a15b610420b68324045bf321a82eaa82e01ab48c57462b219940d6006c0577304b0163d0401449ba11b920be06d6420821b2008f88ada574c8b67175921991199eb0974332819a01ab499f25728315a1b5e90650af9277b0ba505691747857c8647296750caa191a13b6a5e13973048957072bac55df298c902b4333c0d64c7c6181e0b6e0c8d0c8e46bd235ed0cca0cce036001b100c9c8a6a4d310d5a46ada1994199c0688068b02799861c14a58ffc3239622a312d0c9d04c154470c6a29b30c5646bb26741081424d921aa8602030209a8d171c05c6025222e19281c678d8ed42db821aa86020302017510d64a5034334019f1897c32391ab48d5e4332819a40d6006c0131ba35d80c9c8beb061f09d402ef4798d5d341759191e8bc756cb0420117d05e64653a18852fa4323919ec8cfb4332833580d700d8663890c8e46ad235790cca06690360035d861a6193a126c8c8e42a1014c80a6807a84252278850964045c025a02e38171e298e433283e390c9c842e0339033b80d700d7a02b481b05119c892646670226813dc09ea0228023ac0d18062a43e2a16a4140e8c3702d08191109b2063a18ca226980ac409df51188afa849ba175943f286c806e30675409528dbf437021b281b2e0e2e0713018002f341005191c8c8f467b233dd0cf88cfb4332833380cd00cd6069781ae01af40684034601a480d78068e06c30c4f00c9c8cb7061f029ec197405c6183b218a9151c864447c7210b80c20061504f5814c80c62056903e2ac36141cc850e02d081364137e88b6028f2120862880afa45630c51d0d900e47065b0329d0e42872243650365c1b4c0d96490f040146c781b49243c323d1bf48dfb436401b280e400724065b0ca786472192014d4065605472191114ec31ea40b090d5435829a8d0cca0d2f622b093645c7b077849b243550c04060417370b939351c24d9191caf434eed21991199e86650334034bc1ab4067c0361017550ba8b115032722e3c50c41292126c8c8e45c3260d820022068130c04c4026281cb01e1c0404040781764176e30c6186bac40c1436c3f60a4c0a4f0777a1dd945bc8a66468d0c8e586fa192061860ee75879a285c0c4c30764607043a8232830381df6843a02228c1d90928a12b10980311c348c173a077f2170461c08c3f02c0067855d76114646c41882191c864e42328303808742fe3461f0eea853d850486472c3440c9c8eea4284830f862b432390c90c31e0de286f2436401b281b1e071106eb89b49495cc2e4323418040b4a30b86185050a4d0d064543232c2e5191c8648032e031590c50850a0c2d30b1191d0b7e0647211946160864543232197018cc193a191cb076462b282c408748a8603272198118ee30a3184f8a6e40ab415c6126c849c0487023bd1acc24d90948855a180628d8d0ae285900248096e849b232390cc886664667a1994199c0668034f035681ad406b8069d819f00d8405d542ea218a1195c064e45c781718094885c2030b22eb817ac29b90ae304004553815502b8cacf849b4a9c02524ba945e3c2f64183783e1c1df62f4d5f153067426103be85f12afc846ad219940d60bf3e608e8601062b218a10a120a17054303ba860b8079e17e42f8986ad21ab90cca0668066f81a840d4c06b00363019e0124eafb103cf010015f12afb4057f816510b2a884e05c72f948200211945ff88aa60553815500aaa0bbb039c01d581ede07c907cb83e68080a0408180703c69088a30244f71a35690d5c866503340337c0d4c0678059321651124e8b8e176e2a2690a12bebe1f1cb00846ad2356d0d5c86650667019a019bc06a4033c01251124e8479047781ea1200ab00c05278241c0f8aaee71ebf0a1606078c5685bf016250b10861508a309364647217550ba8aff2024a2249d574e84b41258232e80b5219120800afe302ea2bf205f12898702628203c5fe209274f738cee849b212d0126c9cb80252233dd5cde8c8e467ba92c1199c0cba065f81a4851dc10011ab486ae4332819a019ec0d170358019e00928892757e7a261c09880936447781291530a096605078eea886a8bd090c50864657aca17a818ec177a0baa85d445c7017183f04866506770249d574e8cf7467d233ed5e640cce0334833580ce00d4e06a30361979fc18485ea0a0a60bbd04004423aedc86ad21ab91abe866503340335819be06a60360019e01a6c0594459329d54124e8a8e453b2edc82e0023bc5ab41001130c098703b9228584eb4ba5c53522f7b5d370400449b235690d5c866503340199019ec06780dfe881b877d832395eea8d5a433281ac00d8010d517a1218a10c8c85ea032a8177918ec193a0e28a95e43670366d3694bd055e989a8e0baa85d45799832395ed42ba74677219940d601f82465d2f428647219f149608668065d01ac97a1435e94846bb0a191c8d5a4357219940cd006c0035f0193919741916191c8d5a4357219940cd006c0035f019390caa83a6191ca1e14613ab0c94c59ee3850b0bd053a3806b04359219940cd00cee033e2ba7850bae59886a8645850b0678d5d341001191c85c610f08193915fe0cae02ca218a9108e0509050b845e977a893682002323919ec8cf7467da1994199c0cd60677035681a760d860493a1755109c0acf456722fa80b8c201f0c5104005780a33d919ee867c4332833380cd00cee034f035681a760ccf024a2249d5db205d5578389c540ae88ae7420c0213840dc1001101e0bb70f71815a00b5015ca0800aec8176c8bb69101e0bb717782bbe177bc2859753498f0eb9424d90948aa7c425a01994124ea6390cf105d45281235690cca0cdf069d01a840d4c0c0e5dcd0a1b535d05744573a31590c508509050b815a15db8059545838aff849b2259822f4bb59764c1001154e05540ae50c8e538a815d118ac8628428502f58531605d555d3a2c38195c25cb19df298b0ba90d3f4350219a00cd206ae033cae9c835f235fd0cd00cd60357019e974e411e4493424d90b8409560b1504b2094906e05095a365c1c4c486a169e15c64b5cba9e0a1c28ea4ae2845804630279c570699ca429c0ad610c3026be167e0608574d06b8435d235d90cca06680334833d80cf00d5e15d385d494ac0293c09e0aa3e09e30d8f54ae0d9686ad2a62d0cca06643cc704a4453d0a8e837f288d08e7c1ae10d74866503340199019ec06780f31a62f8314a1ae15b4c1aea0802a29a17311766820908a78200224d9102c088f0224017794c1e233a0f9010bb4cec85de850f0515864721920197e15dd3c430cce51710c8e42ef21ac10d6486650334035680d8405d545c30a2dc3274319c3274245c0dbc8d9a06ed013c109e284e102710b10820849da14d1430387c3c1dc9088a9c120fa484451e4d05b64e2b093642e0817084a068b8f0949093646472251c14ae052c052d0296c0e680e6b03a881de40f6c07c0049d812800c940f4e56ea0b8d5181c0c0f03dca3c5d088ab11221f02dda44e78b6ac0ed2adfb16a9013045c5407b942222e0f85b58b5cc5c2c25ae154f219a00d740c56570c219940d6005de42fb02fb80c8a8ae746bf219a435041a140d3caa720cc8866a4332833580d700d7a06b39614856f0b8045c068b660ce02245c2ecc8c7f036e21b201bcc06f6499b2d7317000f3a826c97d88c83817790d60866506bd2c308200a1678167c0b3f03de23dd90f728444026084581544686d646d7236bd16cc06c803650365c1b1e0dbe0368036ec2edc94734475813200992092f43caa1228585204104563083e878bab1115baa8b3f022287b996aa270582eb218045b6a2d8a426c82fe821f02d2a16aa01da55b7e0f17479d2b70d24348711514c0e2683dca2dac587889765ae50c4604e7813042fb0060c438c21b200dd207110be204e6859f02cfc58b80f7643dca3c5d142c2dab03b4a11116d1425e816dc22034697a1a650cca066803320798d5424100509821160436b236b91b5e86c803650365c1b1e0dbe0368036ec5360ac72457781320099207954bb72116011d6083e1279092f968b22a3c0a940a7f079d214245a542d5403b4ab5940f728b6b16b92b548320e2d7302ef256651ace89b6066b048310cd496ba099851da1e2e95ea5638a25ec4406ac3c4697a1a650cca06680332034fc5786aa6a15bc2d55078ba48690e228e26438a21b201b2e06ce036e037580dc00d9b1639213204ef4b5496a9c25e9611c247d6a7425ec4406aba652b68d2f914d024dd5a6886c8036a836f81bbc0de6037b012a513ce0a1f169b8291909142d3346d7236bd0d940d970379036ec5a5ab1ca0bac8bf705b799c0836e17668200a10412c4408d6423722d182324132009922b580f2b042e1691ab2141e2eaba644bd011103b4c1ee516d62c9f03b4a9c140bac8c46135f2363d0d900718030622ef860d41759188c2c9e078ba28585a0a842e15d3225e80ed28444135f2b2a51b1e8bbe036401c6030641759599a8ade167a8880d574c8d2f4332819903c301e6303b4a130459d88b6f05fb99a682eb225d812f4097b03b4ab3b117ee2cd545b319c0915721b200dac06dc16700b3791b7e86e043650365c1bdc0de7455906c9515906cc8200aa6c158e4857a02648236d08dc879548d9215782eb218e817ee06454b6ca35e90d7c8bce22450401449ba1759188c07b945b58b27c0ed2aca344bb0b2a5177c05f005ef818310e308719471b21b200d940d9a06c7836f81bcc06f6036801b78143e16f5429021220091404950254a104108a820fa0bac8c46060d25b650e308bf7472b220355d3234bd494896ba12f4b08a592e10f8162b8b20d12ec22931611876982170b2140f728b6b1382a25e84da486c9436621b281b340dee037a0287c0a428520431d012093664486929a28aae21f02c5716378277909902c71490d21c450e2886c8036701b701b362c7203b4a25e816dcb07e2cfaa6c20f728b6b28e705d64623037590ddc86c806cf037980dec07111157238dc143e121a05fb81481182c8bce0b100245c3b4c2cec167c0b3f07bb2a5503dcc1759188c0dbe46dfa1b810d9006ca06cb837580e300dee06f38389813bc8a1f090d017c00a428bf7182d2bfe1617ac328200a1759134e083a02f324b6c497c2dac181c22034697a1a650cca066815f121af818d4191a348c04652bd50c6b0c8d2c1703b4a25e8348c2c15087c2c238200a24dd08aa08ae020821230254c2db8583e90d54cf2a2039101a58810d32869a4334019a40d7c0d7626812293160721678167c05a003de23dd953522bf409e110f81602a363d0d900dd602782af281e9cabff57e72c0355428dda82782732c1e9cabe044bdabf48200a17591b7c86e043640365c1bac0d9607130a204278c1365048c175957c08d8f46cda1b200d9c0dd6038a013c11e7484d9027101799179c2be24332834bd101c1ac02bde4b2e44068d2f434c21a690cca0cce033481ac00d200d76086a8315916de29b0436f236681bb404f1426403ce9144e8c3b261505d64278a13c1399689a6027114d2822c9cce94c10a6bc45001da6126c89570a6d0c8e55d6219204cf6a5c541710c8e533d899950c9c8612030e2b0386ad235790cca066906bb031594cca315e191ca6474e8b89675515e97764d9e24da0b68acf6191e872014ab205d8523a12382084123808fc10420db88dba436401b281bcc0deb43e905d64647a18c057263eda3c58323a122e056902d821c311c3486c8036501b700d921cc34d730a1a02222938848b085b830e031d83304187862b41005205224de08028dbe437021b201b2e06d606cb0236d08c410420962865a0c35040145cb8363c0da4070c038801041122c05b1442da11885cb410051b1e070c0208224582d8411f11c54329945f4276d13b484cc04cb98af849ba1b591b5c86c80365036f80de414c509530a1a045709f782eb21c280e18071102d3084fc2d841b290e0c1759191e87110390017990c7c329e0de286f2436401b281b7c0dae51b1061642ef251d06b54286932542da8763c127153841001566a898604c381de40f0404ec5585ab2a86472acbc565c864a064bab20853f84ba8e8e10bb957fab1382f3230b865b42a58523c32390d0a8d0e4332819a00d5c06ba02eaa17514e76315e44068d2f434ca1a690cca0668033481ac049c00d0e06bb0978c2ef415642d6474700baa85d44647298c850f0aaf83c4325dd1ab506854687219940cd006c0035701ae84efe315a4c3c05de462b25e1c358432393a3805d542ea22e184c90a8784332819788d5c32390bb80bba03160316818b6062e062f0193019340e8703b001d881e1e07c207cd81f781f7e05da03248325854dcaad8156e0321d0b68aa66126c849c02da0aad4643c10b80b680936555b2127055a0aa8b14c08770849b2321d53020d7a435f21dc10cca0668033201a440d5c25ae02ea21f490b8a0b8e025a013040fb4a4c802b483da9149c09170bb3286f836e4aa4849b41001126c8d7a46bda1af91afc86650667019a00cd20664035b01a500d3206ae035d0343c0ba88c5644eda2769096c0b8e494f0d0e069f8276d13b4a5b20801093646bd21af90cca0668067b0a9e42524321d1af486be4332819a019ec06ae4ae50c8646bd219940cc825ae05b787d28f7617668200219e01a1c04944493a276d13b4882f49150936467703568e68424d90d3206ae035d0175518ac8c574257095985474a189496c171425d43c9953460770429489bdc0b68a99e498e486a54102a225529a2a7c45268dbe4370284ac0d900d97079ba37581b2c0e260278a13c109902a3e07ad214c8a394a8f06434473d52bc29a9036b284c009e284f0436403cdd0f4884d906c78a2141ed48a76151f03d690a640a8e4b5c8a3b8200a594c2eb424d91af486be46bf219940cd006690332033d81a7406ae035d01a800baa85d4462ba16f80c201f9b425902e38537207da450d8a725505c2d18e7141304536e84b20643235e90d7c8d7e4332819a00cd20d3a035701ae80d4005d542ea2315d0b7c0b8e030801f69143629ed03e922d1816de738a536e84b214f18130453c48665069d0286c190c86be46bf219a00cd206ae035d01a800baa85d4462ba16f8171c061003ed2a7b40fa4921a45b7a4c78573a15d10ad085590587020fc0fac996e08e7a16892dbc286d4f0c35e8643432191af486be46bf219940cd006690332034e80d5c06ba0350017550ba88c5742df02e380c2007da54dc8a7240fa4921a45b7a5c982002a6bc0ae28559058701050098207d64a1421688239e883f06d7265b80d940e06163d0400442305688643235e90d7c86650334033d80d5c92d649e810064c3e10020baca95e14d4867254c4213c21bac86ec43640365c1b7c0daf41ad272c5303093654cb0129119ec867c4332819a00ce40cee0667811a14eb29d1e126ca98e02ea294091abc896603348339d3a3c24d90968096b4e9f0d5a4357219940cd00664067b263d849b212d812ce940a2b9210020800893645b70321d491a8d7a435f235fd0cca0668066b0199019ec0688068b81ad80d3206ba033d0427118ac8c57425b02e380968096b031022a39124e892644130206d08440a0744f584f28388a38990d900d97036b01b8106b42d1d4aa42fe8290c1724653c1970322c100514360445090d21c451c4c871443640365c0d9c06d603700366c348c046e483da930836b2689d0d9007000b050401450d011b911b684550230841094688937829d0a8e85a3815f11bf486fe43640365c1b7c0daf41b70456082108c6095328ef126f0c8e543229258200a1759339284f0426881340b28ca38451e4a4520bac8c4605a30a2890ad20dfa46ffa1b200d9c0705071d8376c0b3484f042ff06228e5c27ab41ab48d5b435721994199c0668067b0353c0d540cda033c01695463c24dd0bac8c8f462302d1851448dfa4364036f80e14070c071d8a35d095285a602e5016b917f606610c4504564911040042020203d473c37e90dfc86c806cb836f81b5e04a94d2326118e5c21ab90cd00cda033c010e93a34100150d8898604c3872e10d5c866806870303c4ebc69192b8c24dd1b7c07050254a1728118c2cea1b7c07050254a23180b942cda1334206e0cca0cce068d81a413c04100116d405c00477898bd46b28b56420a0108421d417590bc805e503a083afd34ec671457dc19d8487424d9191ca8af02ea217554c8e8cbf025715f68647235690d5c8d5e4332819a00cd206b0035f035d821aa0645432e0c5685a326ba86fd237fd0d9006ce06c781c441bb6a2161ab486ae4332819a019d60cda033c024380874249e4cf6193a1ab48d5e4332819a41a7406a10353035d84f0a862a430a8aff8200a1759143619c942782138809c2814e0d8086c24332819a01a3e068e41730c8e432721b010d848665033401ae00d6419e312f28315d4ad6940e42a672e2123612a6126e8dbe0373012e8254c18a90be8315e18b4062e4e59040053c321308130c09870262013140e58074803bd01e140f0c0f0e040781764176e284c4437827591a1c866803571cb883b929f3416d420f606472a01d50288d5a46ada35791abea7354332833380cd20cd6021701a541a9e06b6036007e081a2c06c40673834d80b4a064e534b829ac1dce8a8e42860a0a018ae8655457b06010623819654f2e86310633830fc0eec8a7e45278267c146c04f146eb2375d0d9006ca06f3037ac0a209b46126c85d542ea29dfd12b61f824360a1994199c067206ab823390b241722126c8c564315218044ff205d544ad812b8170c05c20fc1297f10cca068a13df0c8e46ad2356d0d5c8d5f539aa1994199c0668066b010b81aee06c0068b01a400cf006be069b019394d2e0a6b032a83b9d151c8a270322214300eec8c7a428e0293c133e0a6e051b0249909e288eb06eb2375d0d9006ca06f3037ac0a2098ce191c864805b5024d9191ca7aa13db017550ba8895b065f819780b8c0a8e4697a1a690cca0669066f8345c19ce0504023008ce86ada35791abe8cce03348335819fc0d1606b5835d81a6c26974f3d093642a1012b812ae05d551aca35690cca0ceb03488243918ee28ee191c8a8e465f018a90c2c889f02e11e708623818810cb28a06053b0319c119c8eef43bb222680a4c099f0537013c543768dd6524589e793c21cb8909d840086ad29de50cca06643bb50a1e0a290c8e42eaa1751170c769e191c865e0b910400449b235690d5c8d5e4332819a00cd20664033c0339c08d0a747444d825581036884709232741049b217553f0a895b033c211a10cd0339a126c8c8e424a27e150958095702cf271682002249d092888474c610c8e42e3016480c9c8caf0c550bcf0c5527474493a74606734111040a01d964dfa0c0f4e8505c0174d05a0119f08ef05b50494849b22e78fc1c9cad384435691abc866503348199019ce9cea195c7886126c88cf42342995912b68d62126c86ae46af219a00cd206780673811a112ac12520b808af64e528c0e0fa527274607073a9382030380f720f8707cf83abc16dc10d5435821ac91ace866503340335819dc067c0335262f937f8ba6909c21ac10d64a6a34332819a01ab4067c036101755126c8c8e4e5c1dcb9383030383c7430390284221c3b4c303877dc1f201f3e90bb4ceca1388547232fc2e4425dc0978097a136c89b904deca27f0ee10936537783c5c0f200e5b03a50795936dc9bb04dd688870e8b08870e5326e24359219a00cf8088703b481db8d0441dc9110e3b1e0800a6db5028284e1080a0408085b8ed683c723c6909c41818180e060803e901ce81df60eaf4c15234808030a6e04cf85188493a7e14096812920c8aa6c6124f0c6b023c8191909288d7f466b067a8200a15a40b5c85b042e5010a048f48d94200c1d9108881dfa0b42056915f70499424d21224122c92d20e408722472321b201b2e06ce036e036580dc40401449ba1265093488fb047d1e1591c684019028011103c741ac10d6486650334035680cf882fa4bdc3eae08008986026201010a06c185032cc14d0113c27be08008936440b8103011be047002ef2249941341ac20db886de4364036681b1e0dda399706143f43212b109806918818c1ac10d64866503340356842aa86c24c590c8e462ba3159195c0611032a817550bbc86ae42fb019a132d41ae11aeca0b84332819a40b84988a191c864806138831062bc31e8643432390d6006c01316267ec0c9c86ae52e6a19700cd005ea035f0c8682d522d5d0830158608008936444d82558103688470925093646472197812d6172217ac05ea0b5504580260a4fe836025ac92d2a19940d700d7a062ba31590c8c864542f5017d930f419e1317c33b90cf08665033401ab8f6e432390d802070453d864e84cf8a2f8647219212e2c105440dc24d93a7875ce11de1292191c85d54ed405d4835c235d941708665033482dfc0b800d5e3d8b09a6027105e684351fe48647217794a0686b0432f208984f389f7856b0118883441848184e67da490c206e0f0299d74c2108c611b721f30f0306b043328672825221960096c2a3a1f0e10984f2a85de8647a363d1b2c86c806cb81bc41bbe072204f38329d0c3227ee191c864e430b21b010cca35aa28e0145a0b9412a617bc305e191e87200392a1c083348d7e82b4816842be41759191e8c1b030703078183e0bbf064f201e85f785de834281ae013b48bef18ad1a085051a33d917de95be49ac193a080086b8435d219940cd00664067b034381a7e109850e8a27690bf409bb12d7904d86ada924c6af433381ad6185a1c4ca4c746cb81b81149c24d9191c8cae032c0315d1aeca0f6433481a681abc24ca151d24f1126d064e432f05d2858f284d86d74127014cc050e493105744573a213c0832206e4942100217ae185a126c8c8e4327278850cbc0cbf025715c68360024d9191c85d542ea296240c9ca58d3f050d6a035c035e841ee315e191c87b9084c2828d19ec8cfb4332833580d700d7a06c30750062bc12d80cac24e54ce9064686472197819740c564cf406458200a17590dac8dae436401b281b1e0dde038881bc8082089e702f32116809aa061834310d7a0c8d176e0e9d1cb7094905a2022c08da833281a144ed419940cc8786217ae061104eda93810cca1a1608008c8e465709575130c078604eda193949ac1a16191ca55304ed21a151a1e8665033481b001afc25000c9d0400449b2323917de050112988276d0d0a868643328333819ec0d07034401a840d4c06b60360034581ad60620432722ebc4a6a109c453b812d812d404e04427a50a849b2170812b624d40c2d0936464722f5c4a068c5a062d894584a421f9b4200233d90cf886650334035a8199e946208008a7702702341d0d0886650667035a80ccc081b426514788200224d9109e04241284212d849288665035081a980d6c06204593a161457fc24d944fc86964667033dcfcdc68306474249d46ae175218b40c5b190f0b4702220126908dca2341b770400449b2237c08e004910e8b04994bef01228208412d82e4410010d7086ba4332819a00d600d0e02ef226184edc1370090a28fa191c8699035d02a39195e315e191c86b00360019394406a2d0434ca2f5c0cd00d0e13b706650d8104441f0f09db44f7a343913cc8668028001ae862b4287c523413240a64289e096c1752457016b214ee147a080289374388a38990e2886c806cb81b380db806e006cd8126909328489048b092c4254c243c118e12ea396e42720802982d126f05620bcd047c08210cf6467ba1994199c0d5a06ab817202ea423d828ac26d840dc1881151c89b6492b06650cc90534151d22bf0bab0866439b0400420c899e820022769104e275e0800881b44cf2486851da147909b8121a4512206e1af4321e199c066906b5835d80c2c315e0994206e16dc20ff0c8906c81bbd042610370cce19df091a0821085b082119cc0801236244bb025dc0978097a04bd82a1c0a8a2465062ba1ae10cca0cf6123b21d09103c100148e2840a040b01d01211491b51d1c077903c11a0882002919d0ea807b6020281020802c90991efc908a48c2877903db01f011cd41001191ca44044c3013101cac0e8e03c101e1808081a08467b233ed0cca0cd6033701a281a8e0d5a035c0361c1b0c04f80315211440c3c064e5022819650b148b1642c882d382e94100148628e6e03aa01f200f9804050204040150cca0d47035c088190c54861e408b242e43a001d09211490990ec0109c467b219940d70062a461f87a4921123af81f6e8e020cca33da483a8e8603b081f041f768e0208008936464728e51128e0a56052d0296c0e680e6b03a883a981dec0f6e07bd819280ed2a39a062ba5e18331a06b8435ca1ae90cca0cce033401ac019bc0d16034801a900d680d0e069f81af847d085290527014a01e2e87ae47a728f2447da899704eda209851341001103698b8426e013304ebc100147a28ade022202dbc479a99c04c9082f9c1e2e85de4bd8818d00c8c8c8750f802e7c1036845111c9a2c5908440bda13af07b951e483c5d110e8e92474623b903dca8e950800a1d151df8206d10cc056604ed2413513760ab60bbd0400443702adc082c057445cf8b16820022b783380a3ab05f383c5d0bbc97b105bf01578162c8451420b010484edc286c24dc13fb0958a6725082250421e2e8a1b2bd504004217011100f728b6b0573a15d10acc0ab7103710d54358219940d7012b20c5506c8455d05b4470f09db44ed217e40bbc899605ed231d824d2126511f60916082106b043328d8791b9a24d9191c85b902dd02ddc466e174a126c84a4467b219f119f6a1ee4332819a019ac06b806c381ac81b0c81e216fc236b062ba675c0ba485c610efa3199114c43550d60a29243328361d1a541aa85abc21fc087810420ab42d5a08008936514da8b2846ac88df023802df816d4092642eaa673833c424d94684893a049d812780b8421f346ada8a29199c0a6b03620319832cc10e824a4110010f4104211dc289a08028441043d8410919f21ed80f9022d5456b0936464728cc50b720b7703c1042ed33ae8d5b5117a33380bd206a40b110c8e518e239580ef20bb710f9a35690d5ca28a4332819a00c900cf60348835dc0d7c22de05b70319818f4191208a22c5a126c8c8e51872295c0a580734054728b390d348665033481ac01aec10d518af0400449b2323945da227c10f9a35691ab686ae5117a675d451486650667019a00bd205e80303019200b820664067b033780d4806781110a813109488b164535086e008a284123a790400449b2223c089422e2456b0c8e435301b000c9c861e02e305959117a8a29175c05c140d30400449b2261c098a077903c10129114ee090714750d5b5145233380b8206a4440d22034cf1962a869783568440610bb43e70c8e462d0316c0c980c9a03a101d81154416d816fc22b542ad0356d457016aa16d408ef0e5c22d5d1ab68cce0d551e633a790dbe09530b7e38cd0a770483851e8365036681bdc06f445590de6037b0287c290c1005110c087e0821093645b7019111af486be4332819a019ec06ae02ea21755171c05c209490b7e44f10d8f46cb21b201b2e06dc037005d993b9424de191c86b04359219940cd006b80361220e90738c8e91430c8e82650265c29b414c8547435691abc8665033481b001aec883a098257aa110e3c9a09b809b614fd227a1117a1f383028675d0f9c1001191ca257440d039581d1c077903c101e18080821f346ad2356d1abc86650667019a41a9e06c0067501aa80d880d760315218780c9c8c6602da0196514d60a67047b816945abc8949105c14a4181e3c6a0e5285291cb70c8e5124a316818b619d84357219a00d7c05b40c8906041123088bccec41001154e0e6e03aa01ed80f90220646a3a1a910cca0cce06ad81ae4174e85d54315217180c8485ca1b2e36be0e8a84460e950dff43670ddb86ad235790cca06690358035d9106c32390d7086b94332833380d8006c4032c864e910d816210d488cce06ad842ed0e54323915fc207c50e5a19941ab68d5e4360033380cd206c406bb0196443a418aa0bbc8c3a0c550c5746bb219a41abc67620ec0427208008aa702aa8588849b2323914ae052c151d0c6e053385148200224d9111e044a0b1505d6438881c580bcc8ad70c0105100a3305b443c30dd743650deb855f826685edc33d943ca0c8e467b233ed0cca0cd6035c036190e9c1994184e569a0c6c177a13362f6e0ba885c641110c8e50ed01939222097870d810c8e435821ac90cca0668035c01b0818ac861e0c9d040044eda275d0844086e10371e6313b7203810dca1878191c90d54359219a00d84064e42e0a06186f70a4786630ca78222877e836401c280e1883fa09e29d3613ef216d21ab0400449b232390c3c0c3a0623886511ab48d5b46af21994199c06690332033d819fe06b0036001a900d880ce706bb017790c9c9fe342e0811383f2c089f10672206d119e84a44fe581508084225ba191ca18102ef217a40bd021724332819c81a8e06b8108aa17040b8420454327222e8119c9fa802271fdb835821ac50d6486650667019a00d000d3b06a7019f00d84213e1085a11083650373825d432390d80200003272170500e41ac10d6286b24332833380cd006b80340034ec1a9c067c0361018a908008c8e4613819390b8c1ff145d3a80f517d484e608aa104242605cea1ab421440bab1ead0f319d1c8200a1759209e057e457da1799158c0ada082106c80e1906180268813c53a6c13f2191c8d6a035c018a9179e84d615ae179a126c88ba0fc904a482caa2c99084a2b3e0c0a0c060bbd06ca1c0d0cae0c2d05c602ea21755171c7e0a1b5ea11d5041a365c138c738e0bac8dbe4370283550d900d9706eb0389809e284f04268921c82eb218600be027ea0bac86d646d7a1b201b2e07110376083e02f3481f00c548588461d017a42ef43239174e85c1032721878ff8c19c81a8e0d5a04672227c3f788c3a06239fcb907e840082ea21718171c83da339e17520b4c2d7a187e050542ca217e8109e2b3e09a213c6267e185a0d70a0b843329f82867b219f119f686650334033580d7006b206c304354fc6c435432342dfc2eac1718327430f814f6141a126e8458045703ea81eee12a60fb00f7a07d3a3e79348c5cea168e11ba0f9c87d003dd069188e7c10051b7c86e043640365c1bac0d9640a9061110388c5784bb812f012f410054332819b00d3c04380ae50c8e435c282e10cca05c10360064e8d0405d48310219391adc8cce0d830a1e144d06b846bb219940cd20cf606af068202eac1704184e05d54ce88628849ba323d168c046e454d027dd0a60279e0b8c066042fc059682a3068214114315a16760b3e02362236d08b00f77348d066519dd0400449b211281cee872945bf025e840d21756126c8c8e452b8296814b6093b0b0996bf8bc38cf68b5f05d482ea21755171c8116115c12a6196e329e080286d646d7a1b201b2e0d8f0376205486ad01ae0174e85910c550c8e4315218781874064e5022817790bd01966191c8688068b81b0009e4064e461f050486ad2356d0cca0cce035801a900bbc86120b1510d54358219941ab467620e14070c02d305ae82c5267886adc435516dc06b04b5f05d58d0b041082082269c2f3411143ac41114110e1db20a5205260ed10c8e46ad235790cca06690360035d8fd8424d9191c85c102e11e678252219f10cd006b221ab093642e1016140948896b164d0c060302817790d6086b1435921994199c066806ad01ae01a9c06c2101421878188e803e191c862a4613819390b8c0ba742c28175115be2c9a195c193a0fa28b473efb0c8e45d3a2e380b22058a46a3a1a950cca0669067b01b000d8a1fa00c9d0c8e4302817790d6086b24332819a01a8e06c20327217040baa857005d3a16442c4424d9191c8cf60360019390b820ba745c7016440948858844ad01a950cb286690d8b0400449b217180ba88ba742cb22b7c0b840bea0252214f812dc884e159f043010370c8e461d01878188e05de4327217a40b822c5a08008c8e4336019c81a8e08cf443b221183f960ba742e0816180c9c8b274360a33386a7424d9191c8b8e02c8812910cf88cfb4334033580d640d8602ef219390bd205c10b110936464727eb90b8c0b8e0252233d919f68665066b01ae01b0c062a4613864e85d3a2c3c0b0c062a42caa7d3835c41b010d8486650334019c8199e1dda119f0a6a09f10936425227e0814d61f980bab05c009490611031b065986238190832cc1001126c88b7045d1cc68647218780b24064e45c30ba786472315918ae8c3a030f1e2a849ba25fc12be126a126c85d542560494849b2323919ec06c00d7b04a48e620798911341f60454d87dc01dbe897a022c069141e6c87d94e8b9ee3829481e49181e1f693b770c4606fd01c60ee34682119ec867c467da11600cca0668066b067fc79b47bac1dbe9f514d04233d90cf88cfb422c019940cd00cd6079b21ae00d640d863a211d4f05b787d30f6bc199435345f1424cc130408ac08af0f8007cf90d9006dc024ca7d08091265ba0802906442160286cf97c1005126e8d8f06df01041095284610487812651b768d9706d78236d14361ef603c923d1d15f686010d0a21ae10d7286ba46bb21994199c06680334833d81a360691068b034380d341f07436401b7009348499424107c410992053204eba27bd13fe2a3a0a1c1f0b0ce2229d809b428ea107e048a03da229d8c9bc24d9126e8dbe0254a12c8094885c03b050401449ba37e91bfc86c806cd0363c1b7c06de094204108f4d040183322333d0cd486650334033580d7006c206b399fb86cd06de84bd07b693dae9d173dcd06653db91a464db201f6516d479be348a1f660ce48ce74332819a41abc0b6a0e5c1ed68f5607ab43daa04581e6d1ec60bab0936445787a743d8887924e390678d397006b04359219940cd00cee033e074f025242dfc3c4217523d82079244579e9d8647272010cca0685069781ae013b689da462ba315917ae0bef030a013d80bbc8a8e4359232f8edec37e921d6104216d4775e08b008af079b27a740f249e6343322333d0cd486650334033580d7006c206b39c6b850d869143d1e1f661b1e056c0821040146fd21bf90d900d9706c7836f81b5e107b08210401449b224dd16d41e6f46ad2356d1abc86650667019a419ec06b00360033f81aec19fb4300879c8094884b20254a65b91b7c86c8036b0375811b6842a09e105c0029a023bc4af424d9191c9cb802eaa175116fe0b8e02e3012910c9c8cfb466b0d868b9484008200276983b369dc80f1422a7c3cae0edf45b50775c1436770a3ca86856094890090d650401449b228681e6c8f474e39078710e048e06436401b281b1e0dbe06d7036e811ae88b60607868510d708665067b01a840d4c0aff0f19812913c4c0410423101f65187e0b8e0b2b0937425501700095285d544b782d9824cc30ec187c05de4308864e8eff8785076fc24dd096404a9423e02dbc24d424d9191c8cf60360072c825242c6d0b1c8ac602df1d9582002217c0868206e25061042080284650260811b91b5c9a274365020fc081c06f207030387c0b1c9cb602df03cd93b2a9c720357221dd0cd0336a0800893645cb82da83bae1dde46ad2199419ec1de30237236b9344e86ca041f81bc81c0c0e1f040da1639396c086b02df017111e6c879242550743c252473b4348c858e46df21b20381471a13b828702494d1a4682002219c10bc206e126c8c8e43322333d0cca066806ad019f00d841cb802eaa175139661292097c097f09530a9b02a71dc5860b857e8edd83b7d3a9e77062e521e4a38d08e064365036b8237419a00d84193a191c8529029401e490f5885b40607831ac0c8c8d7a435f219940cd006c0035701ae80baa85d4462b22dfc0cbc193a34108cf6433e233ed0cca0668066b01ae01af406b206c31d458e7082c6d0b1c8ac602df07540ec9471a00baa9d8a1dbf1d7c076fa76390a52747a3b0c1d7d4ec38175516cc1d8043641d828e8e1a158577876010d901d4f05d3a1714eb1c24dd172e06dc3acf1d713a3d09364e3422da81ab486ae4332819a019ec06780252223bc24a4753c126e8b9702eaa2e9d16cc05c50ead8758d0d900e1e02e2225fc0960126a08028d8f038501c30082085a6048b015b05af410050db886de4364036681b1e0dda06ff0104109e0885a15f71d3446ad21ab91abc86650334019a40d6006c0035f035d8191c85b4086a8315d18ac86464322a19540cb8193a08008b6a024a2249d08f00906103706f243650dd78200a71a00baa8ba7476fa2d980b8a0b8e0e7aa1f6515d4059a4383238390d940d970364838581c36041042d3024585af41e4933b08d5a433281ac033c672fe0cd019e21ab48d5e4332819a40d6006c006bb04354cfdc286c348a046e43eca36bd171c0d9705d3a1bb01ab48d5e4332819a41a2e06b00360035d833f686010e73813c10f6884d9053b83d1d117667c6174e85c505c701f650ad2059a457da6714382c2e5c09801a4642e2236f90d90387a1b5e9a2746cb813840dd813c220ec686e0e048e06436401b281b7c0dae0d23011b914340a1b07a3a3cd90f248c0f0d0a21ae10cca7202124e84b40ba90ac60269011f841f4100509e284f0426901384208412911136206e085c72c608028442021f041082e0095e8357235790cd006690687035d885142f5c2ef42da80b801756172e058e4ce505c485bf82e3c32741005126c8c8e42220111410f60441076fa1e490820897a06c7a1b250d9006ca037401bc40e0407060e3283cd938e41c6a03eca71a132dc84b20e422678d0d6086b24332819a01a5e06b8033e01b0809488534054723d1d187e0a7b031521850327472010cca06b80d0a0f478200219900d6006c00cfda1ae90cd00d0e04eda276909940996040da26ec2ef435691abc8665033481ac00d800d760cf199fb8d53a11a40b1c85be05b505d5822c0286813f489fb453709af8200a24dd1676059e059f02cfc0b4007d947d5a1f4536c81a460e2283cd908b00a1a0d22a21ec08821a270208223691b1e88c60364012a50de2672a09e81c2e421701110088a0edf43c9225e8386e9a6d4cf1a1ac10cca0cee38631aa442650276d1a1e8669033c82da808f012520b7c2e9a08009a4542a48153015360a1b07a3a1e49382685450d04233d90cf88665033401a140d1406b20cf186d59099409d744eda26dc082405de461309f68200a6e34344e1bd30da0a10440994041046c7a1b250d9006ca036e01ba01bd407020383026b837f608d742ce21728cb74129108ec1252126e846a046302c6d0b1c84a942ac812a809601beb04eba276d09b4086b03da25d9876fc24d90d0a8686468721994199c0668067b0345c0d6006c0035a01a6409489aa6453d026dc151c85de42990309817b687ac4318851a8200a24d9126e86250627069b533c687e943f421044099406b04358a1ac91ffe04104332833380cd00ffe06c7a1a281a5e068c033e01a881ff606c802c001ff00dd007e647fb026b80ff207e247f783fb81fd607f407f381fc80fe00fde07ed83f680fd80fd70dc98235d116c08c60d27212a509d404aa03f0212910fd48a7a07eb02a390a0c89ea0fc30936444d065b913ec84b2029a04a4849ba20fc08c40ad6059ba1c151c1e86c806cd01b581b9e08d74457812a509640c0f049b26bd509941b66076fa21ac13b6868546872343d0cca06680334833ac19ec0699033c812910a68047605472124514ec243a121e05ca0975040146df236fd0dc086c803650365c0e04070606cb0687c08208462056b0b378200225dc09780a870d042406919ec8cf7433e226d80cca0cce033401a140d1806b204ed2275d0840099608e80a0e8200224dd191c9ad34d7a8689c35fe88b6023502318095284aa0d908206d2034866443332333d14f406650667019a01a5e06b8034601b08151c8a6a0327230f80c5289eb0a0d09364647226d808620edf4d870275d33e006854332833d81a2e06c002522693914f40c3e0547229a832741005099004c903d6223e8360286c806c781041158c0b1b441f25398703c37a81c7c676a080288d7422b065b9082086c9436501c180b941672170c193a08008936449ba3239107e0462056b0206d166e86644667a1c150cca0668036401a281a5e06b8033e01b080dac08d7444d022bc095284b20252214d0151c8a7b0327218500c52850009f504004200a24dd191c9a90040da20fc136c1a2704ed21a150d0c86650667033d81a2e06b00360033781a2c06b40d570104108ac08d7446306939095286240cfe030f8095405de432721148132c0a6a13ed0d8f4364a1b200d940702038306a980ad22cde191c846a34ef040142170111410f6044103c9210411b1e86c946cb21b200d940d97038101c180dc00f47420026a181036866443352199419ac068506b38276d13b4899604db85de8647226d813b48685434321994199c0cf6068b81ac00d8006b402b482cdd08d21a4e458da189033f80c3e02ac817790c9c8996031b0bdb8200210050c4a1a1d0d22a111410f6044103c92104133c686c946cb21ac50d648d6743650365c199c0668066b01c180dc0068c033e019a810368569059ba3d1d136c0936449ba22d8118c0a0e4254a29e809541292347224de126e9a37423102b58166e8705438321b200d9406d606df840c512fc04c009530401449ba689c2062897e0260065b809528dbe437021b201b2e070206cb02c6d158c1042080286d646d721b200d940d8f070301041158c045616370a1b060787928200a417c2116104209fc854c13f504d009e30a1b0f250c57462b230980c28683e16fe1966191c8c3b061f017790c9c86b2433406c2849b225dc0978129219ec867c467da19940cd00cd6035c01ac81b0c67ee18763d1e191c8c57462b230980c2805de430e064e82990132433e02a3a187e283a1a5e86994332819a00d600d0e0cf189d783232674835d41994697c331c2a9451d0697c2e382524301cc0cc3338352435691ab68665066701a840d4805800b1506390a3516be0d6105b40bab0d5a4b5e8d5e853784b18357219150cd01afa1aec86691abd06be433406ae82d285aa84eba10884edc14e04fdc286c278c19941a2e283a0afc86c81bf50401449ba1eb1305c1ed2126c8c8e44a38295c0a580a5a052d81cd01cd60751075301de41dec07b607b703df80f8007c1049d812803030190c4300864841e2e8a160cb0810050bac9994024ca1b711b7486c803650363c0e2206d00208217992c4405f005ef85dc441f41208330e16f503d723ce909b4182b1475066443352199419ac06b806b391108200a24dd0bac86dc46dd236ed0d9006ca06cb8363c1b7c07110368036bc082085e64b11017c017be083e4cb6011f00f2a84a9450d10bf8200a40ac49bc10050bac8d8f0388810410bcc8ac7047d820e81e9c96eb3011083f0caca16780f788462056b064cd32743cea2364040042eb264d914340f3a43caa64e809329933436e236ed15ac0aeb03640365c0f78871106d7830fc0bcc88d7462b22f38113406b84a2a827bd0cca04ca0332081b8241012280f5c84da3207192f4575824580932885b436e21b20369410050bac9064446da1b201b5e871106cb817991b7606fe05ef81265085815f2126e8a1b09370497824348711471324f110d900d97036e041910dc010f8024ca2d1c2364090f07bb22359320c12a631d49908078ba286c9fe42858c82426dc96542268115c5d2631f64c0208008a3a4348a1a490cca0cce034281998bdac17590db886de4364036680da4071106ff01799209e0f76459f0303c2364091602b6085b826d0f3a8200a1759310413fb09e2013c00bcc8f1745e7028583150041042088422d158e0b3b05a382d181eec87bc460785e182c4418b803d725d990db88dba46dda1b200d940d97036a837980dec06d006d782359122e18be03caa185426bc84c82dd704d5041f223ec08c88a1f053f85208200262bc147494dc4332819b00d0a09da421084398200226e809b805de440da359d19ac19aa0800893746c7a365920be86c806cb82cec168e0b46036e01b801eec87bc424ca1269090408eb0bb301eb9181e1786051d226e809b805de43582359d09120665066b012a51a3e066a047d0206d1e9c8997144d0508050d0286c1e748795478ba6109136e09b60c2ea1001080286060af7a13a40bbc86650358a359d0d140cce066b027bd09f0868c0335022680c2a0c47040da3dd90a0c841105a3822d8082090ec11af040142eb261390822041046c7a366d0d9006ce06fd01c500bcc904f07bb22cf8bd8c10011036866443352199419ac066c03428359c087205de44cb09db8200a1759306686dc436f21b201b340d8f0388837f8082085e645638413c2fd615fa093284820c15828e82ecc1eba091008fa047d9029820021a450d248d264332833380cd006850358819c41a3412700503a1411117c8420061d827690c0c177a08028937426c8601c2fc48a1b027321ba50dd486c8036501b700d920dbf024ca5f1c24d416d0a39c10050bac8857042d012650db886de4364036680dd2071106ff017992fc48508050d0286c1e7484e543caa3c5d2fda860105ef815f116765f12209e0afb47bb22cec168c061503de249c1187e0d174bc3862a8b6983c5d142c0c0f2fb10937424ca12690910047c095306dc0933173303b4a5eb10dac8daf43640365c1b1e0dbe06dd97cd8acd068685b781005126e8499424d2215c0820847c024484a9820021759107e09c702f323ce9179c12ca02ef21ac11ace8665066b01a140cd409da4b8289d7851da4c8c322c185420a2935e435c22658a3ac1001080285d648b005c782e70174804ed2275d104e178045f382ef817fe178b02372589d1b1e86c8037e037e815f4841c02b2a40c408b007bc43caa26580bbc8f3a4358a59d093842d180f788f3a48d71270833286b88348a1a490cca0cce035c01ac4888410012e948b4705a303dd90f78970e4210021182ec807954200a5db4082084552a0d08eb047d83d390b6857061b1e86c9436401b280db806ea04e72245c16de126620a296fb4264826580d7086b946bb21994199c066903530353c0d600cea035501a680bbc88f70547230e80b2c859442e702e680b0805a516ad16f82c4f16fb0f2b06854687219940cd006b0035d0315918ae911c02ef21848184c0f7643caa2d1c08b011ba0bac8bfa0b9185c9d0be0179a0800897a0547234bd0d3286650334019901a1c09da4218821ac40dc17592e4605e642f716f9838a24f110d9c057a06cd96278200a20fc085408db45a382d181eec87bc4b870275d0d0a8d0e4332819a00d6006ba222104004b82044410d608d674332833580d0a066a2dfb082710370400435c21ae90cca06680332034381036882713b506150acd90518b7a21b250d9406ea09cd0917093304014b13a1041168e057a07bb25b8d0d9006e909cd15ae026483d3911f6049a441f236e90d941b420db806f1024ca1269264208fb03caa3d390c2a04c926bd05d6462301799182e8711436407188b0985afd09dc121a481281c5122c006ce06cd843e02c4e8b4705a3015e81eec87bc4b47059f02c4013c40ed310f82d7106651ab50665033481ac01aec444225fe34be0802963942640593c0ed2965d08b005a25179c169844e303ce929e8883702082363d1b2c86c806cb81b700dc016a003caa30989af424dd133e08ae07a7212a528ec8b660244849982eb217990e2886ce06cd8589d168e0b4607bb21ef10c240c57435c219941a2e49ca2cd00f4e4b39859f029ae079549af218541eec8b470b13a417d16cc51ce23640f3a446da4b28168c05de43de2547c358c33383464100117ce04e202ef23ce90f5c86b14667019c00d1806922c1d05d644cf826980f2a935e430a83dd9271e0b4702f325344b13c10050bac86d6493721b2016cc0d8f0388851cc1e9c89a6026901799138c104212f40b6e0547234bd0d3086994332833380cd00d170358034580d7c06464322a58f00bbc85f602820f3a8a3b017a82c203d3a204a04f148b0037590d900d8f0b13a2d1c1eec95f003b4a25e82c408a8e430901a6918ae86691aed0401446da11b908540410422a856b83cac25e816dc0a8e4697a1a650d3486650334019a40d6006be06bb04f182ef443e01e7486042c1504f804cf879589380281d14748847117d15ef433281a2821aa86b14667019c00d18069209380281d0f7888b605a30236d0dac90254364013200e224fc2151c8d2f433281ac086ac104108a812a616de4fee1a2e06b002ef217d017d614120f728b3f0ade01da512f405b6087c03ce92bb68c060302817790d60866506978a8e8547210011a5e8699434d219940cd00669033201ac01a7e0d76062b2315d187605de45eb015d10864043610370a7f09530c5646bb22a390cd21a6a204c389a18d605144a38064686670d7b836406d6848f8502916cc14cf426c830382b1407954285056542b4a953a4208856ac79d4226808ac14cd250512ca0a55256650cca0c26035c0c57879d24b282a4c86c8036b053d11134159946130315d26b813ea199c345a2b1a85de434623338358c132026bc8c26030a85321199c068c079d24b2824e0150f0bbd0401449ba43e02a8e84c8026801344133e0f4e4ab1a2f9c138c0f3a42082363d1b2c86c806cb81b580db807080370053d108b008ae0254a55a5116c096f0503a24bd1a2e88eb27230c4605cb8236d0b488b1f0a8794778200210050bac8c4605cb8535d0bcc883f021501c4524a48f3a4364050a10dac070804130289911b688d6468fa11600cca05a4466f8345c163e08be140f1507444d0116008aa0f764a9d054f10dac86c8079d24b28a9343ce9259454d2080285d645fd0271809e2936908210c460a9321b201bac07180a8e813c511b688b60503a1a31199c0c16435893b882eb21c440bcc8bce02ef21ac52a1e8cce03461272862302e5c0e1005a4458f8543c0bbc8ab603090315d0d728cce05bf01a9058b410010d6086b14332833380d3c0670034613c78a82853d079d417590dac8dae46d7a1b200d940d9706ef01c440de406ec0278a2fe80bcc85ee04f389fa82f705e6846b211b9116c0a07468ba1a310cca0cce035c01ac418ac8c5748ea030fc3de4365c368c24dd0dac8dae436401b281b7c06f20254a14e04fbc1a440d600a3b431e05de85bf05d58200a175909a004d10208217991b3686ce0e290c0e087c14c087bb21ae50c2a0cce068b04fa8200233781a2c53120a7027fa13de94584201045285c384b1879d251f90822149a03caa52a90cca066e034501ae028200c56482884a0813bc8c3f07bb21bb10f788d9702d1036bc237410010cc806b0040da526c0bbc8c26062ba4d790d748bda0334034fc0ae288460ae904de25950937422a8134013bc8dd646eba1bb10d9006ca06cb836f81bbc06f206d78279c13f488d644fba1840116c0538062ba12a50d7088c6033281ef11a2e43ea28a684c80a3701e55133e14731e9d0b7e0c2d05de4635147282ef21994358431ac0c8c8a2746bda333834841001080285d649af230980c2a145504f7a5161107e0402020824dbc08a48d9b433721b380cca071403580179917ce177a08009252420914288345250bc68b41001080289de46eb2375d0dd886c803650365c1b1e06d206df01b981bbc0711039001bc81b5e070902082279c107e11b209292235911b6889a0a1181e552850882704f7a4d790d148d16461301994199c06b0035c8177918ac8bef25950400440da10e10cc886650cd9093742eb2323d188c0b97045701160095285a444878216d0adc0b2e02f3212e90a820a8f0653a30bc27e4132009a0079544f7a13e10c2a114a27c486010603018140bbc86b04358a1994199c068a033801a300d2413fa027824a709dbc136427ea883f0939022f887744edc278804f1426403ce9080085d64284849c0140e8504445f2311c108e04f803caa13440bcc84e221a7040042eb24c2426b40795428504e9c276e04f144ef22fe809b213c402f322dac277086b04358a1994199c069e035c019c00d180c56479d230fc2650281e18ac85f60c8b0401449ba1c451c4c871443640365c0d9c06d6036e01b801b364eae179c4c960802893746eb21bb11bb486c806cb836681b1e0dbe06d781b7808208499424d220d8985c10050bac84c809af230980c2a136709bf21364271e05e644d38269808208f4e46c7a1b200db8049a447584c950d608665068f8a26820022f9c0bbc8f3a435821ac50cca0cce033701a280ce0068c04f7a281d24e00452420108be82002175926de05e645f3817790d608665033701a2813de845242010104816ce4832080285d644d3817c0082084f046c7a1b206eb410050e228714436401b380db80d9b024d220e8208413e118ae8d16466706b98200a175921a410f8098b84cf109a004d10208217991b1e8be7036401b70093488eb05b5842f91a3e86904332833380d6006b906bd8177918ae85ea0c8d069143328d1f82002175909e289de426c82fe80bcc8bce05b384c950d6086b14332833380d3c0670034603ce9140e9270045f2109408402b9e0bbc92ca1e75069143328d7a849ba115408f808d644fd225bc095289e74370a366837841005126e8711471321c510d900d97036701b580db806e006cd90c5823e10c0863505de841f84a70260610f826090bf60bcd11b225fd0daf46cb836ec122c12660cca1a4611b688d6444d04b1425ae09de426404ba40f2a89ef468b233380d720c57462b24144184c0f7642ef2168818741ef20800845804cf83dd91e9c92d9435c21ae50cca0cce033201a40103688f6217d0711436406dc862ba474862b410050bac84d9042b8271809328f3a436e21b200e2205e645e70177918760c56428221ae10cca345e080086b043592359d0cca0668066b0351c0d7006a2033503159103692b203de216000b440f76455b90d6861f8f3a8200a4a34082091b2046da2359168e0b46044d03dd90f789110435c21ae50cca0cce068b834580d201272094ca3759209686c81b7d09de4264027bc0f2a90be479d223ac24e0849a426c81b71249e13c220be8b4705a303dd90f789110435c219941a2e49f60932890f09530455022b01e551eec850a20a30d8f46cda417d0d9006ce05a3037580e2807bc490d013c109b20f3a4284830fc282410050dac8daf4812a1b201b2e0d8f0388836ec0dd8121a024ca126909e0883a042b84108200a2cec167e1160482f81ee50dac86c80388848682116107608210b66087f843e0926c1b200e22486a0800923442088206d0cc8866a4332833580cdc068a034f01ae01ace123d062b2477087f42cf8167e1160422901ee5204a84c80268027bc3cac10050bac91d5436b236bd0d900d9706c781c440dd806fe02082486d1676059e059f81ef10f728ad60812a486815f484f042f9027182f34485c87f417590c1406090bcd04004906047e818ac86b8435d219940cd00664069f8444440dc10010d608d674332833580d14069e06b501ae00cd40574462ba206d08320ab7055d820b813de185a080091dc434f234f91a7e86650667019a00cc80cdf068b8335c19bc0d16035d0206d21f28c57455d047942238177a0bac8bce05eb830980c2405e6445302fe821d4277a080085744573a473817dc081b455d85de88b011c282d103dd91e748612061d85de82d110318332219a90cca0cd6034f01ae01ace0ae7462b2315d17dc0bd60bbd040048b42460016de07b948d522ae81036866443352199419ac069e035c0359c229e315a08c41193479d21ef11a2e8c3f033281ae062b4100115bc0574434f234f91a7e86650667019a00cc80d17035081ac019ae0d16035201ae810368c56462ba464c11ac919211b708b621fb089a08c0827790dd88d970384846240f78858021c90c4605cb82c7c187405a442ef21160184c1e56099043aa080284d902150236d1e748b6f03dca45cc0ae8869e43328337c1a2e43c608008aba02ad0206d1eec866442d1019940f7886b8061f8c568200a10411b1e8d9b436401b381bac071422b70b3b02cf02cf80f7890311eed040048a58206d0cc8866a4332833580d3c06b806b38315921fc85744573a157017dc177a080085d6488da44b013bc84c802f80179917ce060903dca2ae80ae8869e469f234fd0cca0cce03340353c0d600cd7068b01aa80d7405a502ef243a918ae85ea020a85ac82eb22fe80bcc8bce030501ee515740574434f234fd0cca0668035801ae80bbc8c56461d8f3a8278a13c1099004d9088402359116c110c05b781ee5157415d218ac8c57461d018482ef41a790cca0d1705038f3a844d02dbc0f728aba02ba234f9199c0cd7068b10ea860702dbc3dcc11881e7487bc461f8506887ba142479d436bd1b2e06ec0278213641e748a074282230fc45f43ce90a12281e0dac86c81b1f041a447b03d39133e0795428509ef8200a37590dd886c806cb8363c1b5e041042310236d11ac85a2044d03dd916fc16260c0406040bbd0a3a0f5d0401449ba37590dd88dda43640365c1b340d8f06df036bc0dbc104b024ca12690820847c022a812a512de235a0990099f05130f4e849b232390b7205ba174f040044438111020228a1608498206d0cc88ccf4335219940cd00cd6034281ae00cf80d67084c24270167e0608062b2315d213c8bd713b705de45f789da849b232390c980c9a0949093647cf81ee4252417590be026ba08008aa702aa01ed81f0e90054826a199434f410052100049a46dda1b791b2e0d9a06d7837f808dc841c0afd0401441b020ec08dc90660afd093742372236d115e0461095304014835812651b7686de46cb836681b5e0dfe046da215857dc10050852042c046da2bed1b5e8d970dfd0401436b01b7011b6842909330d8f46cb21b201b2e06d6036e01b800932849a449ba11b911b6895f04b784a9859f0185462bc2d1c0ac415fa167e060815cd0401449ba1bb11bb48d9706cd036bc0dbc0499424d210a4121e08d644af84a9822b023ec093485d6436e236e90d9006ca038881b400bcc8564107d0401449ba236d08dc8462046301158115e04104254a36591b2e1b820bac86d646d7a1b201b2e07110376013c513bc8bfa030505e68200224d91efc0f9707db900c8200a24dd112c089711ad0400449b23c5c1e340790040da1291199e86680cf9093643ca81e6825241001126c8664067b0206d0f901292

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20007 24102 == pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20007 24102 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩⟩, ⟨(sz.scStep1C 6 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 8 1 (by decide))⟩, ⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩, ⟨(sz.scPropC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩, ⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scCapC 17 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124)) (b28 : f 28 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b49 : f 49 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [56, 65, 85, 86, 97, 99, 106, 113, 121, 128, 145, 174, 193, 212, 215, 248] := by
    by_contra hno
    have : (pos 28 ||| neg 32 ||| neg 42 ||| pos 43 ||| neg 48 ||| neg 49 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b28 b32 b42 b43 b48 b49 b53 b56 b60 b64 b72 b87 b96 b106 b107 b124

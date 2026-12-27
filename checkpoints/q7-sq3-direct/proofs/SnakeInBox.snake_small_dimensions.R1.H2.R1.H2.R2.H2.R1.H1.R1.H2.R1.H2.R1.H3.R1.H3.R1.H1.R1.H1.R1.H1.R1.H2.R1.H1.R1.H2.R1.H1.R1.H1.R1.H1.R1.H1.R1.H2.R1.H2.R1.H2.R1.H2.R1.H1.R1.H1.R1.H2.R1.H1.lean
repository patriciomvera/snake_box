import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 79790579942186610048679940) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 79791760605869320014209028) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 80999653353768227677749252) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 44531361898505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 55528088969221) (leaf 55528894275589)))) (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810447) (leaf 61026049777679))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834789) (.fork (leaf 33538661834773) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 99517816152213)))) (.fork (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))))) (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 100617327796375))) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55531042021381))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 44535120453701) (.fork (leaf 40136939708425) (leaf 44535120453641)))))) (.fork (.fork (.fork (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128107668906183) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59928551710733)))) (.fork (.fork (leaf 59929625501773) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405532717255) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 131406606491847) (leaf 139639713815582235803861190)))))) (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 46734814781461)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263274913940)) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 123709622493337) (leaf 119311307448473))) (.fork (leaf 123709622395033) (.fork (leaf 142662397308512430458568904) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))))) (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 141302345490653)) (.fork (leaf 141302345490649) (.fork (leaf 141302345474265) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 128108608430249) (leaf 128108474212521))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 66528440393785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4292881)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361))))) (.fork (.fork (.fork (leaf 4292897) (leaf 4325665)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4440533) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4456937))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))))) (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4522497)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 117657408552976) (leaf 14698020880))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 136349106503696) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083)))) (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 14362001467)) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 1990715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 14698594390) (leaf 123159664394326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048)))))) (.fork (.fork (.fork (.fork (leaf 38656098346) (leaf 39193231434)) (.fork (leaf 39327498320) (.fork (leaf 39595999320) (leaf 40401535092)))) (.fork (.fork (leaf 40535769206) (.fork (leaf 5538369) (leaf 5620389))) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 48995361355) (leaf 6062811)) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 6324987)))) (.fork (.fork (leaf 6406917) (.fork (leaf 6488847) (leaf 6570777))) (.fork (leaf 54633194075) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x20023ffcc9be840c04c3e2ec8200212451ffe64c8440b811a4125e0e86076d83b9c0eec0efa03bf21e001e0e63934280014081dbe875e723182618c8ae1de21ffe64bf43c603d9c0f680f7607bba3decc7057ea6c8788b5b303483ffcc970874e2fbd075687ff992cd1ddc0efe42db62ef87ff992950f9007c903f223f2c1f9c63984280014081e8e8ecf44c31915f1cec3ffcc9428f9642db5bc285d7a32791ffe64483244a316c0c5c0c5e031801f00177407ea71c9a14000a0205020543814f00a800f4e476b226189ad20c9a1fbd0fff323881fa01fac07bc03e503ffc09c863ef07d523ffcc38085000281191dc0f4887687089166387ff814000a0407a443b43731a608d91b51ed40f9e1e94e393b230a3a581d6c63934280014081d1c874044c31918915b76c1ac8ae3a7ec8aa87c131c9a14000a040f3e4763a2618c6dc0f6e7089176a506a416d80984644b07d583ebcc6c48500028101e8541677e6eb5fe0fdf2e4ae39382ec23ffc179c0c1e03e603f680fd285b62fe7216d80fdc8c160fad05d8464fa3ffcc764640545e702f3c0bd00c1e06130309c1854065e065f01d640f0407cc07ed01fa50984642142811908cc4f261d90fad639f2e225c7d83b5389e40facd6a642bd01390ac3a61d9428001e9973aea0d451a5836ec0dcc8dce43742eddc0dd80711038a036d80db80dbe06ed837f81c8e070e87910fff31fca3aa81df6079403e401f240fc88fce31cc21408b99f8e76c0d263f3420a03bb8c5125e710ef30fff31f701f281f2d7b4e15b77132c7a263d831f423e780ec88502c72705d8464fb8f790bd20c5b065d81fb01dae850231e0dec4b1c9a14081d940ec731e6179c4765c1d380eb00eb703a0a1408beec61100ea1045e04c318f2d104c074ebef70adbc76705d871e022a5c153c0a9f07b583e681f3e07d02e6fb6bfef2258e80c7788f6a07cf6399b1dc21ef80f8062c41edd05d8464fb6c04c726e39c6d7fdc95820023ffc0814087a03a101d101d2c0e9b03aa03aad1d5e0eb631c9a14001d1ce3a0074fb7106d6cc2b6ef38c14040c198be6c4e81f521f5e0ecb44c30e186e1dc3ffc1d540efb03f223f38c71a8f2703e401f241f9407e6c4eb040071c4a10301e37894e175ee38145df03e7cc7040fae6d7f8fde856ddf6a820038ded08140e9b3134b6bfc75d42ebdc6e88bbb07cd18dd5b5fe3f6ebed43eaec6da8f6a07b598db81edc85b6bd775aff1f0d6364456d98d94c6ce5aff03e95ca9854b942ab182570f83c358d890eed8a4ac3f063064302984401f0e5d7545ad81220aa3484c203ec2f73d0cf00606060b81b010d8286c2433e033ec19fc0d160354035580d3806a1034a034fcc6245f9b4a6298ce5201c8e6e439c21ce51b6c0dbb06df037bc1cad6f3ac64c0c9f43d0b30611b760dde039c1842c4b428a5f0535814e014de07ac4330212851476066102512160827a18c5c14ae099b2941a73f02080a11821e1236ec0942889e06f30393c0e70803e147607ac44eb15e350c5134f2c614900e473721ce11b6c0dbb06f7836e91db510b814ae099b0e7e5707b17cb84407c3c3e1d0fa286783159228ec1eac84c22c8018be8ade81d92165d5d221ffe5fd0315898bb908d2074203b703bf90f0462613144877987ff98ba91e360f27c4ab05d847ff98b79179c0bcf075781e000fd2876a716f989e43eb42b6f05d43ffcc5a60fd6075581df81f2c5c4c456d83ffc1faee25ac56562c943aa03be80f920fce316522d6cbf9c8adbc3d96274baff62c743bb6293b15d18b0cc566daffc4c50e96074d83ad8a0ec874042cb02cb80ea2c1231d3f0b5b315b23ad80b6d7f3ac5668adb2d7fdfe4b0885fd7833c6218822f18a650cf00f0e315221e709b508b5b1ae221e181d740f8607e7dcad87ff98a741d56077e079501ef00fc97f6e0f380eba03c303f3efefc3ffcc5208776077d01df90f0062912fb50778ad7f878687ff98a210828049e077f21e08bed6daff1e1d05d8464fa3ffcc4f08bce05e7819781e5c07e944c3189e40face25943f7228fb0e6d6bfc3f7589cd1e4e07c930f636bfc7e7c3ffcc4b2e26e478d9894c79558981130c6267474d989a0bed43a7e95371ed2c4c25fd76d7f97f9116b60f86b95b0adbc2210fff07eb03e58b8988adb1ae2228fb0e043ffcc4a26247478d83ca91e5c5b142fb50f1e820023ffc08100e96074d83aad1d5e62316d7f97daae20d89090eec0f6b07cd98863118c3ffcc4768b5b2ff438865c43085b60efd623643c001e19b5fe5e71c433621803f701e18c0d20f8607ff9887d130c07d2311421e681f3c5fe845add7f9875d01f44c446079c2fd5dcad856d81e70bfb08b5bbfd10f2a03e503e58b898dfe8456ddfe9ae1f03ffcc40c8a97077703da80f9007ca43e603e78c40e8986310422b6cc4128b5bb23f53bb6e0f5f6a1f0f554d0ec95aff30fc01390c400878230f507d687ff987f01f5487d4c3ed0fff308803bf80fc987d61ffe5f751f2d0488afe50fff0272179c5c3a8611005ad81ef00b6861ad1f7f0fce30dd87d487ff98774c3c88c1e07e517da83f443ffcc3b28e9a077583d9c0f9487ccc2210fff03f303f68bed41faa1ffe61d430e021fa509858736193e8fff032e03ad81e0e0f7f30880fd6864fa3ffcc380865e065f03abc0f000f7b03f4a16d8ad4cdcbf02bd5f5d87ff986ecbce285b603de61b883aa03be81eed80361ffe5e7145ad816d80b680eab03bf03ddc1fae8fbf433c18448bb1c6118422f03ffc0a0a5da72a9a0266c14ae1e9f46dd8372c1bcc0dfa06ff838181c36071c30ada1814465c8606027521b010d8286c246f7a1be10df4867c067d833f81b6c06dc06df01b401b5c069c035081a501a7e0dab036d0381c1c1c0dda0a6282758c2bcd6c8665702a3cc2dee13403d2213b0c1facd3c44efa13c10c39808e193c8c9f47ff83ed90b2c51ff429f141001956866c033021998199c0a1f44f3a23b811d6227e1ffe0f5e451de115864fb809dc242dda930a782a590a700a6f033021285170e089e47ed040047ff82a3cc26a0f5e451d819043230c5e9036821b49a962067c067f035181a9c06bc06bf0355c140c6134426a01378aa74082a69e9381984dd827391bde86f846db01b700e5406e10396136bc0bb08c9f708f827fd188e0c46033022f590ccc0ccead4f0fff306907a4845d822e80942882a69c602278156c4ebe1ffe07686ed3e11387ff945587af4f2c911f41b99b9808dae0b6c60d8306c979c50f91834e0a3c5518519721b010d848d86433e033f819fe069a035201b401b560d47a57905d8464fa3ffcc1ec85e9065d17da87eb4327d1ffe60da03ab03bf80f780f9603f217b09c02a51ff44cd8295c423005962a9a07a7d1f6c8dbb3019a37e81bfe04ec2b549710c09428660433932e2b06c60d5849fdf6a874f03bbc0fa17dc2bed48eaa07e7600d82003823d14ee0a7b02980299cc18e840c079716c50c0143c7ac18ad54d0fa305d847ff97f40b8f61223305b22f38179e078203f4a1f59c17005b6ad4d057a02cb5f6f87ff98258bfdee06107ff982b5093c0efe6abf8f0e864f2327d1ffe5fe270069799d16b605b602da01ef0c04e8f5e47dfb17e10da0867c036a032ad0cc260153019b80510ce571260bb08c9f47ff817a419740fd66fb55fed82ec2327d1ffe608242f4817a80cb80cba03cd03e781facdfed4911df6a82ec2327d1ffe606e45e7817a00cbc0cbe03ac81e081e5c07cc03f4a488c098407d642db17d50ad4c857abda36005456d98028bfd6606843c75c7b87ff9818d152e07c82fb507ca87ff981811ddf7fc21ffe600d2f33a2d6c0b6c0efe03de016d01fae8fbf433c1809dc02a0fff302083d79147619185afb8ccd1149e099b0f4fb80cd1b76061c06fd037fc0c5484ec061584f0864fa295c42301e9f7019b8051aa680dbb0339037e81bfe0e1b0330213b2ed2c295c133621180f4fb54d01b760dfa06ff81c7009d804f07011d35e87ff83ed90b2c5af5bea50c9f6e2195aa4160e044e033021285173c0592458fa11700ae8082a6e5a04eaaed3d149852b88460a69a8dbb06fd037fc1c375b221ffe0efb2fb087e487ff8261c1e360f272fb50f2a82003800908196c561ffe5feb2ff7a2a5c1ddc078e07b501f200f948f875c1b0130824b886782aa6a28ec1eacd900ae915f701f2d5c7b0911dfd787cf0488c7d7c24fc0e9d7dfe16b779c6bfc48adb078701e18b8988fdfbf9d0eba03c3171eefef43e1afecc3c381f9e0f8607ff83f5d7b9772b6b9e975fe1ffe0faa43e201f580fa8077907d7dfc2849f81d66fbfd7f040f8807d607b701f501e3e0e9f2fe1214081d9689862fd5d01aafd5dd75ad7f95fccbf705f9f284501d800e80508b0767dfac8597141d8b8f65faf47b581f241f365fab0261501a83f703e181f9e5ca545ad97e9d0f6cdaff0f855f95428001408bf3e5fa107b75f9ea6d403b1efcf54f003e257e6d9b500f1fbf330ecb6d7f876c84c3136a00f42d992885d5f8b03bc01f101edc0f1f07d583a7c09105caa433c59f1ad7f97e111d5c5f85422f02cba753536a03b4c1e181d745c7b2de103e1ae5543ffc0824082603ab37de1beec05b60ea15f762f388750ad7f8ebb874f03bbc1f3607d003e2216dae7a57d60bed2849e03c101de50b6d79c6beca07d403ec37b52cf8d7d70bec08fcb07e7016daebfc16d8bd7604c22837ded1849f81d640eb805b6bccf0678078703aec7b965ebb2f5edcbf87ff81fa41fac075603bf03bf81e5607bc07cb01f901fae86782e2630a98bda68fff05ad816d01f7e991820a323d790a820a77029f17bb81ffe534d6ed3836eca2920dcf06fd037fc1c0c0e1b073f17bc40ed0d6c8452b8266c151e5f01427a026ec139c86f8436e03838be280c5a4316230b80c3832cc04ffa325d117608ba031a14e3050fc2ebd193c86cc46cd236790cf80cfb034081a200d8006d406d781a30a08050e54655a2e3c0c7c37fd29f50c9e47ff818940f4884ec2810b76940d988d9a467b219f019f6066c036a036bca08032ae1ffe5ee60b3187a4864f312a5bb42504106cd232ad19f60dafa0810491464f340850d988d9a433e033ec0da80daf2820032ad187e063e1a9022e3c447c84994251148c851fd072ae2622b6ef6141761193edec445e703098184e0614061501790195e065a03eb37adc3b5575fdbce23ebe1ffe07e907eb01f90bcce3eaa1f960fcebaff0fff03de23df80f8376ce08bc5c4402cb01fc909105eab4a62a1a51b5ea8cfe036108cb83f741fb9bce65e7f454781524bd0607a66f50236ec46ba8605bd2d0dcb06ff8381809e084f26e5c227ed129e04e6298c04908376038ec0e4207362f3a01241123e86482f45816647f2d0c567abad073121c811d80ddcdafd436e01c08f9d4f8287c1c3edf6dd4532c92180cb68a52e984e06eda37791b6c0dbb06eb0389c6ef175a613764206147632ba0f6105d8464fa3ffcbcce86310633832ec0eb807852e3e0fd687ff979850a400e9703ba176d47bbc3ffcbcb68eb703c201f00bb6a1faa1ffe5e5543ac01e040f7c5db50fd10fff2f20a19d80cf00a872f25a3a580e980eea2ed987bc9ae223c380f385e422f2281f46f22421eae1dc3aec0f0d72b61d7773221ffe5e1b428001408bc620756077f01ef00ed087a46eda236ec1b9e0dde260892e01993d78a9088004410747a1d0508ccc3161b9f5e222f13226181d7d72faa4668770475f34e71b054327d0a480525052703ba81d8edcb51e7d0fff2f09211000884093e03ab21308bbe45594ab390fff2ed8177f40efc0efe079501ef00f945db446dd8373c1bbc0fff07ebb5a881ffe0fb668a4971680ed08596bb355db6446d0236c1276081e049b177b81decdc6646eb371b46ed4fd100df20714072b569182bd01308bbce900e4737236d81bad719abbac091b46eb2375d0dd88dda46db01b701b760dbe06fb81ca81b940dfe072f81be89b5f5552bb805dcb46dd839589b5e05d8438881c5041b68aee45f70abe864fa373c1bf40dff0392045697ac8966302760d7340cd2828eb8c805d8437c81c501cac4daf02bb22bb909d28ab79b615db32e64523386dd5daa877383c5c1ed575fe1ffe0742074b03aadb9903890b8770e56baed0dbf6b52529586ef354c86efc327d133656c8466704f0836a236ad0cf80cfe036601b08465d12a61ffe5c442dad1763d14760f5e69a6b71881b760dde28a49662aec4345251bbc8ddf46dd836f81cad54e21ffe5d80277036bd4728414c5287b94ca83d2418168a3d75d50fa8dcbc43932393d1b6c0dbb036d01ca89b5f7212193edd1d429202938126e065807b737599ba9885960763a261ae97c39180e4c05c4175d04e407c3219e0ba960f3e4261175310af43d7646dd8372c1b9e0dff03981755483ce845eb97105d843128e7c1186e8df642f8017d00dc00e2b15dd56870f713e0a1f070122009845d452b4407b882bd174fdba5e0ec74a6296ea1eab4e508a04286cc46cd21b390cf80cfb067f834f80d4006b2036a01ad00d585d2b0763af5d91b760dcf06ffdcdd822f053147aac89d62932a28ecab3687aa46dd94d79b8c40dcb06ff8d730248572fc091004c22e868fa281f4cbe8246dd81be41cac5ca56cf8b73e1b7e0900e660adbce8272172957d1459f1430288cb90d8086c246c3a19f019fc0681068b01a500d005cf842cb053147ab8dba82e6387a18765b719dac3a163c86130fff07b581f241f2c84c226eea389d0e288e2a46db036ec1b7c0ddb07370393c22b48dda0807017598242b76e09210eca44c34dd182ec28ee10db48dbf46db01b801bde0e27072b9673c9b5e0bd64274a18102bb4327d16de05b80767a2618b966dcc10ba93d77b9735abab8770dde46dd836e81cac4daf982f072657474daf833c5c83885835616dbc4327d16de05b8ac33054a85c904f242782133844fc2619d04c415c6f7d58650e4c8e4f46db036ec0db572121fbe07d203f75ca583ec213084e408b2e0b5fdc9482610fa280fb0dc952e4d81db1165c16bf02441436c3d457264b23f406a2d708d87434081a02e49c1400b5b21ea2b9125c8d03b63427c091050dd0f51107346dd836e80df28eda165c0b2b03b621f7995117026b90017620cec07ee07efdc68837c81c501cad3702ad4c1f5a09854c6e1ffe0746076f03c680f280f2b43cc03cdc1e74daff078fa16d8ab0204c29e950db606df01ca80df40e2aad2304c2b8770779b87708da046d891e86dd9100c8ad437591bb48db606df01b680e5406fa26d7d02782342233db8a80490448fb41acf7dc37591bb48db606df01b680e540e2a26d7d05187ff83ea9b5fe3f5e193e8625067b2198128361cfa0b2d6ca20a5c0c3609e10400420516bfc74fc1001102e5aff0ef14f4a2e1c23c6ed90d6efcb7845bf02e13a1f380ec887d147c3a19e0182c37e76e1521400885c3cfeae348b2b26b607c5ae08b6bfc1d96cdae064fb40d079703d52546f28aa0448e270f45cd82e689bb28dbb0330218141cac05c1066b1409dc0643ae80f0c0fdb07ef01f080ed887d86e045b088595d033adf8a18142d7086c043612361d0cf80cfe0340834780d280680094b84a189c6a8dbb06dd01be41cac502707b3228e8a0696bc6a069406a08bc05022df101f441d74078607ed83f780f8407d8459705afc0f508488b69706782de4b6f30b5fe0fab074f81de01f5c07b62dad03e997aa4b76206dd81be488f4872846df16f38a075406a0c0a534b09d507ce1c1b15c687c3d6f19706c3d991f0f5aff07d583eb8b60f67c6152e07c46d7f87d2856d96db4b70e5233454b83a6c0eec07b407cd03e7c0f40d30e43e936ddd0a000596033c16ca07c1c3e0a0a628fb7dab168491430301820465c86c04360a1b091b0e867c067d833f80d020d5606b3836b80d3806a1069f835981b56068004eb1499514ee053e269e23258a40693cb43130229c199685bc093352844200212450cf05b7a4205021ec087c0e9b075701d68b6ae4dd00e815b742dbbd233a9a7922582ec22a78153f6d6ea4668a9703bb01ed01f340f9f2dad530e827a16da90f68fa2ab6d08776b6a105d86919a2a5c153c0a9f074d83e681f3e530e43e9219e0b69edb5a0b338eca82810165812ef4d2a0a045b5342cb15a243a8d41d95d1ad38a465d0488b6475b4b479783e680fd96c8e0bb08c9f6d8996c0c9e9405d86d91a2a5c153c0a9f02a803a6c0eec0f1b076521408b66607c4459716bac0f8cbdf6106196baa23d42b6ca61c85962ac5a18140fa4a32e4361233f80d2814c5a61356a54b72a1b010d84db1c1b0f37e74302db168200210300f38daff29198f1e833e033f80d020d16034a01a028115437260c43c79b5fe1e72b60a5b0f454b81e39ecbd1008b61085d8454f02a7c9ba2daffb5fd37e74302d39aad7fdad982ec2327d0bd205ea03188319e98dc2b6ed4a41f49ecbc12851bb686ee46db01b701bac06ea0487c1218695340a10d0206d62cf504004248b4e25122c88f7047d39cf828150978393239391b6c06dc073701c60193edadf46238198116ff4d3a0b228b1f445d8de040942889e0b0d0fff03c303ae81fbc0fdb07ebb6ae00ed889862d660e184ade68605a73b05b126d4218142d7086c043612361d0cf80cfe0340834780d280680094b84a18b574570e2d4b0f6688073306439c411780a040b2e284b81f79091004c22d5421524201c873846dd9430998308b5b0302cf5fad4b8b4ed0c0a50db45b3930611b760dde06f30386cb5368a6f2cc984a1854b284e114b60b9a49230b5ba1b70a3a2cfac499820022ebd1ffe0678060b169b1130e04c40262813181d0e0745076d01db81e2c0f17078d83c9c1e548796079701e640f340807040702edc098404882d3a83afd0a055e76b4e68b5b79b35a70459590ec43c84757841748a3b1e03078985d7a3279b4b4862e062f0329c0ca8075a078301768177406510329169701dacb4989b51050205975750ad29b695908bc34949b510769428102cbab8ec1220b3f059fb2d25a1d50b4985a461d9f045ea0e90fff2cf883aacb48c50740ed10502059705d58a12e05b007ff967cd14765a0b03f483f580eac0efe079581ef01f2c07e407af21e911f6c89bb05358295c13365a21423c04101ad4009ce482021be91b760dbe06ef037981bb4332229eb32df430e0273920808def437d236ec1b6c0dbe06ef038180db40dda03911452413feb28645b7222ec1174048629c6091a864fb67c516de05b8075503bec0f2807c903d723d1d137604c22cfe22d9cb0023efa221158661ffe0f762cf88f7787ff83be8b3e21dfa122c84712e250b2e2b8cce93abf921308193ed9ce429001494149c0e9603a603b9c1dd40f1a07b59677516b60b67284521ee90a040b2eb00305b0284521408165c12232876acb7d1e7c8a3b030e01ea9137609fb4a500e0684cf4ca382ec2327db3208500028115fe0b37e85e902f5018c418ce075c03c2941dd16b74c6eb23659a12cc0166d8b36e59b8685d4b6e83a059b5843d59b583a2166cd0e8d42a20bb0d0a8422001104088407414747a11910dcc8dce46e7a36d80db80dbb038081ca81bfc06f976e30b5b2bf983af8244a874103b0110180eccd9921435a7a7d11d60dbb06f34e808475ce8082a493568807565e0b2ca8469046d0236c0e84077403c101e14b3088b2e2bfb8ebeacbe965f916be597f0ef953641d7d0b9628df4a8196750b5b05b395fcc0ef8d8011d7d087a074303a5c0eb2075c2cb3965b116b60b672bf983a9db0021d060b6057f303a0b503d14774e16165c57f70e83580e2c93965810eec07b4b23d5942477301e301ef65958459703b19692d2dbab2580ec66caa0d25a80d42d6c16ce07b94e020645818b49918061581ea5b20053b546dd837e81bfe594412d6079e827a013b1052410010922d91e4235011b01db607802c95164b0a70c501a45b383bddb2628a3b03b8b6402bce4d8358d563d93627c0b8ed75cc1178b2512dba165c53b945add80f83a203a6c1d5e507669dfa2cb816b60740681ad034ac8c23e6cb23405b0a7810b2e02d857f6ac7f816c0afe6590d280d22d9cb22007607745590e2c00d907ac008f2683b526859a81e8a3b03d8229acd04d406916ce0ece6a07a28ec1eb6aab35e0253b58597016501656580f45ad82d9ca11657f303b00cc5963b00baf6c3c215c015be58c942ec831b8080085052c6501d89147619184320917a46bee06d04368a5dd00cf80cfb0344034dc1a7c06a006a3035380d9406d4036c01b20140c58d12c1588569015410010a604401672e018587418882f27bd0510af8b58c76c08c5e98bba162bdb022040045d7ad7dc8bf086d04368a19f019f606c006c7035d80d9005e0487a831fc0c548bfb421302069105c28a30c310baf464f360449c1235f722fc283340da086d14369236990cf80cfb067f033fc1a0c0696035901ae00d780d7e036001b501a1e0d1b06ad01ad01aec06c8068b8355c1ade068603588178118fe583c4328031ac080084916c3f02069105c0b3e545182ddc0c54d49f093304004212810986ee093b36a4f9441820022ebd193cd3b82c08917a46bee45f8506681b410da286d246d3219f019f60cfe067f81a201a6e0d3e0350035181a9c06b8035e035f80d800d8e036501b500db00d360352835d80d900d570358960a40ec2d83b02f0231fc158c05724555020691334583c4328031acb0840a0612d0b4f4ac1647bbd0a52050a510a22cdc11feb9020c304c22175e8c9e42ec815500ae48ac704db960ac1956863e12d0a297c0a0a25a14bb8029ac3b1432790ca15266080084916c09a155018dc440142b9227580c2c0ac709ef22069132e083705031119c2896849945a309e1814cc0a26b0210400640d0baf851d95f143b155fe2854c17610bd205ea075b03c1c1efe5806459757fbabfd22d6c16ce507747e326458380819c0196fa737539e0316a0b6141dea61e506f1daf05b0a11705b096dd501a69e022d9ce77c117a5b741de01d3e07d603bc83c7c0f880faf07b701d400f6c04c22beb21408afbc57df451d95f490f58d72c8785573caa31100e439c236ecafb0551845add035851d94ed43d643b2dafa08500105987a1851d95efc3d655f3916b742eaa0348b6a05b38891c201c4a922409a28eca73e57fa165c04c22be095cb1b8e52db916b74dca193ed7b245b7816e0af6e04c205d5b5e10727d4d351b760e4f0261016d85d555b30adde57192bd6a130abd641e72b8bc1001175ed6f42b8e95e71098804c5026303b680f320807040702edc1e3c8c160eaf3ce5abae81de01f5c0ecb47c395e3516b6578c1c72a25dca694419607d321e8514d75c86aeeaa32e430401b010cf806cc052b8266caf068dbba76b0c9f46fd037fc1c360738054b229ac14dc04ec03d0a198109e086610615d109aa9da1504a76a8dbb06ef037e81bfe0e1b0248a295c13360a964535814d809d807a14250a277d2232121a02510221c093288a708c50baf464f23058ae908bbe0317031781e0c05da05dd019440ca40ed65a4c0325d0da086d24e66219f019fc086ea133040045d7b5cc10a980a9a054d81538176c571a1ed8a15e8ae768b5b6fcf0c9e69dba357d0d608cfb067f035d80d900d9b062d24d5030c55c89a70c440603bd34ed51b760dde06f30386c14ae5724673f0a96852b93a01bfbd5c61559d11e90e5286e0070f1afe85d7a1778a1c23eae16ccf656a71c3a7e16b742a60f0c07d1075d03f781fb607d8426115bc4ade81db20c0a56fc052b8266cadea0a96429b013a942300def437c212851b6c06dc044b037dc1bfc04ec90b9070c470da36d81b7606da039501be6813c29ad076482cc8344df9d16b72dba2d7e25ac0f51067803c301f441d740fde07ed81e700fb0967a46d5a33f80cfc06c20b5c01308adb8076c65b722d6e81c4e5e5221a50972769a48d508a007de45ad826ec14d63deb04ffa295c188e0a965c25a11ea9a6a36ec1bbc10b0ad6f0c9f452b8266c152cd5364535814d809d804a142782277d129e56b646678287d9b5eae8e0e0d05b6a4670c9f44cd8277d09e0894f06678287d0e0c8e0e46db01b700db406f8450b099b044f09df82ad0befab3987dc82cb502c83700395e6d7d5a797aec8dbb06ef5149a05a812417aec8dbb06ef15a2d1b6c0def071395a451cae86e006dfb28682ec336bc15dc85764274a156a6d841ca8ab9b573282548f6a20952128009840f86433c1585d0c0a40b502482247d0bb0d0ea2ae6215d91b6c085f06f7813a509d48604994505d8464fa3ffc184c0c27030a01978197c05e102f2032bc0cb407e9426114224ac5a563546eb2375d0dd88db6036e036ec1bb60e070384038d81c740e3f0735038380e300e6702cc818f0ac745640041534d310ad00a8f02a482c7d0b22b9dd05cd8216c191e4084051b8141028742ad8161c841e041f14d310a92287e701c082a455b02c3911375882123e84904477020a9701c8482071ba1b7204241b691b6e8dba46db01b701b760dd60717838dc1bbc091f4248302040942896a04b38592836d2b924123ed06b092105d442a50ba7ab09214800ee8078c03da3e0382ec3582d153c0a9f077783dac0984fccaabd08a3f051d95815104e093ba6c505d86afc2263c09920f1a03c5213087d04b0e706dd81c289d0443af0943536243d5302d40984412142482121011dc082a436d236fd1b6c06e007138395c9b5ef8daabc88784079b01f02091c327dab948526077503c680cb004c2205a81241aba055cc46db01c181ccc55d442acd081aae921569f31c2bb99ff4c5b21c4e8db60395136be87541b680e54f6e6ab6a8500028115701104e0ebe43b8226180898502a950705d86adb8f6fc7d048dbb037c81c501cac16ad7b73098603b041c1aad9a3b7a1735048d08d207812acea26187e868dbb038a039589b5e05d84577215d90ab40bd64302013a50df28dbb06e7845690b0811a2aafe3afaa43405d8438a0395841b6cdaf04cf050e02bb415240cf4100e4737236d81bde06fe072f0e7c027941761ab088a9e054f81308a5fc2baa862c377a0984388867a5219e40cf4f822104e0414046d0236c1274093b03a101db80f0a081e049b1554116b605b20261012391bac8dd74376237691b6c06dc06dd836f81bee072a0737037281bfc0e5f072781be81c54100e26d7955650b2c20bb1ded05d86aaa03bd97ebe52850ee1057a044f943e009d9484a8bd2553c0261552f87ff82a5c0e9c0eeb077701e381ed407c803e521f301f3c04c22a9f03e1d0b61546eaa768b5b71110977a7970488aa5f0c9e43282146a6d794d2d06dc327d60db4d360e70873946dd836f81cad4f2aaa4e898703a203b780f1c540f280d216d878fd54810e840e9b283b22cb81d3e85b671115518454b83bb8aa3685b6a6a938366e0f05b605b38fa7aa83a236811b6076e2a0781de50b6c048e46eb21bb11b6c0dbb07370393c201c20bb27138ef6820022ebd193cd3fd280d338248bd253f42a0781f1016d40b6707d3ad7dc419a45f84a6281b410da286d246d3219f019f60cfe067f834180d10068e034b034dc1a7c06a006a3035381ab606b2035c01af01afc06c006c701b280da806d803410343c1a360d2b069b01a940d520d5a035a035d80d7c06c50364036bc1a2e0d5706b781a180d3c06b104eb14faca918081a6a58952f10ca0063e29f88178118dd50fa09228c9e4655b52d00932852a05bb81111efdc124509245497a9610b2a4ac70baf464f352640bc08c7f2a4f818a90cc80545452f814c40f588a5729daa36ec1c36073826850baf430e02fd80bf422011108d3cc85d7a1764b9b42ebd14cc08a702a2a4f1d3104852902ec8281809b88641a7ad04004248a3279108e04012a2b032ad18d6546b42490114408fc1f6942cb02ca8a88084260427151e114cc4106175ed474463f85cd82f042ebd193c8b4e5108a14a41994066410d93438831541245175e8499429502ddca0800ccb430b017810ab00c7f056501671a8b61101271cc04a820022ca8189e144142150bfb864f219b00ca0063e2a25951300f42d4494228811fa7434114915b54fb011fee0360f588a6b052b94ed5a7900dbb0415284e135e061f6092284922df504004248a3ffc1034d4070557826dc0f42d40e03d6229aca83a85962a16a20bc106e44589e030bdf4627950a09e028534a73d04004248a20b8167ca16f4f4fa9685092404a206dd83779c5ac1001175e8c9e4316231699c72436c50918337817b60acb0417015154bfe2d3a165d3a4e0a64202a428a25dc90a8a8a0e0283260385d7a4281187e22b64315222f8114e08bf05ed82f6a9f9c1001175e84c40262813181e360807040702edd05d416da80d44f5908e420ee175e85d909842981d0b2c18620c714cea08008baf4ba60bdd1a0624dcc0b7d8272d9c584dee29eca10048dd4842829a9a31b817bc274408c10400440d25be2780c12450a8a8a264295171d8200223fc9b708a26442b829d99834880c5a7449867ffc836d9b5edcfe193e86da46dd236d81b76070c039c04038fb6536a0765541d98f688b2e259c0740859592a4c3e2d36a03af428fa3eac100146ac2ebe0bb08dba037601be40e140e560a6fb4e9da04e848404df82ff824509399123505d846dd01be41cac14df6813a2f59137e41522a743b2e171e19c698308dbb06e79663a71ab40701b7606ec06f701be41cac4c182090a124109d2d027a1c75076460b0eba8477023ac9a34484c68b4361d0d023840893305b00ef10441022103a5c0eb0075043a4a1d05165c1756284b83a3d0ea4cb554380a1c091b6c06dc0393039bdfa0d4d90a1768440022081d410e92846565b6a373d16be0dbb0753a1bb0090d04860ef285b096db04c229ada11000884099b052b9102106dd4d5111b4046e02482375d0db80e0e602d38906fcf0400440d2223c08501182130d36a6186c16161b75409a1bbd4d229f921762a688232ea68d0e4f217210b49ca104986729c1b010d848d87433e033f80d020d16034a01a0024c2f57209228c9e432090f0019568532199a214a0093288fe274322e3c68a004516887394229945021a810af8380d988d9a4367219f019f60cff069f01a800d6406d4035a01ab013ad499662d887065ef08e0e86eb237691b6c0dbe036d01be81c5404e96838b9fea85c8faf82ec22a78153e07c907cdcf3082ec215e8a51ed2f9454f02a7c1d3c07c907cd81f4015d68e27438a236d81b760e6ea50d52ec422001108127e075903ae03a3d6c148dbb06ff81cc00e70100ea42543d1297401e981e9f48cea53a05d8431288d751b760dde06ff838181c9e0730039c14aa8a55e52bb42a4819e8201c85e207efa30dc465c86c1467d81a240b1252c3425601285a58204f26951a253c0954049042ea23769163cd0960922d0e409333d6544ed8253c09d4d03f09210b5ea33305d8464fa18949c6a85d642f1032b817360c370250a296c4850f5960d288cfe036108cb81fbf48ce0bb08c9f46130309c0c280c2a294ba2a3c0a9209fe427921140110e118a1a2c867c036008cb81fbe07eea46732da121804a1836d236fd1b6c06e006f78395e87c41e850fac07d403e201d401f5e4c1846dd81ce0201d38d66932df7a0fa548cea474a32e5f050fb7d0d8086c143612361d0cf80cfb067f01a041aac0d67036601a240d420d3f06b3036ac0d0009d62929149947ea407d603ea01f100ea00fafa4b30491464f348c8a41e857805330299c09328cab4223030bc0b782bfe2984d01c1f41236ec0dd806f9124841218200212450b6c07d603e201d401f5e1e9f452b8266c1b760dfa06ff813b013be84f04443830ac08c48c5742120229c11543dad09333dcb03ec21fb81fbe0ebb03e903f3c712138da080088aa031001189118c844602228f7e9084c084e290da19f01aac06cc062ba2bdc185e2f075ebe235b914ec0681035137b8a90b849186dd837fc0e61484a1a4c0d3e03500126513ad39ca7ac8915a429733878200212450a8ad2034453822a808a4049942bc02069094c04185deb0400423124105088b3b5a1ffe518003d2330611b760dcb06ef037fc1c36073828a483f5d1ffe0c161197218201f5486c04360a1b0916d605b4033e033ec19fc0fbf4687034580d500d5606c781b300da00dae034481aa80db2069406d59474c09d284ea5a4c8137a651437bd0df086fa46db01b701b7c06da0703838381cce0dda0248a3279193e899b052b9468514be0a76054b346b1092404a228d8032ad0cd80cdf03302315d199c0666030c2279d143e857a48a30c9e4328031ac6e8c29aa08008491464f242dd6fec04b00655a1189118cd040020b088f8248a1515a31484ac02490128511d6519712350c9e431c50f982ec2141413363016452b2287d0a088661031e22f9c090809e7444d082a8248a3279216e852a0252032ad6ff6863e061f01718338c10011ffe04f4285203ea90b680fd75ee923efd0c0c3e0a1f0701b010d8286c25f6fa19f019f60cfe06ab01b401b5c069c0350834fc1b5609d60b17237bd0df08db6036e037dc1c0e0dfe0707013b0a2a451124213013710a2006410282032690c68c5b2193c8a7605330299c216e8cab45bb831ac7960332e12f4097e09430fff07eba19e0182c232e47d521b010d8286c246c3a19f019f60cfe0340834581aac06a1034a034fc1b5606800a62944200f48bedf44eb1443c123e8490688f9444914cc0530085ba3d79094409060250abe64688c377a080084d40213013a510348def4415810581b6c046268272229c094442de20829d62045390b786eb237691b6c0dbe039501bea561c4f2c62bd440409208dd646ed236d81b7c06da9c7108eb04cd813a91bde86fa46db036f81bb4cb36467ef72aa1d817620bb08fff281ead164a1da0faa66d7941311b6c0defa1d905b09d273499115804ea8715af9890dc0042006fb04ea885ba1119bfdc423e43b41764310c3f6d69280678060b3431a853d0db86ddce35864fb425ca1848b6f02dc016e40fb485d44393239391c9e8db6036e036ec0db40e36038c01bb0123e84906862020a9083c908e10b4085f0b2150bb4302830580fbcd01c1fa1a36ee60bd4069a06adf9e193e8fff062d832e80fd80fd647efa19e0182c507902d809fad1856284e676a910d860b07d1860b016c280d41f981fbcb498a1310fff03f401fa80efc16bf0f4906c04361219f019fc0d16034a10e0867bd037860b501aa81e25ae10d8086c246c3a19f019fc0681068b01a500d00110d9c514b6e0ed54b6e1d8f05d8464fa30980c280cbe1184a38bd7ac01c66816a41214248223bc7cc40aee572eaf8be6d7d3c68221b3c6696dc3b5e1d5c075a721d05b09b512eff213d05b29c430aee421104eaa82bb41800920d063436d236e91b6c0dbb037303778119ecff908d11efb4373236da1b7437590dd88db606dd8373c119e8468654e0259cac44247d1bac86ec46db036ec0db52d5e15dc8576441fc158836d0376dbbdc1b681bb6072a26d792e090df48dbe06ed0247d0920af39a07b063e701f0c2fa03b06fa46df0dda82cd43aba7752e508886d40e0a0641f620b62df9e0d2814c59cdb38236b592e3f6b5948330fbd2e4c30fd0b2a276613c682e984eac9e2d39420ba64eea880725a41b0553b7464f4e10427541be41cac20db66d7b8418ba64e28862d24280185c0c2f6aa70b7624570dba5e024eaba7a8219d80a92100e433c819e81cdc8e6f439c21ce91b6c06dc06dd81b801bac0def071381bd81c6e0dba072b01bc09ff0cffb4597137742d5cca1a0800c4a2040d3386a700d3eae7d1d3ec02ec4253d20fc2ebd193ccfd3431703178194e0654078303cd81f3e0bba032903f79192e86d04369236990cf80cfe067f833dc1a4c06ca068b8366c0d624fda076b336a09b523eba6de00fae66d781241970404e94847c8788200212459f8e846a046b011b0125e0edb03bb03bfe72ec1338133cdcf2175e8c9e67dca307c0c200f2f07cd03f6d0c528d9b467f01b4869f032a96de54faa4280014089f564fac27d7b35540ec03ce40ec305f10c7907a1478f88cac765c5ab9c4853e9c2ec417619f444fa3454f02a7c1d94cda89ba33e08650d045e27cf21e300f68ca1a9f044eea02ec33e5d153c0a9f02a84f31824405ab871104f6849118e1e87304ce5a2761853149d8aceae433e01ac14c4486c0036a033f81b360c5a676a4f60a7a993d749ed69261421c833dd19f4867e434029c39223a2785678d0f8200cf80cfb067f01a040da00d9606d58361c70e138969ece4f684b573888878fb286856d8488c221aa780678d13b547c1007a85292a12692a841761153c0a9f03e321f497c4407c44886a9e01568d3b5673783e0826eeb286a6ec812209cf64e9227a48df9d48f538d60bb08a9e054f815400eec07b407cd03b290a044f1d03e32f7d841863e82623d236ec0e4c8e4e438a036d80db80e6e038c13c949e5e3f320f894ed31c3d0e6099cb40450276181645298a061c13114eaea6eea44354f00a70e4615818700b0ab781163f39bc03e233898575539185d7d3bf49d984e43020022ebd9bc008c64453011507bb84f01433e01b300c58a4d0461d836a90dac85e0467d81a0472c2068906954eeb8200233dc0d100d269dd704004677815102cf4b42a26f001b511b5486d6433e033ec0d020d160344834a8118c88a6022a1388040d4e5089dc085440b3d21b510dac867c0340834581a54f572193cce534a62a34991a54b813033e01a040d9806d6486304267bf52b7757614ec7175f05440b3d21b511b56867c067f019fa762c34590d18867c03408367a71cca1304c5817821a2c0d5e9d5d040045d7a34991a4e86944695219f019f60cfe0340835780d9806ae036101b5815ccce5b0b6e818b10bf404290acd0ae767380ae69fb814c5836d2613927e08db604b534f485d7a3279183e0610077f81da518ac86cc46cda3679398a867c067f01a0410dc0d26035801a30551e2b9e0cf096527aa48dbb06dd01bb00df20714274383b280ec03888273fb71c85974e84829a02e3c4b3537742d5cdf9e120c05360a31089e9cfb43af650d08eb20b505c0052d8957879b03e7c1dacce7342cb02cb81f74be021f5d3d961fbd0620053304f982002231d9c5a231a0800868a068b81a500d920d9706cd8231921c03d5c030c031595e020621440d2d71671041019bf74da44200521785d7c33dd0d00867c0340835780d980d8766f30c9e5ca1139210cf80d1603660f57118b48d2a5c09830bc973c34980da9378e0d00a70e5cb0c8708a62a34990d288d2a433e033f80d0206cc036101b592ae4fdec31641ca80df52e0a7aee0e1b0727845690bac8c9f5eb0a468d19d4819e106ce6ca0b2c3a121ed805ad0298af5720b2d38867aa61c520fb0be8603ef2d7e5ca1419e268bc1245093284440855a11811654115a080086c043612361d8932867c067f01a041a2c0d1e034a01a00122c881a4248a23d89bd012661a3c869250ba819f00d020da70327285b50af42ebd9bf8869250ba81a0626841245175e8917448b211c011ec04994693219f00da0137f064da17810bf24a520800849142150206908343ce908c104004248a251c11be141a08c10c9e5eae2e1f0b5a42ca81154121a118d05d8454f02a7c15d41f1208bc4da826eaa91e8839c176196c08a9e054f8599c3e2441cd468c0dbb06dd4dcb9c0c0baf864faa3794e1e8b9b05cd019810b8204a146eda36d80dcc8ee215dc857666dda108817dcf6ca9b6c09cf4218082a8c8c21905ba3c17619b5e0aee42bb2273d1574060417ad32f70bb104f4045b08c8151bca348119f3d7720e70baf464f23ffc15b64d55462d818b818bc0c5f032a01d681d6e0f0603c203cd80f800f9f03f303f680fd4898626c5b363916ce0b6a1d450fde99480df9d147e3f7a70c20fde433c019390da086d146d3219f019f60cff067b835d80d624d6f45b381f899aee4d7825490fba8595b970820031cfc1f748b2b02a9016790ae2882e2d9f4d6d499437e7a6b5b7e78226485b971f913a03f1410010da0867c069b8353813360a5726ad0403841d88a6b03d8a5c85144c842a136f0e6e439c236d81b760def884f0c9e47ff934a9183c0caa075701d601dfe0781079781ef81f340fca03f601fa1130c4d424280082cc3d2d34fc0f4ab7e69a5b04f42696b34dc807429dc14760a3e04f7a514426e439b90e70873946db036ec1b7c0def037f039581bf6ee0a55668b2b25490fb787ff92db80fd20fd6075581d580efc0efe079583ddc0f780f9603f2130501ffe0fd7433c0130414af345a854d051a98d68a8f024403ffc09c84c9f667683ed988a286e646e72373d1b6c06dc06dd81b680dc40e07071b01c940e540e0e037c931640a0805d8464faec2495f2082a45eb2138408b0056c0274a10c50bfc0485024102c9919cc2e7e1ffe0b2b1c9d10a98828c8a3b07af331651b760dcf06fd037fc1c0c4cd92654a13b1137608b604cd92e91b5b417611bde86f8437d236d80db80dbe036d01b880e5406e1070703768998684d004cf8dd0c17ac882a42b60121008b010c60800ccae265ca211c090804581d06210c508300abf0ae304004415220ac11dc3a0c448d22138120c05714ac401544423426fc105488ee050d228ac48d46051137e04e02651013a944ecb5c809e105d842680267df1843ffc89a20fb66228a1b991b9c8dcf4374236d80db80dbb06df01b681bee07010703838d80e540dfe070701be41cfe4c740276131640a084af902ec22f590bb08c9f43128e7b80898236b4415213c90bfc0bff022c030d8164c8ce619ed05d8445b1305d98da0bd64623018004ffc17610be0f3521ffe4c3d07db22cac854c4146451d83d7998a28a6b029b131651b760dde06fd037fc094284ec2cd30dc7072b01761208094df42680121008b113d60bb08625054b21c311c36870e46db036ec1b7c06da038401ca80e5c10404a6fadcfd09a0374302420480c307526c488a286e646e721ba11b6c06dc06df01b681bb60df7071b01bc81bfc070e054b330a141a223d84250a225e613c13b261342e1d1fb41761193e844c11b5ae7b894b204f2513b220a9186c0bff022c0d0b4330436ec1b7406f9072b4b8286df073987ff81400981e1e9212fe097b094305d865faa2a380a90097f04bd812851bb686ee46ef236d80db80dbb06f781bf80e040dba072b0f351970485f0113b218000bfc1228427709fba5df2113097b68a8f02a492e000c4a08b6023221b991b9c8dcf51b5a36d80db80dbb038081ca81bfc06f903971296d79a8b5c80307213b891452f4497a808b6023221ba11b7c070e35fd0546029c110a65c7c327d0db48dba46db036ec0dcc06fe0386037780e700464422c8128514b60a96429c027dc0cc08c3609e508b602ec32e89151e054925be21b691b6e86de46dfa36d80db80dbe037001b981bde0706038101c141cae046465d2226ec137c0504257c8bd684fd2276c4e752e490db48db746dd236d80db80dbb037301c300e040dde02322225809428a6f25c2a138a5c6214e03d400dcf06ef01ce1c62c7a7d1b760dcf07030386c42708464454b2311c13bc27fa09d2ba5709d50dba4bd1a36ec09347e1e193ea0d44373237391b9e8db6036e036ec0e020dfe072f81be479a88cce73e10986259c12ce88f6844c303e303eec0ef4079103dc01f700fb40f6f03a94b549ae58979d2c7a90735b9da36ec09680dba1baa84a186e78377911f429acb3bc1f790cf04b4d1c3088d6044784b3e2c7b0a3b112384038968a45e925a31204dbf3c4a1a227414000f44cb41452bc42986e787e1d112c11a211dc08eb220301d4a3d941d0889863bda0bb0857a2548b2c69104e0414046d0236c08dc078203c283c3914760772448d237591bae8dda46db01b701b7c07080395038380df44b1d0c098bd682ec21340299e13aa193ecaf84250014900a4a052603a603c681ed60f7e03e083e19147607aa6584088f08bb69180209f05d8436d236dd1b7e8db6036e01b801bde070603848395c95f20bd642700e8b8274d25542ec41761193ecae745e7817a0184c0c27030a030a80cbc075902f0817900fdc8a3b256da2a3e46141761193ecad942f4817a81974075c032c83f7d147649b1256d088f2419c2a3e4d3d2b1d95a88e9e03e48ab783e952b40951084400220c4ab864fa2dbc0b700eaa03ca03f3d14763b6a1e0394cea56123aa80f2807c98bcb373f09d54aa444130110008820886020701044119c86e646e721ba11b6c06dc06df01c481c6c0e6e038801c600e5020bb464fa2d9c16d4479245bf817400cc0ca5f056d3a5882ec32a7914762add23cb888f1bbe43ce80fa52a4a10b4233e10f4074203a203a581d360754075783ad89510473f90674a87443d01d080e880e96074d81d501d5e0eb6945d48d3201d4a7f252ba236811b717ea116c4a75119d048e5fa206ec82090209808800441022102218127c093f03ac81d72537c1b990dd08db606df039b80e5082ee119c86e646e7236d80db80e360395039b81bfc071802ec2327d94ba0660652c82f59173406220b250b7f061b0b0f82ec2edc10c34099e09e305d865012140094988a9e054f815401ed607c907cd81f422445291d1e34079403c4291e916541761193eca172516a3098184e06140615032f80bc207a648cb8e75d1b7607110234237390db80dfe038c013c5161e8b0e426702dec2af5214a514c327d8bc24a2621ea11168201c473f88f505d8464fa1894197605e205e503d3d455022ca46dd836e80e5c060e11ad0266c4e7c327d16de05b802dc83f2c1f9c0f47422601761116c08ce4373237391b6c06dc071b01ca80e3005924587a31191be4327d939c8b6f02dc016e4197e079407bb01f241f960fce22f2a19d8151e054907e7b17840ba88b6a05b383ef96bee45f84368219f03c0a86e646e72373d1b6c06dc06dd81b681bee0701071b037f80e200718037c92751116c0592430e018a91856f3521e8e84ec2292a2f5c92c8b9ee0abd49c3429001e300f680f7b07bf9214891a6100e105da12222804327d90ea86760547819e40cf4498764d5229381dce0f1a07b583df80f82049c07c3317a42ee925661cdc873a4a16a36d80dc006e603784470a469925ec919805d8464fa8aa088a286e646e7a36d81b7606da071b01cc40dd8072e2464017610c4a100e42f102f280c1c382b4275326380920c81c123f062502e90133810548458026f010c1f024327d92f88edb077381dd80f000f070330239b91b6c06e688a304e492c705d8464fa2a78153e055007b583e6c0fa006604737239bd0e748db6036e01b801c5e0e370378125910b8005d10250a11682c8411302c34327d91b08a4e078d03dac1efc07c1024e03e198bd24903079f3254d88b21b6a09a020dc09d505d862eda1b991b9ec93246db036ec16ce072a037c81ee98bf0b5f7036821b450cf80cfb0344034dc1a7c06a0036a01b608a4a86c805eb9100527c8055405eb21858245084ca27bd040046e7a36ec0dd806f9048fa124108f408de0477020a920f80847042f012140f54881a44e721ee90a6006410265064610da086d14369219f019f60cfe0344034dc1a7c06a006a3035380da806d82292a1b201b360a266200a4f9015560a0642948185998741761116c42ca4467a31180dcc8dce46e7a36d80db80dbb036d01ba40e020e3a071f81ca81cd406e1038c01bb00df209fa45eb2e95c09bc09bb1ae4013a91054864802f901128108c8b0e42c4223bc16360b1a05d301664123e85aa121f0c9f6466a3e6c0fa00660473721ce91b6c06e0037301bc09ced232d0f30f8220bb08c9f6458a3098184e06140615017840bc84451616501b991b9e8db606dd81b681bb60deb0389038d80dd8382b643c2174816ce4493898505d84312911b58bd22247080721788179422a82228a1b991b9c8dcf46db01b701b7606da06ed837ac1c6c0731038801c600dd8072e1c15a183809a804ea42650e7a046b2040043128189090f08ba602e902d9c1f8cc5f8436821b451b4c867c067d833fc0d800d8e036281ac48ea88abf056382c991034c44f8ea5091f5954821784e3d21b590dc4866478d03dae42541a0418765b8a09111b8a90a60f86243321f481fbe0f3a03f7473f82ec32181153e055007cd81f4242cd20cd0f31206e15ccb946721f0a5b13bf04684a194478a25190ebc7bec04a1422d02e6c2c8419e2426c1c990e508db606df01ba226b521191e340f6b8c0539da43862386d76ca1c3a0bb08c9f641ca2f3c0bd00c260613818500bc205e42419a2da816cf1af28f9e482d43e81128c240020c3205d28de6228a9c3d0b8006e645cd91a7a40d817610c4a107846dd836e80dd806f903970b8f50bc40bca03071048509d284ea424822179c2143cde2014178121ea0c7f056302fed0ae484da2713480e07b701f5816d40b67901346e223da11228891207dc8fad47d6074f81de01f5e0f1f03e201f611f4e8fa6433c0d7dc8bf086d04368a19f019f606c5115688aa0448e47ed45eb830b80aac13884265048a044ec13aa8fd288b6022d01160c1d4233d895806e646e7215e41b6c06dc06ed81c481c6c0e7723770164989b2861c040d818a98f648c2f462146e28fa745e923ca45f8a3da11f3d89a206780fbd479a23ce11ed089a207c607dd81de816d40b6703ef21f658bd245f8436831e500cf80688069b834f80d4006d4036c08ab44550224721f931702292ce43916561d46193e862511bda52300cac082a422c0233d0dcc8db603710376c0e2c0e360398812850af20b9b02410164924ce44da31c307442268879182ec215e88f26898f05e38179a344d1c1a37c413923c841761894a161a08008baf42ec218948e9285e9075b03c1c0bc40bca05b502d9c1fbe8fc655e9b1145455045e91d3aad7dc0dcc8dcf436821b451b4c8db606dd819f019f60cff036d01cb870568688069b834f80d4006c006c701b500db006c5036401ac40c1c04d40275213288ea88ac602b702b1c0bc0881a49c4220ac0c2c082a6200813787a7c15c90aa9194e175e882b0555015780ae485884563030ac271017820bb0c73f454f02a7c0aa04616422d0469408d0c4d22cd905d8464fb1145455a22470373237390dd08db6036e036f80db406e206ed838581c6c072a039e01b840de40718073b81c3889e4471605d5b17c817340b9b05eb2198109428a5e044b91c21091808ea114002a5910549f940a7505d8464fa174016fe05c00330212850a72134049378638509180bd6422514fc82e0112bc4abc10010aa80c6e032721b411b4c867c067f81b000d3c06b12249027292df815ca080086d046d331ba80cf80cff040d21b000d3c06b189250c9f45cd02e6c89501982175e86d046d3219f019fe06c0034f112b42f0410010922c6d3424c01008080a0b67075d23a990cf045f846d3233fc0d0c04e410ed45002367219e01e1c0f8674b905d8464fb1aac8d268bcf02f403098184e0614032f032f80f0405e102f202da816ce440603ee311450dcc8dce46e7a36d80db80dbb036d01c481c6c07101c15b13091036045802180157a30b4100109228baf42350235808d8092a03c322d9c1deec40a22fc21b410da2867c067d81af01afc06c006bb0ddc06eea85e0456f144b82ec31a21131e0ede078d01e50178e05e6220301e45273ce0ae0bb08c9f4312919350bd20cba065d81e140bc40bca07efa2d9c8bd20fc64bba0d7dc8bf086d04368b10180cf80cfb169da8aa01f768688069b834f80d4006c006c701b500db006c5036402b7c0ae0445143732373d1b6c0dbb036d01cb87056860e026a013a90994465349c4218588803193a175e85e0463f82fed21ea23591e9f0baf42ec31819153c0a9f02a803bbc1ed607c905e302f2c0fa48b6722f483e3d2ee8440a1afb917e10da086d14369310180cf80cfb067f0b4ed0f8c8688069b834f80d4006bc06bf01b001b1c06d4036c034d80d8a06c806ab82b7c0ae04616445b01e818c2e05e0487a831fc17f684d90b2f0f57a308c4018467ae961897c86e645cda6b08200232790ca0061609c4220bc5762881a496601904084acc1a8bfe8eea220301ee173b4870c62ef870ea2f9a236811b64406077b2246961fa1bb2193c864e464dadd2d18d6dac28bd4e96a193e8bab45cd02e6c0cc084a1444b912be25ad179a2f4516822ecd130c0fb5175a8bac8c9f45b7816e0175687264394236d81b7c06da03740233d41aa11a2175e8680499816e382c488ab44550224705b5115e917ae45a00bba116ac18dc064e4368219f00d100d37069f01a800da806d822e01130e1f9413d00aa80c6e032721b450da49921467d833f8165606c806cd910050cc2061611bda4f79112c04ca02342296c9694176188a286e646e7236d80db80ddb039501bc81cee459417ad0baf467ba1a010cf80681036601b401b0e0c9b4327285480bd84bca0aa80c6e032721b410da2867c067d81b500d8a1228464f2327d099413884615818581956866c033022dfc17568b9b0250a225c45c8850c2a010b6a05b3915a88a1086d062b8219f032428b2b229287d98368219f019ee177421f922caddf6511450dcc8dce46db01b700db40ddb06f381c481c6c073c037901c6089e4452a22ac219f00da1142208008baf464f233dc1a6e06bc06bf01b001b1c06d40bba017818a8432f45163832ad8a5e8adf063d814c817f68426136d0c9e464fa3ffc0ca00661033022e68175685c0227a012851e8c84ac029c825bd18fe0ac602e5011e85a743279193ea2c70655b149d9b5c5ddc8a1093708a4905c50336239c91520baf85d7b14210da086d24c90a19f019fc0d37069f01a800d8006d4036c0355c1b3605e0487a818a98a2085302c01049149bea4f1d13de945104ad81364899e1516175e8c9e464da193918d6162d4320031f8e41cefc10f848b67033e019e00f7286c01144b74b85d7a17642770494a2a4a2f5a193e85d088c3045a022c1113c0942882a42e0112bc12ae8421095c8bab82003115c89be081a447d82b1c0b4c86bc62598d7a823882aa80b3cb83949de86ba8537862482ec2e179884c1642119e846842250225d1b6c5d20373415ea244c369c924c1245175e8c9e46278199013ac04f94655a7abd0962067142fe04dc8595bcab841522b6831f685d0163f08ce4373237391b6c06dc071b01c600b2085d00b0d1263030c8588833e033ec1a3c0d2786db05c00254150084d789ca89b4871688072e79c46742c9dc2741984094284a245e7055e42fa0b0f844b917e823884f0c89320baf4327231b818d605e0516393bb836021b090cf80cfe068f01a509dcc11602c941001175e944a04e5a27290bc0883a05fd057283dc22cadea8c1e81116c11a5046721b991b9c8db6036e0376c1c6c0e6e038c016416f02161a175ca0c37bef0bae49d6a1c990e508db606df0376c0dd008cf4234222b895b4327d0cf2067a079d03f7c448e198209228492045588ad916ee0639167d05c005bf812850cc08a6f0937848f49a0439b91b6c4ae209245b2619ee867e433e033f81a3c069486db04684467a116113151121165639dc5e55a1510150cdd4a1f6e079107dd910f8887e850003d121f796fcd10c6884a1f7a0800849142a2059e90da88dab436b219f019fc0681068f019f81a544b5a884a850003d12295c13362105444b0cc511b7606f9072b3ce483008ada8200212458828064e43682369d2786867c0340811c408e00cf7069301a4810348499494b969682002124518d60c6e116384b95266013bb494a04b5099041650880f051a73a6277e0b28958e0af40b2b1c873cab82df3d64a1e185d8864f232ad14ce0c3f031521245175e89d6030c28ad94232945102ec84b2509628abe0bb087a2445b08c81119e86610373237391b6c06dc036d0376c0e2c0e360395039dc45d4057905d5a2e6c094284a21179a297817ae235145eb229ac4836180e10550524029282939d0ac327d16de05b803ca03f2c1f9c0f4742ea245b1b05416d88242b5d45d85a1525798c263c8a442cb80b2c3e9a08008491464f219400a52105142988126511cc0b7704a72882d2832841a030b099a912388ab5fa0c1bc1418686e0039d100e9c8703ffc0fe4c34803f483f580eac077e077f03cac0f780f9603f203efd16bc3d9360a3305147b603a12036821b450da48da652b1864841f6c867c067d833f819fe07a4467b81a201ab40d76068b81ac41ffe437703b4253146d92404a47d5212b0816a360a46dd837780942897e3fbf08b602608233d459486e646dd836d81b7406ec06edb286894bb74c8248a3279828cc1451ed801b410da286d246d32958c324242a60a62819f019f60cfe067f833dc0d100d5a06bb01af81a2e0d5706cd81ac4118c88c7462d2db2480948492025805d1d0a8a86642d9d4337218aa236811b6093b024f01e080f0a077c45af0f64d74240ef642610fd0d1b7606ec1237041204130110008820442049f024fc1d0c075903ae03a9d16bc35f71ec9b05190c588c2b1d09064840c3807524747b0c680e8289860467b0b291b9c854631e919c703a8213087e868dbb6c1543054c90905196b588b5e079303e3c0fc20fbe07e301ee80984e222201c963d448fa8eb87374176185d68a9e054f815400eec0f6b03e483e6c0fa007a047c7a2d787b268c2b1d0901f1985da0eca44c301130116c135d45cdba588ce38f88c3e250b951e4c8b5e1ec9ae8480985037609850b7a193e8dde0727842c116de05b8174f0c9f6164a1494149c0ee703dd23cf916bc35f71ec9af6c00c58ba12030e10b281d8e99c70a6283db909c90366116c63fa0bb08c9f615a218c418ce0cba078383d3d1f8c8b5e1ec9af6c074240fbb615cafae916543b5d338e14c507d7a13920905093085528efa0767a3ef916bc3d934ce38e8480fa8c1e60fb5425521488e22214e42ebd193c86d04369219f019fc06c0036a0366c726018b26b5841464369233f81b360c5a5d0901d990ef407d94cb00fa68200212450af43e825edf901041b7606ec1f430d6b0828c86d04369236990cf80cfe067f833dc0d800d9b0358818b118b4861c212cb09cd08d408d6023601019bee509c01f4eb36c1d9d42631ecb22a3c0a92067a033c840391cde873a436e01b800e0406f084c141380765a4a18b5ec1241123eb2a90f9d0bd411054882b330707a1476f81d85338e3d1a0f00076a43f0a2d787b2699c703eb2e84883cc1f720bb08c9f611a108a9184c0c27030a030a80f4cb9d746dd836e8116c20d44373236d80e020e3612ada27f90b2285460218063dc4154327d16de05b807a3a17510e4c872846db036f80db4852220e68dbb06dd01c50841835ac20a321b410da48da6433e033f819fe0cf703600366c0d620c5a5123840385c7a3a1207d321de80f4487d94b5ea8cac250c100e71cb0c9f456d907e083f8100e20f681e89461e0bae42eb283510dcc8db605cd82e681bb65de21cdca32b06db04ae03d14e18483e20c5a4617030bc65e885b27b2d0d9b467f01b4882aef65a0af441e6464fa14900a4a118f711516631d8f41c102ec2327d82548c270615019781d5e0780079703dec0f980fda20d4213080fdc8a3f051d81ec1209e8dbb06e7837781c0c41c903b52fd7c0f4c8a6b40ab04684467a225c089404a14483022b820b2247e0bb08c9f428001408825487a643b523098184e0c2a032f01130130c04684373237391b6c06dc0380837f809e4854902a30296c232c27fa0bb08c9f609523078184c0c27030a030a80cbc0eaf03c003cb80f9805e102f2032bc0cb404c28327111d090d044660acd06450cf01fba82ce07ee60b601da982e407a64c90906010db48dba46db036ec0dcc0dd606ef011a1755e898a82f83ff103f0a2d7a0a3437590dd88db606dd8376c1b9e04684467a225c0894407a09e822ca46dd836e80dd83fec7fcf3f5f202081e99298a4100823b07ee60ada36e91b7605b220abaf6c03242129703d33052045941daa82ac992182af12617dbf042e105505b2828d404103d324a5c8290076a508528c3c0dcc8dce46db01b701bb60701038c3fdb82d91050c0c9c8c6b063732f4836821b49825c867c067f011c408e00cf7068b85d1c24c2231a5d700c9b43682369d825c867c0340833dc0d2439d26e8b06d049e1a19f019ee4986193ec12345b7816e07d24854a1f488ba79f432f86c8584130848fd042c821e40e942ec2327d7ef28c260613818501854065e02f081790195e065a048fa416200341761193e86310633c0a282ec2327d8202863103190319818ce0cba07a7b01da050d03a50bb08c9f5fbca309c1854065e02f20196881d086da46dba36e91b6c06dc06dd837580e4c07020735837780920c0434547c00f83d33f7982ec2327d7ef28c26061381850185405e102f2032bc0cb5001a1e34079403cc03cddf4741761193ec0ae429201494149c0f7e03e081ee11e7cbd7646dd837fc1c0c40b5048fa1241817a86da46dfa36d80dc00def07138395c69320bd6460db7dda05b81ee96bee062c430e07cea05b41214304220aa1bac8dda46db036f80db4072a07153db9a05623f3a01741761193ec02e4318818c818cc0c6707a7b01d88142409d123f047a203f83f198138b16e1baf04905afb82d780c58aeb8064da1b410cf80d3706a707544209607b26046afa646edc1245175e84a157a821288108e049942988658428a41bb80e3004a142e00253c587d01ed1bac8db6071fbf9682482bce50ddc86dc03903f96836d236dd1b6c06dc06eb01c980dd40702038481c80123ec0434547884680f64bf96064f23f196bee0b5e0320864610c588c5a436821b450da4a563030e019f019f60cfe0f9d01a201a9c06d406ad035d81a2e090f4cb2a12b019be12880248a2ebd0932b7fb422209d1117b415620bac896a309d0baf464f234991a4e86944695219f019f60cfe03408363c0d9806d006cb01b080dac062c462d29341fbac1761193e94c51fbea3098184e06140615019780bc205e40657819680fb887a6600321b691b6e8dba46db01b701b760dd60381039ac1bbc091f42483003d151e0a6f309d09fe44fda7ce812ce09bb17a821920159c0b9668cd3fe746cf21a040d183fef45478ffb11bac8dd746db01b700e02071804ff227ed08a0085b0231220a9110e0ab6161d091f5fce04909ff4a36ec0dd8091f42482fe71ff44f71c6bee1f8618b4bfcd46eb2375d0dd88db6036e036ec1bb60701038c0393c7fa80bae42eb217000942896e025b09fe8547827f913f6885b041522ad8089c2c3a175e8c9e448fa12417f1a8a8f1fcaa36ec0e280734039b0b9740c783f9c03f0a323c16bc0fe6575c0326d0fe886d04368a3ff80cf80cfb069f01ac80d9009d7057781fc10fe28fea47f5a1fd91fdc8fef43fc21fe50ff48ff647fba1ff11ff48ffb43ff03f9d0bd84d06090a2f3944152376d156c041e70b30b966aad0dde07030bce413fc9f3a04fda259c1376bd427f0c8dbb06ef0393c175c85d642e0376d83820383c0e2807341bbc018f065b4186042423efb9fbc81f69c4441b000da89342193ebe0245b7816e1f494e1a40c3085e04331017e4326434990d288d2a433e033f80d020d3a0366019f80d8406d60b3d018b118b48baf4b9f25d09787413d07ea88c1e03ac01e041e5e07be07cd03f280fd83e861f6f3f5203e93e199f050f838298a3edf5f088fcfd08240826049f024fc0ea4875903ae0fd011b760e4f039c0403905dc266d06dc1761193ebee11f9ca17a40cb8fb5e0bb0bf31454f02a7c1ed607c907cd8f8883e3412450bb08c9f5f6ba17a0184c0c27030a030a80cbc0cbe02f0832bc0fb8befa43028fc4d1b760dde06ff81c707dde840044438105809e4bdfa42a48211c65b461c208008dba037601c101c1e0714039a0247d0920ae5d031e0fbfc08c48887020b0f7e9108e082a455b01081ef7c11487bf4882b083e014118b64fbd11b760dba037601be4491e247e09228dde06ff81c707dd2046242280229c0b24849945cd973482002221c082c04f142792f7e9099c05497bc9041403c13ed78248a2319215a0452024caf7702156232e27e53ec644138236811b6093b03c28246d1bac8dd746ed236d80db80dbe06fb81ca81bfc06fa770505d8464fafa5d0bd406310633832e819760bca032c83eed7d708dbb0707b16c8312837781bf40dff070d81c701c9e07320276018907d500bae42eb217000942896e35fd0a8f02a48f8b909228450045381265094404a14a91a25a80ba88592458301608279436d80e0cc5b2193ebe9045b7816e00f2805d45ebb8e4f9f4623c680f22a47a7d053e8903dc0e241ebc4f94c21ae3e811edf8fa091b7607147be107387c390c9f429201498149c06581ebb236ec1bfe3e2e42002176108a4081a44158f9887c6c8c1a060d82f590e548e5746db01b801bac07060733036fc123e8490572e818f18b6417611c4e8e2a4715a36d81b7c06e0036d01ca81bb40df604152247d10bc32f709d30400464fa1814465c8d87434081a007c58852405270f5d91b760dff1f17211481034882b1f1b2389d1c548e2b46db036f80dc006da06ed037d81054b7b9123f05d842bb22bb90ad00acf02ad0e088415457fc6dfc1189110e59a27b88bdbf0807239b90e708db606dd8389c1cacf6de09840aea4713a1c511b6c0dbb073704039ed4c376d711a377a1f9e0ebb078703ce80fdc0f8607ef8f80c3ef45d310d009749223b0d16490d219f00d808cba0d28bdfc22330c9f478d01e501e6ec3ae0c482c9a09843dbf1c480f6a56ec40dbb038a3db98938232e8239094e8200220692e4621de2164175a1c6c8e3746db01b700e4c0e6f41770e567b7304f1458721c010dc01c6a0e02870246db01b700e4c06ee0737b8608423820a965b4613a1b6c06dc036d0376c1baeca1a0800849143612361d19fc0681034a01a00093290ab10350fff1ee7af7243e543ffc465c16b807eba16d83ec482f464d41f45182cf5a61bbc0e4f1bb60bae9bb10f6a57b7e0dbb038a3db786dd24fc11b760dde039c0de048ad4176165ee05d84577215d90ab40ab61bbc8bd69ed287c58693284c10cf8849e08ac89ea027b027aceb1437781c9e07381c2f915a9ec901d917b2e8b5b02db02d9c16d40f8743e8a19e0182c3a8a6e0f07d1460b3d969c1a36179c3138e5851f83059b83c738462d4f5e516b605b6064f23e1d16ce07d147c7219e0182c3d6f1b83a15c51abca622433e097390d7806d40325032ad19bc2d1e193c85454a0412129ebaaf58d1b76071471150f8743e8af5a11f0e8439060b389a85bb031ac7ad694e90b390c2f05bb0afb82db0f8783e8a30580b60f5461336279e2d14327e1c9e14231c1a91a386db036ec1bb606ec73d104004248a2319118e8445022317438248a42b42250231e1b760dde73bd040045d7a3ffc7a028a9702a602a681536054e03a703bac1ddc078e07b383da80f9007ca43e603e7808080ae746af2357d0d6086b1433e033ec19fc0cff069301af00da80d1b035a035d81a2e0d9b06d3059e87a488500028103cfd0ec8898641670c9e4a1ba9889185e061c0655a428019bc0cda05a383e39172c3d0c03b225314118e8afa02230f4350fa2a260051f811d059d4dc1c3e8c261829d4385e46db01b980e4c08ce4443815f90b740b670ba9040045d7a3ffc79a08987026201314098c0745076d01db81e2c0f17078d83c9c1e548f2e03cd0201c101c0bb71e6e03afd0a04f3a212bc115a0f38867802610c761e6bc17611336122802752273917ac89bb02f8b81c84c30ef600f38bcd31c30882e9147e33fe414b3cd20bb1054041753b0b1dae882a87ff8f2ac0efc0f771e6222a9815ce8d5e433e01b502cf43a8c1faf0fff1e5fa2a1c0a8039901faf3bd6036a059e872740ae7457322a9de57c1b691b748db606dd81c981bbce14a119e845a2f470c2b4149040045d7a33dc0d80e6fe09228c9e42720efb10a400521029102918148e0e97077301dd00f1807b407bb03dec1efe049606530f0f10a040baf5e3e21764185c0aa61e46a4435789c14e719ef04005e0f22b9d0a880d5e4358219f019fc0cf703650345c1b3608c7446323159088a2f0110353c5f421c825dc78ee854278d104005cb8235790d6086b1433e033f819fe0cf7068b81a44241888c7448b21114a0d4f199147e1f0a0a8a8d5646aba19f019fc0cf70358391c85d7a130878a0910d467ba1a010cf8068106af01b301b0e05e05e27018b10bf4b8fa78983c4d433c07c29e1587c282a10c7600f848a3b03d4a295c71ca9e9f45b3836ec0f728e1b0ce002a5970ae0a6b0f3d0ec644c30efb8783a07c2433c0f0787858224708070e39516d40b670b642f0a914765802147e397045d7a35790d6086b1433e033f819fe06c006cd836980bc093090c590aa627a907c245d7a19e078189286451f833dd0d00867c034081b300da00d87062d218b119368c2e39ab3c03451d81ea5780c8b6a05b3962d9c72a413d2d20403a175ebbf0433e035380d8036f4467f81b3818b4862c46170187026fa05e043cf217e417ec220c028907a986978355910dc140041661e7a080084915dd9a11a408d408d6023603a181db60ee703bb03be80f000f07040301018091004c21de2a1409dea459e90da8867c06af397085d7adfb916ce0786477ba15480cf03a8c02b8a2b18778e05e056e8af3a86170d11ca25c2ebd6fdc878645b3819e075180ef742a902b9d0ae2887645630341d0d08867c067d81b001aecea5e737839ec5d2b0ee6c1d7c076a076b83b3c0e820eca03b001db10cf03a8c1daf01308774231d857a70500029e029f80a80122558ec399f84c30ee05104e0414046d0236c1274078203c2824691bac8dd74376237691b6c06dc06dd836f81bee072a06ff0373c0df408cf445b013b1d874ede10cec067805438ede91d3c07c948450ebb07e7aab382cd3b5883732373d1b6c0dbb06ed81bb1c31cedb017ac89be027f217f8274c26786b9013c616d405d443932393d0e508db606dd836f80db406ec037409080248428fdcfec1378115e38204274a17f84ffc176109103b21454f02a7c1d3c07c907cd81f40178c0bcb02a90907908008baf5d46015c5109c3a0c44178eca10a803a591d9c83e3d158c05e04360259780cf81fbd1eaf0b671d990189420f08dbb037c81cb8b17c40391cdc873a46db01b800dcc0dd603780247d120e5e7656bc8c2e06178cbd157748a3b0563146e9d2eaea30761a84120220011040884075903ae011910dcc8dce46e7a36d80db80dbb0395037f80df20a5742173a731d54bb088267011244f3c267c820410010bb08c9f4312815480ae28abf04270e83110563ae81d5e23098184e0c2a02f08179075dc2d3b42a48266c09e08dfe436e01be01cb64ad60a0007a65ceba36ec1b7439fe705705d8464fa18c40c640c660633832b875b28b6707e322b18759c27eb46170ea2975cceb25158c3ace13f5a30b85d728a3b03d92c5b12a7211030e0d050007a7a22d8119eb1b362d90fc6515682e580b5485d4471fa1c811b6c06dc0373039181b6e1d900b893a894807239b90e70873a46db036ec0dc006e606eb036e80de0082a42342233d115c085a0250a253c48d41001193e8b6f02dc016e40aa40571455f821387418882b04178ea5916ce3a58445b03d1d7514e852289617820ba887264727a36d81b7606da071b01bb0105491ea0b21393a42a0398f851d962d969dae3950a00054005b38e63c08008baf42a9015c5109c3a0c44178e96474e88ac602f021b010cf806d00c8c160090598f4682ec22638131e04c803ca01e601e6e0bc702f30e0ad1b760dde070301ce0201c2d3b42800e0cc0f1084a14537811644fd43aec1fbe07ee07e7a41e861713a189ec85909c1d85d8864fa12800a4805250293029380e980eea078d03dac1efc07c1032c03b1d130c05d847c3219e0743e8a3b03d52e8b516d404780248237591bae8dda46db01b701b7c07080395038381434850e42fb0dcfd09cc227645ff05199d100413d1b760dff0398017610c4a099b0278230dd73e08be718b706f885b3958482002e63c0aa4057144270100109103a0c44178e85074123cfa0a003a1146173659864f28d4d0ca032f4463722828200221d92e46206a116c08cf4373237391b6c06dc036d01c041bfc09fa5cf70137841544a1910de0cf7433f2e5b90cf80cfe05530e57c1a1c0d6706b3015e1cd2418946b9030de099c044913bf39ce4543815000984e79a16d4e18e28361b9a0aa40ae75cc783aec1f9e0f8603b623c392114393dc2942e585ab41548731c2b9e193e852402928a9686ff8e0a114b6089609e50dbb1bff04004248a23ec97ac4bcc40d41001175eb9421cdea59e90da88dab433e033f81abc06c20573a2b99154c0aa702f02159040d4e4e9cb8410010a04394208868e6c4727439824573a2b99154e0429103505440b3d21b510dac867c0340834581abc0d2a0463a2b99088c0445227d0491461704229226884a5111d04005c72a2d9c1d9c855202b8a2138158c391512d0a29ac0ec497724c8c285844dbce5c1725a2ebe0800849146af21ac50cf80cff067b834980d220916448ba5b7c9884e5bd298a8d26434a219f019fc0d5e036601b099bcc15102cf486d446d5a19f019fc0d16033f0443446341548573ce1e846342ebd19ee867e4340219f019fc0681036601b401b560d87064dae4842f04d0a90c2c9e16175e8c9e42ec8e53d0cf80d5e036601b400c9c8c6a02f6017b80c528ae7461f0857c943433dc250c3946435821ac519fc0cff06cd83699bf2c100115ce8ae64555967293c2a30bc193c867e5a2429c3919fc0c3a55a90baf464f235790d60a622433e033f80d8006d406cd83169185c0c2f4b470d5e435821ac50cf80cfe067f81b000da80d9b06d30326d72208baf464f217e418f62b0d0c530400494302b9d15cc8aa6055384e1c40d410016d6ab6af43682239c916cdf942f0415842f04100109228fff0204010240814087a043d810f80930074203a203a581d3607540755a3abc1d6c040202028249c125638bf4280014040a040a87029e015001d1c874044c303ae971d6b86171c90e9f5b05236ec1b9e1f8759bd04689ae5b708864f28d2c0b6008b611902233d0cc2052e037328d451b6c0a6b06ed81d2145d40bab42e282e581d4c9918432081b410cf80d37036a01b6019568671461d026dc0a0a5dc2193e8660509c214b814de383f094304e402610e2ed0cf03aea71688b5b1c5b816d874fc2b6c63b0b3a23aa8128671228adb1c4c8e2757134900e473721ce10e74b4f8075d236d81b7606e0075322d7c1bac06f0195481d2114761cf90e709cba83a02891c201c35cb6e35389403a02e1841d748b6659d1120c421c816c5c3d4e22074fc40391cdc873846db036ec1c4e20db5c3f85d882ec2e189201c8e6e439c236d81b760e27106dade8118360bee15dd0c2f1c048cab868b2345d0d1896b4433e033f80d0206c003580367941d42ebd193c8a3f1c34817810bf20c3a70b70baf464f217640bd80621466d064c9c0584909ae5b6059123900e85d72de042eb41c581c6c05790b250cab4331064c86db038bc58742ebd21ea05e0431622b188d7c175917340b9b1c1a84a1862d218b1185ecc1e193e870c470f236d80dc00e6e0394819810b822eba084020aa6e8613a60d004a1a112c331442322133906941378137cdd020b3c8917505e0d768b9f876490460c9f920c163d8280014080f1096ae43b02296c112c331b0df30625037c81cb8b36c37781c0c04a14537811644ff4d3e0807436fd2bfe2f5a0bb086f9072b08ac04e741c101c1e05041437082b103509ca5249210011394944a6ea70d265c02219f0185c8242187cd11610b49126140cdfbe303e1286487204760943068c4b94a1a0418740d9e0c590baf469321a510cf80cfe036601b0928ac30e80c84cb42080088c742312109022b4416854b4100109228a7a029a0126510f6043e08c50532144d37dc4280014081dbe875e42440df986b96dcde4656403a175e8c9e464da19390bd8215e466d062985eb2156857742ebd0bb0b7be433b040395ddc8786473721ce169f005d905eb836d81b760ef746eb037bc1b740e56175f8124117acaadc575c04ee0211e0c9b4274ab56018341de26f760786433c2eee85eb8de4dbdb42178274c1880115413ea6f5a8dbb1bd001de16f6086780f0d37ae16af8786975f878686ef0393c0e70115a42eb216e86f02077a461701558167486ba4b4a8d7682ec236e80df20714072b02f59310a8c1a02bb22b580c08082a421104e89bc001de10f0c86781bc5236ec0e282ebf1bb4376a86ef0393c0e70115a42eb2de040ef485960839875e9bac0c9f859582cb80ef4875e5ae5b6638250a120841542b5841541241123e84766bed0c9e47ff816990b488cdb0b950c7f056305a68254825a8250c17590b80509218dc37540c9d05d842a881558310a077a45eb2327d0e548e5646db036ec0e4c0dde039c045690bac85c005bf845a4250c8eb86edc4824a25c135840d4327919540eae077f8513d2d3a4a5e250e5ba2175e8c9b4327231fc952c481d725c190464d425dc24c2245a0bb084e004df8bf6c5eb41761133e04d01a1a8bd688d1a36ec1b7406ec6e4f36051b8d2468d1b760dba037601241123eb72742a3012d06e4884a145970165823843e9a660a0a964c65213182a3012d009428ddb48e1036d80dcc1efb0765a2cac3b34dc200f0c07c207ef01e700fa2370b4e99812851bb68dde46db036ec1bac0dba6c9d35ac18352140127a419e1b75c1001175e8c9e42a602a681ece0f9707c3a15c54c448d5e435821ac50cf80cfe067f81b501b360da640cd06990356221b87afa64603f04140821c01ccc43162bbd0310c1001175e8c9e5b180db1d177c0bbf03170317818be065403ad03eb969300c97436821b451b4c867c067d833fc19ee0d7603588db241dacb66307dd215480b3c85714573a2138105c206a0a0432db3999040045d7ad9046d7284c40262813181d0e0f1603cb0201c101c0bb70eaf20ba9b41214000a04da2a201a273a193c864e464da8ccd0c6c063e27910638032721b410da28da6433e033ec19fe0cf706a3035380d7006c00352835d80d0c06b1028521421140eb68f1b4b01f650b3005520b3d04004b5ea1904105e081a42128109828a41001080404050753221d8b5ec468d1b760dba037601241123eb2cd51d7286b820022ebd193cb65817260d6b06cd4854c054d03e5c1f0e8f8e42b8a73841abc86b1462d219f019fe06d406d30193919368662417b35b45b2fa830c234684a146dd84729971c468d4bce963d49002f61967403eac1f4c9ce1198d03169185ecbd20e940f6707bd01ed9692c364c48d1a85281b7606ec02482d8c448fcd6d1338e0ec648d1a979d2c7a8dbb06dd01bb03df69368659b0540051d8d8f06c76b6390f5320226ba3363847ab2ba48827cba481b7406ec02482247d65ecb5ac4242904a820021245102c081702350235808d8092e049783bfc1e0c08060203024981254077842d80d8690a800a3b17162b5c03b8cb57d0a0021051dbf10734b1ea979d1b760dba037607bed470a06e64c6511a7877bad68c5d70326e0bb086f9072b0836d69328ac223468dbb06dd01bb00e220714072b01cd80920891f5afb0d7b5aeac1f790b2c1db216bc738611de243904152128510be0ddb4575236d80b408c1e5c9820c30250acaa412d404b40241063290bac882a439323939083c04210901036d80db818990575219240e300b0e491102c690a6cbe440bb0882a442fb5a6874383c580f3886786b7f2f27193f1821113f049a1ae0219e1ae1c17610be00bea09d5110d2d550fff1faf0fff07ebacb9597d4296dad7c1e7108008baf426201314098c0eda03cb0201c101c0bb73e23079207d3a1ee40fc40ef75ec534235acf0cbe9ad0cd6a41f8e85b01f4f35a702d707d885af987e82bb22ba90be42afa0f0c8b5e1def0fff07eba2d787dfc3ffc68b234f81a9fa1214090c3573054b27f601faeb5921aaab471864fa23a809208dd646eba37691b6c06dc06df038581c740e3f0379038f81cee06fa07150d5e80a748ce706750d5410b3405996aad0c9f47ff814e00cc0b4715ab72d3f9a8e4386d69208dbb047501bb024843ffc6aaa88ea0248237591bae8db6036e0381c1c2c0e3a071f81bc81c1c05991aad81e911134338d12af0c9f427a014e919ce0cea056705aa9a490d3cda66c3279195693cb420f354a5a49223a80920b2f307ffb540864fa3ffc0cc0b4cd4475012410dd88dbb07278d11068e23f5e193e891f46eb2375d0dd88dda46db01b701b760dbe071d038fc1cd406e1070d8393c0df40e2a054b2d47d6a463521464fa195819d42f5f45aba2df82ccc327d19ce34440cc1330a193d0fff07ebad451a38c1761193e86605a66a2e1812aeb4bb041f14429a8802b380b58859a0b330c9f46738d3cd11d435020567017616a0c0bd645ff057682ec22ae8108c8be615d7083e091402739145c19220bb08b861a5d8157017ac8569699d0e6e578e236d8090a0dd6123f34da048fa37591bb48db606df01b680dc40e160735038a81054856a02ec2d37c0a748c8e05eb22ba90be415da0bb08a6b045d01921180e10c6090a0486041521b691b6e8db6036e037bc1c2e0e6b029d2d26432442ff8575c327d696e091f46eb21bb11b6c0dbb036d039b81c9e082a43302d1101ffe0fd747ff8d2e46888d1c624c6063a0b43056a02cd345f82ec2327d1ffe04850243020a95e3806da46dba19811b6c06dc06eb037bc0e4c0e76070b812410a7484a90b4d03f5d0b600faa5a4c82f59183604ea45f5017d866bc26f884443f790b603eba0f8485b00f6d0fdb42d80fab864fa339da4741c31210e386e193eb481048fa37590dd88db606dd81b681c7e0e1b041522a5919d44f3e1ffe0485041521b695dfe0db61a38237580e4c05a80248212a417540fd742d802b387d5416c07d54327d68be8db606eb01c30123e8a964242833a810548db7436f2bbfc0db80dbe039001c78b4dc1b681c740e3f041521664090a16b20e548e56472ba36d81b7606e006eb037781b7ebd4a175e8c9e46a701b500db005144655a2fd8338c5ccc5d7c481462d436ec83e4171996841704b4d41245193c8d2606ad81af00da806d8024ca32ad0a620b8f0338a2d39187c2b2e0dbc06fa041521384274c2ebd17760fab4e858769864fa33a80ce82c9a193c867e5387233f8187cab521b7c0e2a0aed0fff0475812411bac8dd74376237691b6c06dc06dd836f80db40df70703838d81c740e3f039281ca81cdc06f206ff038381cce0e7706e78386c0df40e2a054b2297c67e2b371451d8cbcc1ebc8a6b421d040045d7a1310098a04c6074383b681e2c0796040382038176e20103e23040045d7a3ffc67c084c40262813181d0e0eda078b03ca90f2c0799040382038176e20ba0f3905d8464fa3ffc66e2b2f303f401fa80efc0f7703e50ce046766b320199683ea91f6cb3bd04aba226c1054856802bb22ba90ab2058102ad0166417ac85fe05ff02c7d0b228cea05cfa21682d641761193e8b8702e10198114dc05040287228690bec18f2175e8c9f47ff8cd94672c066043308cbd10bb213b8156e2ce79671a0b87033401e911f6c8a1f4637030b809948a0a1ffe095750a0a221c0cf806b219bc022787db43ffc0cd80a6e029c0ab711ebc87a4432001364bb84327d0a700a6b0330214100cd0143a0bb08c9f4312813c913be866930770fff0280014080f488768444b0266d98a422583a04a0e862d4100109228c2e19b7a21fc0af0a56324910fff19798fd7862d22bf927a0366a221a96ae175e8c9e436001b500db013130bc10c9f47ff81fa00fd4077e07bb81f2866a48500028101e910ed08538044b011910cc0895744fb819a427942ebd193e8fff199ba1b410da4867c067f01b001b360c5a43162ccf50bb20c2e156e23ed90cd8089e033022e1c4abc327d1ffe32f4487a8198422fe1e920c9c8c9b4637b2cc836821b490cf80cfe06930355c298a15161ffe059603b4211a1119e84582b110fff0280014080f489f150ed1089e02e1095787ff82cac165c0fb65164076886ddb314969d83e9d1f4c9ce123550fa745970ece86e7837fc1c36046444efa27dc54b42f7d0a1486c6467f86a683162cb4027d41b324b6e327a44222d3a490c8c9f46eda1bc11b6c06e0039301ce80bac8bae45cd1198997582a5965e67f7e183650961476104f60d326075d730c9f46eb21bb121528db606dd833a81cdc822e1c368e1e46dd81b800dd80729485304a804ab182383761d51864fa386c0e7084ce0c58a622138707315221a5b82173605d643932393d1b6c0dbb071b01bb00b248967123f062c4338a59e036641b69243c1761193e8fff063d0bc98655a85e80613030a80cbc0eaf03f4abd1c657807b0580a07ee82880cad814ae104f46dd837fd051c16d816ce0b6a03eb21fb94fd6a8394886858b43b54c641151e054918e932a782482c91c48fc3ffc5e8e329f43ca01f91622a0fcf580a14ce82ec23ffc6524898f026483cad201c8f3a4737ac0500db8078a4384851999230ca11201c8e6e439c21ce91b6c0dbb0370037581b7406f002482754579c42ebd193c8fff07ebac0501ebcb26802f021b010cf806cc0827a31690c588dbb0615833681bf40dff0655a30bc1f6c899b04f3a13c1113c04ec4824921e82ec23279193e8fff02fc031fc18f60fbf4655a12180cc2091f46eb2375d1b6c06dc036d01c201c740e3f0395039b81c1c0a3745eb2198119cc0b5745ad2166508600c77023c169897a1107c87ff8c8ac1fae8baf4807216d816ce0eba07e3a1f61647205e04ce02720820022ebd0bf20bf717ac818b14c440571440d273140aa4084703b6250b43ef42ebd602831ff42fc82fdc18fe0c7b0316298880d98867c03500c855201c85b605b3839bd0e708f5b436e036ec0e12c75a08008fff075583efd1ebc85b407d52bd2c5eb2057143b42716d10348552053b84db4108e145107db2537d0f488dbb45950baf464f2327d1ffe05e0575ca1b010a82067c068b01b3018b4862c4615833681956866106178c7601f6c8f5e4f4fa266c1b760dde06f5037fc0e7009e743302221c0898089e067301da1094284624483011404b7c40393d401ce263a8848429bf0a3744df9f8582ec23279193e8fff02f5018c418ce0cba075b03f595e8e0fdf580a01ec9636485b605b383ebd1f8ca7eb431f030ac509c8cab4886830bc1dae8fbb42260c5b108d098f81c1d31ac463f83f19090c091f4a47051a85d7a32790bc086c0433e01b30209e8c5a4316236ec18560cda06ef037fc19568c2f07dda266c62d889e7438323839113c0db6036e012850db40dd73aa30baf42ec2327d1ffe316842f50319819740fd658b50c5e40bc086c0433e01b3018b48c2b07efac0500f64904f44cd8295d6b343f7d60280c7f03d923f19090c091f46eb236d81c7e0b9616af06dc07070266c14ae286e0b6c2f621f5f0fff187e2c45462c087440795a16d855663c7e1ffe2f47189183aac1fae8baf464f23ffc60280f5e5896217e417ee0c7f063d818b14c440fbf4655a1b311b348d9b42da019840cf80cfb067f0bd2c1f548d26034b034f80d4006b2035c035f80d800d8e036c01ad01aec06be036281b201b5e06d203b422b994f9ea97003d22295d1ec42ebd193c8c9f42f021b010cf806cc03162336988cc3279193e85b605b38c1a95ec4301403d623e9d0c7c0cab43308295c60da7a7e175e8c9e47ff81d500f2807e442db02d9c0fa88fbe47e7a18f818fe0cab42f021b013380067c0767a1b3018b48c2f03ed27a7d0898531e193e8fff1877a2dbc0b70079403f222ea91c9e8dbb18780413c3d74c0507e7cc39961d2078a580a0f3a833028c8873745ab92092852c2d1d05d847ff8c2081d560fd757a38c0501ebcb0c2048fa37590dd88dda46db036ec1b7c0ddb038401ca81cdc0e1b037d0c311619a85f85eeb05d85851012850a6c051a451ba2a59142c04e041af0fff185b8faa87ff82418090c0fbf463f8413d1b760dde070d81ce0614412860800891f46eb2375d0dd88db6036e036ec0db40ddb0395039b80dc20e1b1841812856144af59184b2206911d46886175e8c9e464fa17810d80867c0366014b00c588a96466d029b979941001175e85d847ff817e00bf20bf717ac82f594c44057157a5820690aa20768442385620105484d1108d053635fd0baf464f2c04c0bc086c0433e01b3018b4862c430e0336860d0306a580a0c1a5193c8c9f4655a198414ae104f46dd8386c0e70540a5ec41f625a761eb2193c8c9f58250247d1bac8dd74376236d80db80dbb06ed8381c1cdc073c07070386c605c0cab433081981602eb04f0537012850b9cbcde193eb04b0330229b8a75c17048ad43279604cb03a580a0bc351956af41033081f79418608eb0250a12d012d4214d489085d6864f232ad0cc20c2f18168c0b91bb68dde46db036ec1bde0e56603d08eb48750dba46dd837785f760f5a447584728250c12411bac8dda46db036f80db4072a037d017615ee20bd649142306809d2885e2d390504052b8266c50d428ed78141761193c8c9f42fc0bd885f988c86032201900195687d847e3a19845fd8890702428bf685e3804904330237591bae86ec45cb836d80db80dbb036d0376c0e5406e10727820a909428bd645d521344157404aa108d05d8464fa247d1bac8dda46db036f80db40e3f0395039b80df40bd643302306c5ee604ea4268882a864fa241c090a2f99178e020a90cc086da46dd22e5c1b6c0dbb0393037797c1432795ec42fa903ec23d995f6c0490448fa1218120c0fc74321032ad0cc22fbb46dd8be6483e4327d1bbc0e1b039c0be04330417611bac8dda46db036f80db4072a037d02f59183604ea4274a1344818c1761193c8c7f063d832ad0cc22f6f57beabe7c5ef6247e5f202f9607ada1210120c082a4210023a823d2836e5e72848506ef220a91b76042041b70c9f436d236e91b6c0dbb038601c981bbc073803302be041eb68b97048385c505d54241814dc04a142540a9682ec212411bac8dda46db036f80e5406fa17b88bd6851f2f0e85cb815a85ad4306c09a013aa193e87ac47d3a1218123e8dd64376236d81b760e6e072781981172e175a15b6b4ee1b760dba3df70c9f470d8393c0e700a9648ba8baa820022ebd0bf20bf71311015c508302b9a0920af39123f04a14487a23a80dd4a34910550fff075583ea9221a2b9a175e8680538721a040bf25b8a120cbc3e175e8c9e578f01910195685e046178539c36041215788c23ac250c3279193e861c066d033ac223c32ae193e8490448fa23bc11d404a1425a025a8152c8baa466b05c485d7a1b511b56867c067f01b300d841cd50c590c8706432f0d873721ce10e748db606dd81b801bac0dba037801241123e882a4483823a8250c5d304e542ebd193c85e0578321b0119b4841a114c2c5e175e85e04322a4f94360c190175cc229808a418860db48dba46db036ec1bac0dde02482247d08ec0907094304450afd0400443702b9915ce858a041b04618200212451ffe046a046b0235c08d8092e076d83be80efc8780078382018080c092604950b9380ef085b6064f23ffc5d6c900e43c3239b90e70873a46db036ec0dc00dd603780247d5d7e2eb95303abaf40ca02127464da19f04ac606bc06bf017280b4ab97a1476104f0ee30640063f81dc5090c3bde5b68327a18fe063e55b90baf5746018b10d988d9b433e033f81a9c06bc036001b500da405e057480ba515cd48baf464f216990b4a8abf05fd017140ce005d64854828a81c9e849043b8a36ec0e28107c42108aea864f2ba44655c36ec8d1c9ef43c34b9a918fe1e1a1b6c1caa12ee118a175eae82062d21b310cf806bc0360017810bf405f95ced0baf572c8b9cc5cea8daa46d5a33ec19fc0d7a0361017810bf405a65cd50c9e57348cab85d7a327918740cde02f021b0519f60d7a02d28b93077bc30bc0ef4ae4d45d7a1ae90cf806bc0360017810bf405a65c8f2e451def0559047782ba910be20aa175e8c9e42fc833680bc086c04361219f019fc06ba06d5ae2f9716078697170c9e85cb2e488515229dc513c36d86eb4855d722c3bdd41860b960a2921214120e1fd8094306440b4d0b964e1f05520ae323461156a0bb864f21b410da286d2433e033ec19fc06d406bb0366c0c588c3a0655a331c0cc42cee193cadb256e8ab89c5a82981e193c8541053b828fc14760a3e03b8ab8210da086d14369236994ac6067c067d833f819fe0688036a0343c1a2e0d9b0343018b15098861e061d021d908ac0cab4ee98462864f2b7750cc4064a16f3832ad18742622031621b311b348d9b433e033ec19fc0d370359035ac0d780d7e0360036380db00d760342819c55bd20ae6535a021d915deb5fe1ffe0ac642b10baf436a236a90cf80cfb0366035e80c5885fa02d32d7185d7a3279192e85f9063d818b10d988d9a433e033ec0da80d765b790baf464f217810d8086c14361219f019f60cfe035d01b300da00d7a06d5818b157648a3b03b8ab6e8192e8cda0655a331c59dc32790cc4064a0655a33780b4ab5c655b886505a1d0baf462d21b311b348d9b433e033ec19fc0d370359035ac0d780d7e0360036380da806d806bb01a140d6006d202f02b51d14ee0a3f051d828f80ee2ad8e56c601d7910ec1437456303bdd16ce41d60ae28ac65ae30baf464f23ffc0aa40aef16bfa17e817ee0ac602b08325d0b920c6b26630c9e47ff8b5c918d6064a0655a169818740bfb4338a26d90b9288aa162f1d000a2a8ef796b5031691b348cfb06bb01550a25c30ac14ae099b0f4fa36ec1bf40dff070d813c1152c8a6b09d90c9e56a38ab710ca02d0e49dc04921193c86d04369236994ac6067c067f033fc1ab606bc06cd81ac40c588571466f033680b4a159a175e8c9e42ec8981d0ca0235343310331c0c9c86d1467d835d859dc2ebd193eace84292014940a4c0a4e074b03c681ed607be07bf01f041f0c8a96433c01c311c348e1b46db01b701b7607080395037f80df22d0d168f21765682c327955b88650168725119175e8c2b1316230b80bd807b843272958c09e4aba302260ec793030baf82ec228ec59d607aa45eb2537d09c004840a3105d8464f217e017acaceb09980981d0ca02127433e0349846a68c2b0617819880f70864e46d3213c919fe044c035883b1d298a110d12d4256c851d81ea92860537e0800849145d7aaf4d10f6043e043f021fc0e880e9b075703abc1d6c040202028249c12560eba433c0b1b90bb22cc6062d21b311b36867c067f01b48598e8a77051d84f1c58b61d22241e981e5934acc114208a1304b2c118608740439165c2150414ee0a3b023121d215902345a175e8c9e5303a19400cc421274327219f00da4868e06a701b000da80cfe068b8366c08c4862c4880829e817ec05f90e5d03a9909020b9605b38145028a484860e910c9e43a02b1fd591026074328019840cc421274327219f00da486c0036a033f81b36110111900e8e853b828fc14760a3e043b21d211a0e867c09e3ac5b85d7aa10450982622031622b9d15cc8d9b42a902fdc19fc075143690891c455a0c9b55ea20bb85d7ab16058b405e0436021b050cf80cfb036601a700d42062c55d9229dc14760a3e03a42137013dc25ac1d1d262c02aa13d285d7ab0ec2d680c5a43662366d0cf80cfe06ad835ac0d800685035801b480bc0ac4442a0828fc147c046210ed0c9e49dc0ab7119368571466d018f819b6058c0acd0baf46158b001087404391616817810d80867c068b01b3008c4862c42a0abb285d7a2f680c2c05ec16070b05c08c48541156e21939259606d04369236990cf80cfe067f8356c1b3606b102b8a72e82b3434591a2e867c067f0356c0da806b00369097102b8c32794ac61f64064ba19390a820a3b0231297491a2c8c3e066d819f01ad616320e80abf4461701d4508980468437321ba11b6c0dbe073701ca15f542ebd0bc086c0433e0341c0d98062c55d9228fc147c21da193e8bd7061701d454176844c0234237390db80dfe038801c6057a82adc43360198116fe052e130d8162113ce84220abd0a3b447905d85559a2a78153e055007cd03e6c0fa00bc605e581f490cf02b4615c58ae4d56bc8c2b15d183b2957748c2e03e32469408d09352161d0baf42f021b010cf806cc03162aec514762127458f229a1eaf040045d7a33dd19f4867e434026f390cf80cfb067f01a04109c06d0572f0baf4886a219c10dc0cfa433f21a01379c9ccc067d833f80d0206ae06d58361c4b88178257228c2b509d0baf462d24f490d98867c0360120d85d7a1764570a2b8613c2a6308615a84d85d7aad79537e2b7715b6217e817f40ac605fb818b128dc8a3b0bb82848ce2dc2ebd193c8cf7433f29c390cf80cfe02fc830e80da00dab4b8b110d0765259781eae8a3b135a0981d0f8c866108d28295c08d0966c42e023d593c2831690d988d9a46cda19f019f60cfe069301a580d6406b806bf01b001b1c06d4036c01ad01aec06be0362836bc0d6006d24f9f25631595a30ec0ac226221387018b115cc86cc46cd2a4b40cf80cfb069301a580d6406b806bf01b001b1c06d4036c01ad01aec06be0362836bd3e7cab4d56081bce088683b29561e0c5a4366236691b36867c067d833f81a4c0696035901ae01afc06c006c701b500db006b406bb01af80d8a0daf035827cf9586230f956fc30bc655c98880c58aa5842b8a1b3115ec067c03590aef820022ebd15bc056202b00ab8c4c44270e0316220690d988d9a4417019f019f60d26034b01ac80d700d7e0360036380da806d8035a035d80d7c06c506d7816600bc0a7cf42f6059e861f0ab6c221a0eca556e228ec2d083d5e4be097ea193c8cf7433f29e150cf80cfe1403836ac655cab01187c2acd42b00ab2555869e16175e94374573298b12efc10010ac40560040d2ab0c15544f4a4bbaa841051da5fa820022ebd4c44270e031622b9d15cc86cc42b1019f0103486c0055585e085d7a327954728c1e060f818400c220612079781fb00bb80fdb462b219e00d988d9a46cda36790cf80cfb067f01a0419ee06880693034dc0d400d4606a70356c0d680d3b035801b480d18228b551d2a870801040045030a9a415ce8ae655358aa11298a1cc5441b08c7820021da554eaaa78153ea10a410ae13e20800881a499d220e820a613721476191802982a6c83d2a8c8114b42351452f829ac1ebe8a3b0c8c044e02b3410010ac44e2608009774088681da554aaaa58456f021380ac0081a43f02105816ce0afe07dba295c089847ee08008571420c25b591568a9140f4aa320445b02968119ea3514373229ac1b6c0f5f46ed8646045d421420fc10400551f015c50830081a42120109827c41001109c0566499d2646026e41001175e8c9e53c8219e04fd68c2b14272a8350da88dab433e033f81abc06ba06c781b300da0067e035c81b080c58aa1502f0297c117b405ec051d815c5192e884e13c3033681034a5d244171d0085d7a32790bb205fa02fc8325d0cc426b40c310baf549121764538c29bf14be01001175e8c9e54f3217e817ec05f9061d032ad0cc40c974368236990cf80cff067b835181a9c06b10886828180ae28760076b81da80ec2841812d0a206914be0a6b0212828a83b142ebd4c44270e0316244340d988d9b43b003b5c0ed40761433e033f81b1c06d214e922fdc19368a3b12d607628200215c50830081a44238109817f68c7f032003b39510c849a3fb129bf14be0a65d0f1088b60467a91e86e7c100109228baf464f214784c0ea1274998084980ca00662033e05dd038b6064e4693035181a9c062c4368a36990bf40bf602fc833ec19fe0d36035281ac40ae28418040d22668084a1eef5105a281d11cc051442988499820022ebd193ca97c14b1a1900147626075093a4cc019368650033e0369938b60d4606a7033fc0c588a060358817e817ec0a2742b8a10940830206a0c3c062c4366236691b36867c067d833f81a7c06a0036401b48175e8c9e44eb0a5a10cc40618508ca2fe935a42ebd192e864e42fe029dc4f7c327952b0861c061d032ad0cc20c2f142f8a180464010681e7726221387018b10d988d9a433e033ec0d700d8e06bb01761193ea947149f2309c0f4ca20c0f610400456f02138158c081a42cc020b8167485ba51bf0400464f215c50830081a421302fed18f60c7f0655a16600cc40cc7142f82ced447808de2c7b040042b0830ec4c44062c42b8a1b310830067c12daa1ac8885c1001175ea909131109c380c5886cc46cd2366d0cf80cfb067f01ae00d800d7603690178117b405ec02b8a325d109c2786040d220b82cf4100109228baf464f23ffc0c3828dd42aa01858185c05ec0655a973819b40cdf061f815c5192e884e036821b450da4867c067d833f819ee0d76035f0355c221a081a441702cf90b740b7a425102518094c0545451d8a1ad45a2223c11568bae820022ebd193c85e0436021b050d848d87433e033ec19fc068106af0359c0d740d8f0368034b80d4206ae035b035e81b2c0694069f835980d00110d145022b78109c081a420b020b851460cab5163a4f2c0c308c3e066d033781476057802b32325d0afc8b3602d2a11e8514a0760076b81da80ec4a5ac0ec325e75168a23c864f21988198e2cfa08008491464f215c50aa2041802a90206915de0847021201094084c28800655a8b1d19b40cdf066f0150414760b4e04b3012650944280303b003b5c0ed40ece43b122d9ca5f41245193c8650033081988500ea127464ba275832300a77063d027b80c42a5bc458b22e380b8a049942510a19c0ec00ed703b5084143b0ca18050c487884b5724500fc3c50b450bea16e232e455e1e9e87b245358295d1a8c327d0cc0a856429c029b879dc853519d68db6073d21b980db8046846db942693160a10541cc2ebd193c85fa02fc830e815cc8cab4358a198819fe0da6192f06d446d5a19f019fc0d5e036601b084b5618b2175e8c9e541682b991abc86b15311219f019fe06c006d309f002f041001175ea82542b2017e84c44270e09c48ae7820022ebd0bc086c04360a1b091b0e867c067d833f80d020d1606af01b300da00d2e034a01a0015ce96c70316215440aa40aaa040d2211c10ac042913f9aa00d193c86501093a28ed2eec1245193ca2c74655a150414ee0a3b03360336819bc0c9744b3018d0093284a2110494b68e6a21504147608c6076b81da81d9c94550ec50baf53c2831690d988d9a46cda19f019f60cfe069301a580d6406b806bf01b001b1c06d4036c01ad01aec06be0362836bc0d6006d213e782b9d4c60483608008baf464f29eac0ae2855205550155015de081a42f021090084a042613de230e80bf20cab46358c978248a32791ffe0bfb52da831ec18fe0cab51a9a172018d60541053b814f81996896605bb8499820021245175e8c9e47ff82b78109c081a420b020b8105e138802f0217e80ac20ac605fb815e00b300c9b457f02ce944140a7705bd232ad092485661e7407ee07ef89d0517ae055413af02b9d4ef427804e4105a20b310cf7433f219f019fc06cc4ef7110d4437019f9398a0cfe0b9b8c5a85d7a3ffc0c2c0c2e02f609d980ed8910d4437010e419ee867c068d01ae81af62525425102de8167c850508e9228102342373d1b76236b437c889d9133648a2175e8d5e46afa1ac10cf80cfb067f033dc1a4c06d40687835d80d7c0d1706cd859e818b490a20617017b04e4227204a628231d4e8816ce111f049142528251c59f42ebd4d228c2b138f817810d8086c246c3a19f019fc0681068b035780d280680139809c84573410014e420ae74b638154815540fc743ef22069108e0429139186f3c3b6450b4455a9ad6221a24220ed9040045d7a9c310bf405640563098881f8e8b9613870206915540ae7488681db116ce22ad0bad0cf75313067e820022ebd193ca6b403ef29b7c15cc8d5e46afa1ac14c44867c067d833f8187405f9061d833dc1a4c06b8035e035f80da80d76068b832ad0cc206620663898240ed894c504632231d4dd08aaa430504004248a3ffc2e8e881a42490251c109e05ca43c9049145d7a9ab84844076c443704435398a0cf7467d219f90c58867c067d833f80bf20d0e068b035781af4069402b8a53140aa225134251022780b80049944478162108c48e2f438c2257809620db6036e02d381cdc0e4e07e3a2d9d05dc30bc0aa4057152f2a62286db0225c8574100114f6167a4627036a91b56a622067d833f80ae286a1033f015440aa40aaa088681f791034876c442381090084c04fa03d428c81455a226205bf84f5c9aec1001175ea66e4677829ec0a84167a436a236a91b56867c067d833f81abc06cc06a7819f80d840c5642f0218700bf405f909e582fd84bca8ae643d422aa8221a081a43b621094441805141ecd040045d7a327918b486cc46cd2366d0cf80cfb067f033dc0d6406c006c701b500d6806b002f0298c1221a076c531f015c50aa40aaa03ef22069108e04260a168991019568661130482fed455a2262105da546c16ce0f6643220fc78336030e828b68bfb45b3819087e3c100115bc056402b082b181034857807e3a105815fc2247115682d9c41761f7a0800943749e9215909c4c2ebd0c2c0bda02f602b9d4b9c988a0cf80cfe0366036ad30e435790d60867c067f01b501b36167a0c5904684373237390dd08db6036e036f81bb60e6e037901c600e50058845d5a2eb917360b3f0a8004a1830f08c803d444bf91aa41781458e21060d81049152ffa5dc111fc84d209228a070240214240924295a175e8c9e4655a849d0cf806c010af017810c9c921121450baf436a236ad0cf80cfe036601b400d8412bb18b5107848e5891f85d7a32790bf40c3a02b8a5aac655c17812426357a175e8c9e52e9017810d8286c2467d833f81b3e0dab032325c585d7a18580bd813e9192f0c9e46af21ac50cf80cff036a0369819568cda192f1288192f0baf464f217640c2c05ec02b3232ad0c7c325e1f76079103ee01e894b583d6a18760c3e4b5b0400431621b310cf80cf706b58206908482c5e4aae32ae14d69686175e8ae74b608ae6820022b9d4b3e88360b4f86c082f0230e8655c295c133683b208008baf4573a2b992134083602f02231d0bf4068c49ed062c92b6221b84b1c867c0693053152c5435780d982127084d235485d7a32790d80257a0573a1ac10d628cfe067f8366c1b4c062c464da193919b405f942bd040045d7a4ee0106c05e04463a345d0d188cfe034081ac01b3c0ae642fd062c85d7a327939981cc50327231690c58866202f622c7836821b490cf80cfe036001b501b3624d00c5905d8464fa309c185413fa175e86d446d5a19f019fc06cc036111ab833b02a3c30fa100e4737239bd0e70873946db01b701b760dbe06eb01bc40dfc0e1f071781ba80e040e3706dd038b81054a53645b5011d8248494cd174c05d24a61091f483e012152424449516ce0fc74e02031690c588c2b030e07ce00af208ba0b252513479d01f481fbe100e473721ce10e748db606dd81b801bac0dba037801285095875560bc08c3a0c59248545b382da81e74078603e103f780fa20fdb075d01e700fa40fdf03b623f1d0a040b2e1248a174049e696b8436021b091b0e867c067f01a041a2c0694034004380420a1ea2175e85d8464f2327d33801c1b0e02049712cf40c5a4316230ac0c3824ca424602e68173604a14377237790de086dc06dd81b801b8c0e56039d019810cc20cab461d0178117ae0bd64fca1f8585d7a3279187c0c3b0655a42882f04931512d40a6f025b082c048d42ebd193c8c9f4250a376d0ddc8dde46efa1bc11b6c06dc06dd836f80dc00dd6038301c301c3e0e2f037501c081c6e0704071701ce81234a49542a3014e014d606604487a14100cc208ba040d8217810be0cab427f216451874057942f022f5c0abc058844ed8a1a864fa2a590a5c469a135c178249167a8a0c0a04ea4274a133810bc20aa09581b8f092e229bce2a4376c3aa212860fa491f61f8e890f4e0d870103e74967a030e062c923c23cdc23468dbb037c96ae83e883f7c0ed891a3428102cb81b760dba03760247d0920a4481234a12b0096890d2193e84a146eda1bb91bbe8db6036e036f80dc806fe0386039180e4c0e3706fd838b8175c8a5708e102a590af205c4433489141083c227e09e489e74276213f0084009f704152217c2c8c327d487204a146eda1bc11b6c06e0038601c980e740bae42eb2295c0b7c45da3abe12861b7406ec048fa12410904426e12d409070dc79c5491c30cab852d890a009e48dfe436e0375c1c9c10890921094f025501241175c916c0dd904210b0d07ee07efa41e8f7d891f84b384a182cd08e6c1e7490660ad80c460b2307d2482f094f451d24084807239b90e70873a46db036ec0dc006e606dd01bc0119e84684c120225880f48fc5112c04684373237390dd08db6036e036f81bee0e6e0379037f81cbe070e039402a5920208fd611d6255e193ea3d80330213b0c22c327d479823d50467a11a13048044c11f00198147ca0a9651b7070c864fa25ac19d404a1513c8ddb873721ce91b6c06e0038601bc0152c896b09430c9f5195845fd1a8c327d0dcc86e846db036f81bb60e6e0387084cc250c1761193e8625032b08ebc291823b84373236d81bb60716071b01cc409428579106882e6c08b40592506d05908467a60909c64181409d4a36b0274a1338119e885b1055057a47590db603731efb864fa1f792348046848b30891c0dcc86e846db036f81bb6070e0250a2a59173605390a2c0bab82a4815181e7407d202970296c193ea387023421b991b6c0ddb0737012850cc085ce11c4011683180638609e88c8208988dee185e316a2c7a891f425407bed193e86e848c6236f819ac47f20c342f5a193ea24711568198117340bab42e2239191c8e8db6036e0376c1b9c40ba1b6c06da06ed901e82ec21b991b9e8db606dd81b680e5406f90274a13a9133c04ce05eb21384415436e80df204e9427521379039411e016d458f60a980a9a0ae322c70c5906780e2d8c5a906882a592dac870e4457836f9154c1c9920ae8c3e0db836de0dcc909545d50e6e439d236d80dc006e6039301bc0837410010a520636032723269182e060803208281c3dde8508441b899a85d7a8cb80c9c8c9b4637921085d7a18200c0c17821cdc8738439d236d81b7606e00373036e80de07c561b6c0def2d5d05d8464fa22d8119e86e64374236d81b7c0701038b038d81cdc073c038701ca0201c8c1a09448b8e0e4c872846db036f81bb606e83e2b055905bd858583930bae833028c0d0aa08b9a193e866045cd014e0188e22e645d5a8535152c89ff493788b44447485794517825589a748b1c45c6867c036601b400c54864e4615818d11724327d0b820cd6106884a185cd0311c2c9429790a1c1245175e8c9e464fa34980d8006d4036c012650bc08cab429a019b018f606714330217140b822eae0bb0898f026401e21116c08cf4c7e04fe86e787e1d112e11a2175e8c9e515e032ad0da88dab433e033f80da006c20e6a8c9b85d7a327918740cda02f02897c64dc32790d4006d40655a30fc14ce13e6133c2f5a09b88c7e0ce307285151236f808b006e8119f06f9512aa36ec08b454720d80121044e907264394236d81b7c06e80467a11a108b45622452496ae46f7a1be51b6c0dbb06ed8373ca77c176145188a9e054f967c82548772423445e0d126c3f6d0a3c897a0da48cfe034c0355d10dc13a909d2883e206314e6193d0c2e234904684a8da1b990908045806db01b88a92c36d81c8c07262c9b05d84312a26685d7a17610c4a06c006c70178121ea05f8056302fed09a809ce4274a2f9817ac860e4395236d872d41128112e56260a3c326e24101b02175e8c9e460f818401fb68fab433c030580c704d421bde86f946db036ec0db40ddb06e787640250c58f520e68dbb083e2206c083c546e1cdc8738439d236d81b7606e00373036e80de008cf4ec8102d85b382da8b00422d8193ea2274467a2e580dcc86e846db036f81c6c0e6e039e01ca0164c900e033021759169e053819d70c9f445b0233d0dcc8db60735039b80e7806490807019810a707d9609228c9e47ff8148809280496025e17518248a3279148c281e09228fff02e5212b80964151614d6881e0c6c142a18d6167a0bb0898f28fd08b604dd827fd26d21c060922895a26230491464f23ffc0a420a4f053f829d81956852a0663014a419940664109325dc0436421cd02bc0126543a421e2048b0876808008491440d211d0085884b105a70166059dc100143b6081a423f023d80b30047416770fff10eb82cf9155c50c608008fff020c810700b0050ba0800a17d020022069084a87160e880e9b03a423a390e808a6b04cd826ed0bdc100109228fff0202810900af004994447025990b9085a650daa11d1166e128602c00b2f824502cf90ae010f208008596059708699080a0401044785d1c0ab004604930811d059f410010922a19450cc886781034887b021f04608200212450804049944af21848200285f40ab0087742448b3e820021245431a840204958156028824fd208008491424ca206942fc218142cc22d3909620460441b0106459f410011676841c0b39040044170106059f422d841d889ff480721c090db839be175e86924950a1a040bf20da719370fff02be0b7a85d7a32791a3c86904349219f019fc068103600366c1b4e2155193712081a6f0a560a8b16a019570baf464f21b000da8851e084c26de0b9219c60ac217260bac91211bb70cda063d84ae831542ebd193c86620635073543154327d1cdc073c4189178042e613f0837420d4893885e08299031f8212280be0b82335e172c2eae193c86cc03680193919368634066d0335d185618aa193e8e1b039c048f854b414a024cc19810a722a5a234e1c32193c8d264695219f00d0206cc036801b5825d218b24144327a193c8664066313b5864f219b819be0c9b4908862c88e10128514de11b6318909bb0a33210d193d0ddb46ef2377d1b6c0dbb06df037bc0dfc0e5606fd813b1085c1a800da87b2e41ac1762119e846844579426836a24f1031641761193e8a5704cd883b114de05380535812851bb68dde4378236d81b7606e006f781c180e080e56039d048a00a08066045eb231d850dc1761152c941003862386d1b6c0dbb070381ca80df209ce4914013a913760bd64282017c450dc83642ec4180431241be41cac50da286813aa133662c208b0509a119e98240457882a853781164152c98ac119f0c9e4693234a90cf80681036801b580c9c92b419370ceb0cc10ddb4378236d80dc00726039d20bb831f0cab867d8d1f8b2f8c9f824408278414a8500028103c3d1d7e9e9f452b836ec80e4327d1bac86ec46db036ec1bce0e6e070d825bd152c85ce247d1f883e230a5704cd84f0836601b4018b486620c9d049a1047a1524201c8e6e439c236d81b760dd606dd023ac12349ffd0c3e082a83660c5a904503c3d0a007c460e7014f622b52068103888150123e8dd646eba1bb11b6c06dc06dd81b681bfc0dcf1006881390a040ebf452d8225808c88a9644fb822bc13be84ce10550b6703c92804c11d6091a4376236ec1c360a5b152d1ffd40c50956152d0c5a43272326d19b44a2240b48b6703c92804c3ff08502075fa296cb6b4815014b60a96500987f603c9426ec4fdc1c311c368db606dd81b680dd88022193e891f46eb2375d0dd88db6036e036ec1cdc0e77070d814b0152ca03f429c111e864fa2a5914be05380535819810f1285c11017a19f00d9806d0062d219391856063419af0c9e46a701b500a248c7e19570c9e4320864610da0867c06a701b502e80144a1476078944dd8420514d6104906dd837781c0c0e1b0250a2a59120c1238445b9487852f829ac3a821e260a587e460b8008eb2a01200b0fc12004824d05c703ff8091f424827ff411d420aa23468dbb06dd01bb0123e8490482521210fbb41bb11b76115a48399ec6864fa7e2109341fe545ad85c703fd28dd64376236d81b760e6e070d84569201c7f6a123e8490447507da841547f31201c8e6e46db037583fbc08eb09210b6702db01e493eb23c7a12ac05c1231b0c9f45b385e00105488ea02482608d1bac90a942e0836d8172e5a3e11d6052c0fc887ea43f78847a0fe182a593d40386e14be0a6b03c4a5da90a228b673ed106d032310c9f4fc2a24691b760dd646eba37981c36073806db01b70152c8e07029c029ac0cc0850402e0855104abc17613eee091a46eb2375d0dd88db6036e036ec0dc40e070395038381c360a964535814101434850e42fb02f590ad804e2045d0431851d81e2514d60a96470da36ec0dd8104f42db1f308fc11f7286e783778b38c36e80dd819191055100e473721ce91b6c06e006eb01bc0094284ac0eae22d6ceb541214fb9c1e25090a0a3b0fb887928f501f6f823d01210ea74377809428a6f3a1f0a96452d066082429d688f919f2b83c92353924106462173433ae193c856002b8a35790d60867c067f01b501b360cab461f062c854781524201c8e6e4737a1ce10e748db6036e036ec0dc006e606eb01c081b7406f00f8a83afd165c1f430250a12b0eaa412683e601ce103162187030f8082a4f9d023ac48d4217810b427fe3e6c089e12af05d844a7823a80b10855e45f709e7851d81e2511d614df4242091a864f2193938b606d2462d233f80cc80d570a8b0491453b812c00c9c9c5b0368a1b4918b48cfb067f030bc1a1e0d17044784628467a11a1115e04592b0d0f0f4f5da7bcd201c8e6e439d236d80dc006e606eb01bc03dfa85b6078f22cb816560ebf43c82233d08b050b6123e9ef7092108cf423422168083c20aa11d604a14256075a4eae47b8d09580a660f761eca828f018d80a52283e0b6c0f1e459703afd3bc8867c03500770426d8410609228c9e4f6522d6c0b6c0f1e4597016501d7e9de4433e01a201a4c06a0036a012653d5e13ce499d232ad14ec0a77062782ddcb3547abc655c7b0d11d6163d0c11a3afd0b8005960f2111a346dd836e80dd8104f0ea88128514ae607e09229d730ed4077f03c60845e0f5721b310cf80d26024ca1288f51430fc889418b118b490a0030e030ac3c8a1e68433e0363c0da01e910f4e812851bbc8dbb052b8266c82041245193c84a2024ca34a90d0206d60655a30bc0f2085c0047598238248a327916b60b6703c92295c323007894f3d2128811d60499469521a040dac0cab461781e410b80089e04aba266c227e379a09428ddb46efa36d81b7c06e4037f01c301bf60a9642760508909e084f24330813480c30857a113f0491464f2327d1a4c06a0036a0126520828cab4251011400cc20c2f0250a1e411bb686ee46efa1bc11b6c06dc06df01b800dfc0726071b837ec0e7404ec033022e681756859245830295c2794124514be0a77053d013d83c72867c069301265094404a14e1c8ddb864f234580da004624899219880c9c8b5b052b9d678248a32791d7e9e1e0250a128809328d264695219f00d0206cc036b0316921400cab461784cec3c8432791bb68dde46db036ec0dcc0dd606dd078110cf80688035001b50279c8a7702980299c0f128cab4f042413d16b6716e18b48c2f03c82113023441b403bdc853002342771c0f12963d420f107c8248a124814cc1de3075fa774809428ddb46ef236d81b7606e606eb036e808d088cf42280116013dc882a4350210780cf8049043681dc7864f2229c097209ee435021a850cf80cfb0687034580d980daa02312316921400cab4617888f875fa77050cf806d00ee385c702c7a9d90425481ba128662eba16b60b6702db01e493230153a0f130c9e464fa1a800da8104144f7a11400c380c3f0655a1984119e86e64374236d81b7c0716071b039b80e50066045cd01649175685c00af3049142a4840391cdc8738439ca1ce91b6c0dbb06df01b800dcc06fe06dd037ec0de004ec0250a12883b0204994533076301d7e88cf423421160089020aa298a08a704f721a810cf80d1603660118918b48887061584f2864f234991a54867c034081b300dac0c5a4850030ac19568c2f03c822278279412b009341d5d45ad8757d201c8e6e46db03758123e890705af0792852f814c0152c87894a500e1b864f215152ea627be14ae632a0b603c7a3a94900e473721ce11b6c0dbb06eb036e83aa28b6702db02da8d784247d09208482209507894c8c21904240e289e3a7a8a5f029b012d012dc0789451d874f80f249918432085c4c36842d9ca294749d0d988d9b433e033f80d4006d20e9881e4916ce05cc048394528e70a646014ee07894820a241808a0099b052b844fca91c176118b48c2b05cd8295c152c870c470d236d80db806da0371037dc1c6c072a06ff013b009e084d204d3020a917ac8482022e126784cd8295c152c916d20810c9e465503ab81dfe144f46cda731519fc086e055501ac0573c2ebd0b3c8c9742aa121084cd8295c227e62aa39c2062c462d2428039a886d0433e01b000da8440639c82ebe175e8e9b03bb01ed01f1e99600e02067000c588c5a4e6ea18f8187412ba192f0d9b4e2da33f80c7c593a175e8c9e4ce00706c19568c6b08510325d0bf21782175e8c9e464da193919b405f90635817b0e41c10010da086d246d3219f019fc0cff32a9040043662366d1b3c867c067f01a0419ee0d26035801a30ca842ebd193c8fff031623169391a8650061d0337c19b40c9b436821b450da48da6433e033ec19fc0cff069b835181a9c06c0068d81a941aec06be068b81ac4136e05e04231215500bd80bdb0617029fc0ae28b7a059f2167108e88b460507a1450503c2ebd193c9c81433e01b401936864e463f831ac18dc0cab489385e085d7a32791ffe068e035e035f80d8006d40655a199018d610a20327217810da286d246d322fd80bf40c3b02fc833ec19fc0cff02e5034d80d4a0d17035882d1d169c899a0231215c5166e0480453d01428bb9432790d988d9b433e033f80da806d2280307d2075d03f780f380f3a03c301f081fb607ee07ef83f1d246a92230ce0070103836167a0316231690c381c270d47070dd090408b704b7a379d1b6c070c35fd0baf464f2327d10548db746dd21b701b760e26071b86bd437ea066042f0219b00c2c32ae175e8c9e464fa206c10561bf20e0a8178118740cab43308703833041b511b56867c067f035780cfc66ea17ae05d8464fa1338381c06604a249af58737239bd0e708db6036e036ec1bde0e26071b83958dff41b311b36867c067f033dc0d6066ea175e85d843162187037ea05e045eb82f59099c48a20bf00ada045d8b26820022ebd193c8fff033606f491b7606ec04770246908f4090607b326f4c10348cf7467d219f90cf80cfb067f01b301af40d7f06d5818b1195690a202f022b180c886e9611fe6e921bd40e7b0de199668a6288c685d7a33dd0d00867c0340835780d980d8702b8a316917b4178208008baf464f23ffc08f4090607b326e9010348cf7467d219f90d00867c067d833f80d0206cc06bd035fc1b560d870316232ad0c3810a20675a178118f40ac6061d943987ff8219c158e16c746af21ac10cf80cfe069301af01afc06ca068b8366c298a08c64316222980c4285ca03220b4e820021245175e86050da3a3058181c060903e903ae81fbc079c079d01e180f840fdb03f703f7c0bc086c043612361d0cf80cfe0340834580d280680024ca531421c0110d03d42231921560a6f022802069108e0b9b0dac020a9099c04ea46f7a1be51b6c0dbb038081c481c6c0e6e039e0386c248c548e193e86da46dba36e91b6c06dc06dd837bc1c4c0e37073d01ce035ea15234274a1981137c48f60800849145d7a1f580f880fae07d583a7c0ef007b6078f03ebc1f4e87d8478f819e00c10060602f021b010d8286c246c32361d0cf80cfb067f033fc0d020d1606ab0359c1b1e06cc06a781a501acc0d47034001265298a1b05452f814d814de07ac43d0a28ec0c82050502a2a28180a5404a6025201449279604624463a136018ae88aa040d218610af004180afd1b014d8001be4133e13aa35fa8dbb070d8295c54b417611b7406f9072b020a909d484e942709616864fa386c1c9e0a96466b0bab864fa19d80cf40a8f02a4819e40ba4190e0cdc86a5835369ae003eb01f101f5e0f1f3427040045d7a327d34a81ac8454b815301534054e077581e380f980f9e040781f451f1c8660460b039bd0e709895036e036ec33983cfe175e8c9f4d5121814182c0c0e030481f481d740fde03ce03ce80f0c07c207ed81fb81fbe05e0433021b010d848d87473721ce10cf80cfe0340836d81b760d16034a01a001bde0dba0870013a5105484de0f510c9f4d4601f481e7407ee07ef86a3c91ac1d900ed88ecb460b06950d464327d0a041225476b83b280ec0076a0330239bd339c1ce2193e9a554d42a261c1e360f2e03cd1a1382002327d34a484020403021b834c01a7a479b03e7c1fb4684e34ce8e6e4737a36d80db80def037a069c11e5e0f9a33c519d94ce3a28ec2d5c1a5b4cf1211401eae890612df0c9f4330230780fc29a164ce3a28ecd04c316c0fd80fc64ce3a28eccf8c6765338e854104632345d235a5b1e34a0327e193e8b2e34a10c9f4d2603b5c1d94076003b51a13864fa2cb8348a8744074d83abc1d6c684e08008baf464f2327d346c1a31462d818b818bc0f3607cf83f68192e86604d1386d0864fa3b6c0eec078007839a1382002327d34408c1e079783e680fd8144f433021b310e70867c06dd833dc1b74081a4423882a8ceca671d147619f10d0806848342c1a1443c605d583c443dec2eac1e9a193e99e20cc107b40bab07a0864fa68240cc08e6e46db037bc2d5c67fa0bb08c9f43128309c185405e102f201ec1137609fb4cf1870182ec2327d0c4a06604737267891b6c0bc605e583d5d1bde0e5a04dd966d82ec2327d0c4a0632063381788179407b24879024181e9e851a44dd81c211b6c59be1cde8738436e036ec0de80dba04152120808b825be193e8fc603f083e3c0f720f26033025d581cde873847a321b701b7606f406dd020a9090408b712df0baf4c8b0326d0c9c8c7f0637017810d808d87433e01a041abc0680088696c7840d8207c0820082b0ccda30781d5e0780079703dec0f980fda03f721f850fac876a460b02cb80a0419160c8c05d580f6087a64483023b812348dd646db0379ccb34327d32709987430286651182c0faf325505d8464fa3f7c0cc08e6e439c236d81b760def072b013a5245409be17ad0c9f4cc10660c1fbe64aa330065fa193e8f9e32550c9f43cd192a820022ebd193c99684317031780eb40f06076b23eb90fc48c97459701b411b4c867c067f833dc0d62081a488682b1c5734327d329664aa117625be08f40967028a213504ffc2fd84dbc1b410da48da6433e033f819fe0cf7036001b501b3606b1088696dd867b834981a2e06b1040d24434298a0ae6421488c682ec2327d0c640c67075b03c1c0fd80fc647d7a3b5d165c19160c8c01ec9120c051a4384236d81bac6466244a192b462d83ad81e0e079a07bf83e780fd80fdf47d7a3d3d246c3b5e193e86604a08039b90e708db606dd837581ccc0704323f06d0493606d2847702469120c05040805a5d5c287423b848d428ec0c82326e0da08da6433e033fc19ee06c0035884434b5ec327d31d418f34c81019811cdc8db6037303758119e846844b3981182ec2327d184c0c2a31ef08cf44ff2452837341128161e935208d106dc1b9d1824422483739221213ca0bb098ef45e7817a0c714327d0cc08e6e46db01b988d4c1761193e85e902f5018c418ce065c0c6d01168119e86e646db01b681bce082a4241096f8c12211240dcc8dce46db01b701bce0df706ff038383198845904b7a1230287413b0099c277e23468dbb03760247d12d404b402eb22a590e5286e01c3d05d84c56a1524201c8e6e439c21ce51b6c0dbb06df037bc0dfc0e5606fd813b0099c12280275262582784295cc54c1c391b7c1ba2314a327e193e84ce0820236ec1bf40dff070d8393c0e7004ec027822a5912dc053905d5a19a43304176115dc988502f80bd687ff815c51abc86b0433e033f80d1c06bc06bf0366c256610a002e501691168e8641090105d8457522ffc577412451a4c17554453849985af0fa78807239b90e748db60370037580de206f00250a226811d4095745d3049082ec2327d184c0c2a0c30216d80fac922303b525e8c105484ce0c12211241b9c910909e3184e04152133830aa04a146eda36d81bac06fe024821078278c296c113408ea04f3212411bfc86dc1baf06da46dd236d81b760dd603930377809209714175d05d8464fa18940cac0cea05d5a12a80b8009df427922fa861bc60093068082a46dd236ec1bbc60ca30541831052d84a186eda1bb91b6c06dc06f781bd8099c604214b604a146ef236ec209e85b629bf044908d1049048e5915a820f010804efc327d1bb686ee46db01b700e180726070b82a590bac8cea0a75099b139d04e00a9584e9820f091a84e7248a04e3c112011d404684b1ea1b991b9e8b6706db036ec0dd206ec0487891a82ec25f512f2284e00bf5020a90db48db746dd236fd1b6c06dc06dd81b800dfc17d846ef037e81cae04a1427602f59129e099e13bf04ce0bee812851bb686ee46efa36d80db80dbe037f05f611bf6041e229308ea044d05f610db806fc259b0dd7070d024690a2c2a5a2f868db6036d0376c1bd60df704152128509d8179c426702268138e89df4914237f90db81be21bac0def037f01c300e4c0a964bd9820a92f3884ce09140271d0dec86dc037701bf0bc9c327d1b6e8dba4b8e21b701b760b6703750385c1bbc090f029d2128512348cea02548bab836d236e91b6c0dbb03730377829d811a2099c09ce46f7a1be11b6c06dc06ed837dc1bfc04a14276178484cd8273920808def46dd836d81bbc0dfa06ff81b68094284ec0415222684efc2da80b6c0b672c010c9f46dd24fc11b760b9706ef01ce022b494f609430438043505990080084382e49067803208326d0da0867c06a303538140c144a2e38082a447705c2d09208dd646eba36d80db80ddb0703838381cce04a142820143916fc05c1050d2269c31e4305890ec34f80d4044d6187e052a19570491464f214840f8486780a8b04004433010d840d45b84b72c17008d3c100109228cf7069305ad440d42f6c17ec17820a6432ae165c3e1e1a4c8694433e033f81a7406c20b7289cb86d5967a83108185831541288250c33dd0cfc8680433e033f80d0206cc06d58361c2cf446ae175e8d164b5a219f0185c487e10d4206a19ee867c1a0f0baf464f231780c60144a11fc12660db48dba46db036ec1bac0dde08ad2124109521286240c144a080088fa047b8206922208cf7425d16fd88ad22eb91b760726472721c101b6c06dc02820376c0de415440250a11e44abc19f09f9c215c40d45bb84e541144111e11820800849145d7a1004083409ba423022fe80bf804b1169d040045d7a26ac220c05e04a25081a848b2245d08f859d2175e8c0f2d33068106c385e083408d8785550ae7823882aa8b3b42ebd2d70167a0573a2b9918b48bda2d730a96438621c391b6c0dbe0ac401ba023442b1c40d410011ffe0445041b0106416f42cfa0f7284004573a2b992d7a8aaa0563909485ed017e82f0448752d525ae2175e8ae7457321550158c1782175e8609060705e082288499868b21a310cf80681036a03678b48c1761131c098f139d12ff1abd0454118d06c043612361d0cf80cfe0340834580d28068021c1110e1b57067c068b08c789e20d268269082a82cc85aa85cb0baa830505e084152269c50fc23d848b419f019f606d406cd059e862d436ec39c439b8330423ac0920968748820dd7839c019811c9e508e0bb0898e02648a1a82ec23ffc153c0a9f07b583e591f3607d005e302f2cb2f4327919dc43da0cf81b62137627ea15ce925e122f08fb0238911082b1081a8250a1164467c37bc1cb4060e09d3046849a9058686359419844b0266c4efc41cd15d48dbb0e291330280108b6119f0490448fa23aca7a447482eb459302ca689060250a376d1b6c0e270b2a8593cb1ec123015d458ee2a4e8db606eb0247d0b6c58ee0da4326e0b882eae193e88eb02960225808d086e646e721ba11b6c06dc06df039b80de4070e080714f982482472c839c18942c7089062c6906250a9a8233d08b404a146eda36d81bde0e5a03070266c27541761193e960042dc016e41f960fce065b01eb92c2a848404df81160119e86e646e7a36d81b7606e2039501be42a4a09ce42680bd683128537d1b760dcf038e01cc8119e8468445b01124105486da46dba36d80db80def07130266c24500ada03120b1f8ac215fe83700e5782ec21ec80f5407b00ae0a1160119e86e646e72373d0dd08db6036e036ec1b7c06e206ed8381c0e2c0e360395039b80de40e0e073381bb00df207280282040382ba6885e02410217c2b9689ce4274a1285112e04d002bc82f590bfc1646123488eb0250a4d01173605460933840b0820421780918048204e72128509a0052c0a80214390b8218f2193e95a3424d011681736148c0467a20a90dcc8dcf44770267c1b6c0dbb0820237ac0e240e36073701cf00dd806f902a48151814b4091a44e7248a00cc0923d138f1595023421b991b9e8db606dd81b680dd20ddb0376020a9121e04a14475091a8ac4236d81bac158b048d2243d0dd486dc06db81bb8ac34107811d6148c105506da06ed820a9089012860bb08c9f4ab3a18c40c640c67065d855b429be8dbb06e78377808d088cf422d012850890094f0296020a90a1c86da46db0706824201160137e08cf451b252343734327d2a7485240292814980cb00cb70aab0233d0dcc8dcf46db036ec0e1014df4242026fc28c4116029be8dbb06e7811a12a8886dc0a9fa12300892082a436d236d80e0c0e66050d2143909a018f21b6e0e0e0415220f8083c286a0e120e6b028c2146909c0323e29e684840a968116008ca86e646e7a36d81b760ddb03760246911d6549a08b015202a550bfe146d08cf4373236d81bb6105a268109c602b6043186ef037a823581286129e091a4376236ec1b9e233e08d086e646e721ba11b6c06dc06df01b681bb60de7073701bc80e1c07280415240382a0e04a1429b0241899ec327d11d4150044ab01704152c8a6e0cc10c9f44aba2ead14bc469a134e0abb108d12a5192f0a9644aba29b80b82198212348906094314df46dd8373c1bbc08cf423421168112c12860a582a5a116c3cfe1aee8cfe1ad513c418b50bdf436221b150cf80cfb036a03668939c17610c4a0dba037601be41c1e072e04152267c11dc04ea4914027391234860e4515817c450f4327d16de05b803e481eb90ba8916c209f0dbb06e784688248a25d8097212661ede0fa643b322cb88704413d1b760dde072781ce00942900e05cd85d682ec252b0293e8bcf03ac81e080fb887b043f0a4eb8a4c4327d16de05b9075503bec0f9207da43d723ef90b0a8b67038ca36ec827c52642922147643c283eed29043f1a0fa051ba0bb08bcf02f401f710f6087e14243147f83ae03a9d28aa1d261bac8db60e1106da46dd236d81b7606e6205f1049048fa27391bac899f220707b2424304eb827304d760bb0898e076f01e291e4c879405b3841244e7451b828d888da046d81df1172c0b670854848e87aba51547c7c327d28ae945b4a16840380cc08b7f05b383d6d14b40cd749b3839d909428db6029b024189a04327d275a942d05bf866083eca3d6916ce0b960243042a448fc100126fc13e6175e8c9e460f81840315431b82cf426584e5c36ec0df20e5628850c5a46cda33f80da4492224502f5a1ffe0c9b4368219f00d7006bc06bf016610b942d3a159e2f5a235e316a09d49228060d8bd686df072882e0120085550b2f84df813404e7415c8597c39b90e708db606dd81b981b7404684225082a860d0bd682e604a185cd05d6864fa14d814dc04a1433021bc10dc01cea1b6c39ba109e206a193c864e436821b450cf80cfb036a036bc199632ae0e0c8e0e46db01b701bb60e6e070d042c09a1412450da886d6433e01a041aac0d2a27ed12a20c9d040045d7a327910348cf74941a19f0183e06100366062a824ca29982a2c4d4464f43478943c1001223a206a0db48dba46db036ec0e4c0738214712ff19570c9e4655a19191b548cfb1b3f06d04369219f019fc06d406cd92c7832722f7d0da28cfb0d8b06811b3d08cf49b40e3685cd8bab8248a4ac424cc2cac185c0ae748d70c5a867d86b4856b8b5a84f7227bd0c4022ae193c8c3f087aa449c655c1a800d8010f509f3067c0d9906d046d3a19f00d020d26034913b9833e0349894bc4a5025421297122f0baf42f702f680c9c921118b50c9b45fda1b410cf8363a133e211a0a6c4e2e22b48dbb06dd020a908940468437321ba11b6c0dbe073701ca08ac44e6919f606d124910dbb212f08cf42342116895b41b149c44285c51b4225c0894134e429b012851bb68dde46db036ec0dcc0dba0467a116041541268121c4d3a1554206a18dc2f7e08008baf42b2021580bc089164360219f068f41b40924410a04f7c2ebd0d1006a003600178121ea04f944f7a13680bf808ab464da4844959c27590da0867c1a7d0d3e13ad04a142280376d119e8db60dcd0c9f46eda1bc11b6c06e0073b01ce8201c066045bf8cd7823421b991b9c8db6036e0376c0e3004a142e0058883310331c2ce445dc6e7433282ce418a92422193a26808db60373011a1119e844a022d011600942882a46ef236ec6dd4403854b4198830c4376c1bce04a145cd811684b7c30ac99b4124509f089ef425808ab8226011a114ae099b08850dce83388cab864f233dd0cfc867c067f01b40261a8dab25170baf464f218b81e0c064e494321b410cf833de175e931642fc8326d0da08da7433e01a041a4c069226291294095084a5c48b432ad18f619c612be151608e0081a447b049985d7a1b300da0062a42fc8c9b85d7a327925fc062a42fc830e819368cab4368219f036a432790d988d9b433e033f80da806d20655a31ec64dc206908f808df09330c9e467ba19f90cf80cfe036601b401b56062a464da3368655c32ad0d021b5a0800849145d7a17810d8086c246c3a19f019fc0681068f01a500d001297094302459122e8470095204998373237391b6c06dc06fb837f88a4c14a42664299c187e4b16256608ab23030baf493a8c9e85d7a13e50d4086a1433e033ec0d9806d00360818a90c9c85ec0bc1058e0b0d044c03730468844b84a1830704ea831f12a283100165031642ebd193c8d26434a234a90cf80cfe034081b300da006c2036b1277863705e0847b011c440d431ac655c32791a3c86904349219f019fc0681036a0366c1b4e4a32092284ba025c0499864f234991a54867c034081b300da006d603152326d0c9c8c7b03310cab823809178200210d010de206a175e8c9e467ba19f90d00867c067f01a040d9806d006d58361c0c9c85e042f6031a80c548c3f19570c6a19570cfe0d8505d8489021888907419f019fc06c0036a0366c888c17610ad8043143010b2682ec217d0923c10010864086b10350691467f86b183e883ae81fbc079c03e103f6c0f0c07d843b62488c3d442ebd0b600ae746af21ac50cf80cff0360036980bc08c6e0c9d0beb19af05d8454b24901188c0b26430209ff864fa48f40a5c1982188e0b264675a217c0b522b6a139c89da13f50c16244707d1075d03f780f3807c207ed81e18243a1ea20cf80cf710350c6b19970605026884ea82ec213a90c00273a0a0005020ec30b2e243b0c9f45bf819a82c441b002f0426ec4e74432021ae10e0468b21a310cf80681036001b501b3c44460cf81b0214ce32ae23501b4a18fe178218d6193a180c33ae0aa8178212ee0439059708c6890206d1833e06d08368219f06a74366919f635da17fc28de156c0acf15d506e848c6236f816fe0728175d11e742e004569175c8dbb072721ca11b7406ec036e036f80de406e804aba23a810548465442d091f86dd83778250c476c215205d6448fa1c990e508db606df0376c0dd004a144b38465864fa474009428ddb4378236d80dc00726039d02eb916fe469a096c096a0232a247d1b9e8dbb0dd90c9f436d236e91b6c0dbb039301ce022d6456a193e8ddb4378236d80dc0070c039301ce8152c8bae42eb22dfc8bac25b822e88a9645bf83879175c86e00e530ae646cda33f835842e6c4b7c1781185c316a08b4233e19fc366e212a12861734198208981f1a08981f7a193e8dde070d8393c0e70115a4250a175912dc05ce054b23358330411303ee411a10dcc86e846db036f81bb6072822d10dbb070d8a9688bf8a96864fa1b990dd08db606df0376c1cdc07280250a19810b9c175a13ac13e61b76373e0a7019820bb08a9e02a801f190b800bae48998586836e0718854b233a83304327d0b9c096e033022a591cdc8db60e190dbb1c370dbb1c9f05d645bf8173833041285096c175a0e4c87284394a36d81b7c06e006ed81ba01c3c04a14467225ac54b4393c0e70100e175d05d8464fa3098185407a643d8226ec13360a5705358279d13f686fe46db0701827609df82ec226380e8c0ede078d01e5020e689ce46dd86f986dd9040820021245103484994214812e44634100110ae08560a2309d620830aa615fd11050e310491464f232ad0da886d6433e01a041b1e0d2a030c2111824cc1b0919fc36ae0a94100e42ea239b91b6c1c9a17340622164d06610cc10baf464f233dd222a435e175e8c9e4693243210cf80c1f03081055853389ef88501101820024014248c33f833f4100110ce426215ec2bbe13ce86dc1bfd0e4f46dd908184d509ca836e0e4e836e0e0e86db01b6841542ebd193c90fb4308043d5214432ae175e8c9e462b218b1183e0cef19570baf464f2184085c42ebd193c8c5b075b03c1c0f340f7f03f60432021ae10e0468b21a310cf80681036001b501b3c42f60800849148660206908a408670463242b412ec1266175e8c9e467ba19f90d00867c067f01a040d980dab06c390bd8248a21b8215610ad09330baf464f234990d288d2a433e033f80d0206cc036101b5821400cab4677842880c58861e0bc1049147ff83ddc24cc1759175c8b9b02e004a1825f01300250c376c250c12e4114e231a12ec0444118f0dd64376236d81b760e6e0727840382eb433bc0c2c316a19dc0c3f0c59091f42482121411de20aa10dc0aab15cf086e10350dcf082b046886db0ddb840d2361d0d021a020cf806d0193705d84270818001054842009d50c2e15f704a9175d0c1a09d30db606dd81b680dd8082a4242891f837601be420f88490421009ce86dd01bb010548484123f0dcf06ef0393c8374413d1b760dcf06ef0393c0e70100e02342233d0bac8bae425b012a8250c295c1336104046dd837781bf40dff070d81ce009d8100e04efa2a59112c05360943082a46eb236d836d4225c81841b3062b42f984e7428f8182e272e0a52051c0a8b0dba03760247d092084840477082a86f7a1be91b6c0dbe06ed8376809428906123f050013dd05d846dd01be40e080e0f072b0273909d4860005eb217c4143e8a1b447701411137e20aa1b9e0dde0467a1168250c1761133e04d005eb21ca91cac8e5746db036ec0dc006e606ef036fc119e84a14457082a864fa37781bcc0e1b039c04038152c8a6f029c012850cc088960475817044abc401064fc119113ec277e1b7407040707820a90a0808ee1435100210350679033d0660833f233f80d281266

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21733 25828 == pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21733 25828 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.bitC 63 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 7 (by decide)), (sz.holeEC 11 (by decide))⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 21 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 2 (by decide)), (sz.scPropC 13 2 (by decide))⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩, ⟨(sz.scIncC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b86 : f 86 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 85, 90, 113, 131, 136, 153, 155, 169, 173, 176, 181, 184, 193, 207, 208, 248] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 77 ||| neg 84 ||| neg 86 ||| pos 88 ||| neg 90 ||| pos 92 ||| neg 96 ||| neg 103 ||| pos 104 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b42 b45 b56 b65 b68 b76 b77 b84 b86 b88 b90 b92 b96 b103 b104 b124

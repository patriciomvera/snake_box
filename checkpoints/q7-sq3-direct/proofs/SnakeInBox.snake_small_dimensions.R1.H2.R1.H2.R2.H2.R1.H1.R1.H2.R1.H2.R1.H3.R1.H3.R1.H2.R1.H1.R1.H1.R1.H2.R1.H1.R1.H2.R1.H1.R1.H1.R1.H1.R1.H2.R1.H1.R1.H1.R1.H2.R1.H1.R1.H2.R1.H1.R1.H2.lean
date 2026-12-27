import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112710479093893) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 96217938911367)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697059469)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 29139004465157)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))))) (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 48932092846103))))) (.fork (.fork (.fork (leaf 48932092846101) (leaf 48930482233353)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550660251) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005875298439)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 31338833174537)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 92919941079177) (.fork (leaf 101716168335497) (leaf 101716168319113))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 103915460059277) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 25841409253391)) (.fork (leaf 34637770743823) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))) (.fork (leaf 64324987412517) (.fork (leaf 64325255864341) (leaf 64324987297813)))))) (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460773))) (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 106115288719529) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115941660810297348)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 40136939708425))) (.fork (leaf 48933166964745) (.fork (leaf 57730333745221) (leaf 48933166948361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 48933703852041)) (.fork (leaf 57729796874249) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))))) (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232104534087) (leaf 43435743043599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 48934106488855))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 135804116164759)))) (.fork (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 48934106505241)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509781) (leaf 136903762043093)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 144474900589715786290544798) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 141302345474257)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 149311710749391465442033838) (.fork (leaf 1974385) (leaf 70926084186217))) (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4342047)))) (.fork (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))) (.fork (.fork (.fork (leaf 4358527) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4506023))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522487) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14362435670) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 123157516910646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1001bac08816026001e601e6e07a107a321e96d15c1245baae8462049781d380ed80efa477f01e0ae1dd753514bc0eaf077303e581f2e8f9b07cf81f40a5603e9ab99485c02e51975215da21d8aba8a8efb42e40785aea123fac0a0b6a3eba7c8fb647dd81f82e1dd7330ba74863c2e1d87faae6c01fe01fec076103e601f68138c5d3007e5217287fbc15f01fee8a5b0284928ac1ebc85042ccca186425e086c246c32361d0d8a8d0e034401a280d180d2706cb81ae81a5c0d6b06d30345c25525d0e425f0c1051e3e8de66a01036e881803dfe0cc2dcf54218821fc287a8f1f436ca1b7122d65402218281b681b740f7f43dc238a80e820e8e15ec96710157e8a770338232ac0c94197ab9b60fdf45c703c7d22d6540208b403dfd860a0caf20602fe140f708dba1fb9837981d1c2bd9032f36710157e8a76028b028a8127e84815fa954031b9c816969f15714cb9aa87d2b8775cd242be01722e6741414b4908fcf42e60fff87ff94e8ad2441fe50b901ffa0bd286616e1d172c10bf005f902fd0337819be0eca03c001f701ff407f96e0f81e4512fc5cb603f321102bd2415f02b5005092c1ea2d1c0a0b20aab948877c03d101f600fe887f62d47b707c140e0f1e44bf8296aaff572890f534ae20802dc8e420a024dc09380eeb077da3c181e0e5c1f076b225f8b9260eef6bbed59083c2a56a00d0a5a4b4503d2a8ae3481fe81fec076203e601f681f6c5c1f078fa12f81fee852e043f81424a1ec5c7642ac02ad8a1f83dc842482247d1b741af7a9fb04014e702743c38a20dba02482247d0dd240692a772259808f842945005040144bf97169104c088e044783b381d9e5c5b424301da50a1215a80342d6cbae148e9fae2a215800f8c0fba07df81f82b64571491f7d70ee0cc2dc4a45330299c0f9c07d103e90dc86ccc5711db876863cb83705e94330b70ed0c780c7e063f81ff0aaf086852c0c8dde4b8523c9a0a0b692208008408044303a6c0ea20eae03ad03afc0ec28ec703b316921140e05040753b708090081d72b83e8eb6077581e700fb007da43ee03ef80a0b67f60af959fab824d2b82e0da296c3c2d55ac14b60fef03f103fddb8268f9e03e9543487fdd578828294ae0b8125c0b431201d901dff6efab3328619b8110febb51f04016dfea1050119604660467024dc09380efb43c003c1ed8356fe50ff287fe4342dbd18330b6f4db7a28cff02af01a141a0e068207fb01d880f980fb6033821d151d1c8e8f436d036e80dbc06fe036e01cd0b7aa857c0978230e80d848d87468701a2894560d5b069703d7922d63dbab5b5559b55e10fca87fba1da6ccc41005b7308b472de121050119604660467024dc0938093a077da3bfc0f000f07b6115b9e2d4796eed0ec807ce03fe167ec3fc566650c320c6e2dda224ec0ec48ecfab035ba007fb01f301f6c5ad242be04bc11874058203612361d0d8a8d0e034501a301a4e0d5b06970345c22d76baeb49085a5b51705e94330a17e419bc0eca02d2d83c82f4a1985b6b885f903120337819be0eca03c001fe5b2a45999430c96e1522d68d2e43450361c25e160f2ae9c07e64978230dc0d848d8646c3a1b151a1c0688034501a301a4e0d5b0367036a81a6c0d2e06d30345c22d05b6d42d4096503f6425fc0a12282f0330232fd0c845b5e281d81fc5195e07c0432514b880f74cadc0fd90529032507ba82f4a1985b51e5b1245fb031f818fe0640033703b3c1e0e07fc05f383fd935d2d3492ccca1d050e848e87430c81b681b6e06de036c81bc41cac0719039481c0020dc5b3a42be0ad16ac8410051f9e92f0430d01b091b0c8d87436221b151a1c06880345034580d1805090a1e8349c0d640d97035d035e80da00d2e06bb8345c5eeab5200276245a01fb6b5ab26e903f990b608b6645d502f18107e093f5ded05be8200b6c11082808cb023302338126e049c077da3bfcb33286192d41959f8777d6b440ff0076203e603ed8b33286192d69215f025e08c3a03612361d0d8a8d0e034501a301a4e0d5b0697036981a2e116b0954845a00a124a2b07af36b64a0760fdf5357adf211b7407414743a3a380db406de1bc3839980e00143d6eb90529052781ee11efeb20e0a1e8fdcd9a7559f87e541005b490882604470223c127607642b88a1864adee857c0978218680d848d8646c3a1b110d8ad581468701a200d140d16034614a910b500d2706ad81ac81b2e06ba06bd01b401a5c0da606bb8345c12fe075e48b584aa422d04dd2075f2e3e0b5145aa0429481928755419854d5eb7c84325032381b740741475523a381d3406da2a38019c11c6c075442ef06e79c5ac1d800ef807f447f75a48abc20fcf872b2395d0db40db703a08399c0e8c9d320af8061a097821e150d848d8646c3a1b110d8a8685052d834380d10068a068b01a301a4e06b206cb81ae81af406d00697036981aee0d1709549692d22d0116b02e416981168e097f0284da5984bf81424b4b2b8e402d403bd99ba41de6b49c8529052783b790ee0da3717d4236e80e2c0e8e2905d2aca81d83bd9567b55d21dac897e05cdd2058330b68bd0b9c0b9e03ec83fbd0d0a0a5b02e4168e11cbc8730436d036e80db20e66a179097f179705e9472f21cc10db40dba073303a1878c6ccfe0800da2a440b03cdcaf0b5e960bd0da1a45ef031e818f6063e076581e040fa20fbf07ff21a1414b6097f028481722862c10010922d9fd420401110088a0eae03ad03b18080859996d0501d710ed085cc02d4d58182be0186825e08c3a03b4236190d100a5b069f01a9812fe0509243cd03dacfd21f38a5603fee0cc2d9d445330299c0ee407c503e3166650c3259d86ceca4bc11f4e86c246c3a1b1514b60685068701a280d180d2706970345c22d6116804bf8dc850a1205c0055fb4f987f0a3deeae643e3e1e2c897e07d3a1a156ec567090af859c32ccd1666525e08d87434503698255259c8695807e2a958155e112fe05c0a82d59b50cc352b00f0959bd477721e110d0a05cca57359ba47d535df83f155cc40fa8545a42e001722b8942a380ce08c8f2cd3a10e4287a86d9436d01bf80e82065e451f832b8625613a60bd2bf73032f228fc195c0a3e02900275d0dfc86da03870399824b4bb22a5601f86b32f664e1f4f509e08028411024f01d4ab9841005b1aa8cff0340015480aa812a94368a1b491b4c8da7436a234380d10068a068b01a301a4e06b206cb81ae80d82068906c381ad81a5e595f420a0127012740eda077da1e001e0e078544bf965ad0b8005cc190fd73aacb495a48777c15f0643e8509052d94aa10b820ef653f8236e871c955d2b1f4857c20db8c87d0b80593744bf96548b29a078403b403e9c1fdf509e0cc28cde066f83b1c1dfd4d26b296ad606a5b06616ca29650919b6066e03c15349877501f180fb34c0eb27e8772077bd14a8330b64e8a60685ce05cf58768330a299814cedc860ff20ff603b083be80f980fb603fa03fddb23c8aaf02ad0157015763041425f0c1840de28de6478fa1b681b7405c103a081cd04e983f7eb2360f1f4297568582e0845a01fbe8a5b0248a19850a1205a513f82e4681b740fd646f301bd81d1c0e961bc3850f40c728c562c7da2aacb1f806704de482a38127e8f7f4250011400bb111ba191cf25e7bd4b75eb1ec0fb607e535a1c7fbc25fcb1e28f3703d081e96bd2d63a11d5c075a075f83b1c0ecc076843ae21731a01c17a5b1c485f9077f01f99ad1a1ffab1ba58df45c7d73aab44a1f82b9dc1dc81dd40ef703c101e111ddc85cc02d4b7908200363190812046203b903ba81dee0efa477f01e08b19258931ddd057c190fb5e9c3c241005b1488414046581198119e049c049d03b681df687800783825fcad7a857c181ba1e150b8006852c5803b590a5d48160b820ef66c562296dc72417a5aae88dba039501cb00e680e86052db7bb82f4a1985b10a85f802fc818a00c540cde066f83b1c0f4a0be605f581fe512fe589203f3216a6c35c15f0606e87fe42e00296c0a12586b45a3816a00fd8975e083e0420ab3641985b07685ce05cf01e840fb207f447f7025fcb0d8857c181ba3fbd0b80068505e5a39790e6086da06dd01b641ccc0dff07430296dbd9d5d0c3f256198b0c48ed703cc81e96c1541001101c0eae0763d82aac2f23ba80f8c0fbbb05557fb2c2da3bfabfd41985b076d77c466f81fe50ffc897f0342960f10a120a5b2c1ea17040fe2d2e203f6216982ebc107c0841159ed287a86d9436e21b681b740e5e06f302f3d25162f3a5bbc1e46ae9c1f9aafe057fa295c01985b0548a66053381e640f8a07c603e621f481f4ed77c44bf81a140b80b75eb04e0ff603b0d7db84bf960850ac00f3703f015fcc3f15605d0f500fbe07ffb5df10d0a05c01a842296caeda50f60800d80d4407810200ed0b52d6bbe21a140b8037905ac105e86c01a17c00fc28685295ca1700173605cc16b28f17abff91e44ae42544da84f057c2bfe35e2c7ab55ced0b815df208008409020501dc81df4878203c235df10d0a05c0a573040045a38d4b4afce840903b601dc81df485a9af5b52b82bef21e640f8a07c603e621f48aef885c0ad9557dc44bfd7d587fb03d180fb40fb6286f35df10af95e1a080085e842d4816a08f2257c72bbe215800ac20562056303ef80fc28685a3cb05c02be1a3ef8a89a1f86a84e86852b6395ee4af5c85e94330a31f818fe52bf1e4d57ae47e7a3f6d0b821082083e0142414b655fc564fb4510a1ed451aa2c4100108140eea03c101e11ae38868502e0514aab9a0f3a8330b5e7d0cc28cda2bcc8ff6abcda33780ff28b9aad39578805cb5590abca22e68af1e57922bc65590878f01e32b99c12781d3e8b9aab210eb703bb01f82bc543fbabc4415f2b475515517341e320ef8569f0fe905c0acfd057c836f05e9434281730aefc8bf62bad1ae9aba256a882210ed6abb6215f0aedc5777581b8efbabbaac0dc77d54ae0606e07f907fb01f301f6c07f4a1bd30370ec3514435d305e94330b4ae0ae74d75845fb031f818fe0cda066d83c1c1fec8fff46230296c0d0a05cc032f3564178b01d060802d72f2ba9210501df68780ad79574f47db23eeeba2d5d050cc28cdf03fca1ff90d0a05cc052d825fc0a134bd20fc485cca8ab07f46b540fefab9e03ed80fe80ff742e5567e85c795156a3143f291f5407e603f203bbc1f9f5c8a08820b8fab2156c105c7d45a8765571183be01f640fe88feb07f703fbdae4eb21fad51303707d501f980fc80f3b2a2d21700ae3a8f9a181b8f8e8282d71b990f8eee990f83bb81f540f8f079d83f2c0eb82d5d095d541e87d3d41e8200a1048104c088604470223c1276074e075781d890ec80ece076795bfd0b80570042be303785c78eba828295be5168e05a5075d21106abe55bd0adec1d7aad263aea0ed285a8ab0310822b60215f0555c87694342825fcad9a916802e083af90cc2d581452d8e3e04fe0d2a446dd1138c2ebc06420647019281d1c06704755233bc0bbc0bcb42e8946f45a12c4480366233390d100c5a0537036ac67343a7d0a5cd69e10fea00a0cc2d4332a26d578875b81dd80f8c07d903f0151343f142e3ea2ad5ae9127407800777b59f90b981e160cc2d6916b57a337819be0eca03f32173012fe55910284d66dab55a12781d7485ccad2756a747f701f910b99518aad4455952a2c3567508823f3e0b8005cc07c7d69d878f22e6aa31425feb3ed5654ad2c879144bf01100ab23564aa8b0d59042200f26876781106ac441da41fde0fa7a84905ccacfd05cc2b44a12781d9559faab2a5597a693044102e5559b843f8142438a21cdd287b0c4947b9c2afe08835642643e05c8a84705e94330b569dabfe85f80314018a819bc0cdf05f302facacd807e66a13a1a1697a415f0555cd57843429594dac0085c102948293c0fe287ba43e0356850c940caf2b0721d09175408e6053b036dc1bd60719039484b6ce9841245ac00916b08b4017040fe2ad09538d87cc470a80d9743662366d1a1c0688068b01a840d4a0d4e06cf81b580d4806a906af1586413b407b06b1101f01a2a407ba428501928ac5c0cbe464d9450a401c1d050e848e86436d036dc1b74070a070d08f050a1808e6053b0518865781514137409ff4707a1c250db40dba03a0d03a8248acde80f80d1000657812650940560e432101928aa981eea0802b511065f224fd0e82848105df01b681bdc0e36072b0ee4d16fe840c15ed482a0f2355fc47f7a1a15412c17a50cc28c6a2acea15f0555cd5ab2abc21a149b988c7e063f819040bec0cd60d74adde40e828742474323a1d1e4c86da06db836e80dbc116b08b4017040db206f1038101c381cec0e1a039481c001fccad094f98831981b2e8d9b4687034580d4a0d9f036b03578ab6c34212adf81ec9963e07c268a903ddd35b409db11e0a2399a7c4124566f407c26880012650940093f42a301204523c1005152e0529052783ddd0f84cb1f03d92cdd409d0b4be0a49066145330299c0fa4dca20ff20ff603e601fd0a1bc857cab370529052781ee96f6e1f02a8c4d5901f9f07f907fb01fd0ab103f2a1fd60feea8c507cc47cf01f4aa3141425597c296ea1241985ab10866e076783c1c1fec85a904bfb508aa901560114bc0eaf077303e5da87b4f7214b75132aaf88ece0783150e83fd555d90ec80eff2a2487f883b481e12a13c14240a0b55c20cc2873007470cb9c88041005aace888e0447955a914b61da6117c86e946dd5534aa95155381df40efb07a301f300fb4552b46dd037981d1c3cbc07fbaaf64a8c68c460e288743caaa40f1f42d254ec9bb001241123eb7486e995462424e554b829b149b84bf81e150d0a0a5b02f4aafad26ce0dba039803a3822008bce4623049a5162e858c49a701d0513ae84ec436d030bc182eb43a0bd28dff038f01cd065d20b1742c62275d15b4cbaa0db9548a1d360eae03b0b1e80a87a2c7f1a96a18669a5c1c780e695182168e551d42d48efbaa8d816a47fbd54650b521d8aaa2e85a90f9905a903fc01fe80ec20efa07a303e5c0fb40a5b05a783f590a0a54ed078fa12f80a1250f62879153e50ab00ab6287e0f7210920891f46dd01b701bf40dff039a37428200a743c38a21ce042482247d1b7408df0374820a908f842a5127f04860330b51cc188c0509287b0c104a99254d215ec873811b7406e92a6da293c0a520f7f651607b88330b51d85a04d4c603dc2fdcc0cc08cbf46479e0a874723a3d7b740dba036f01cd0281ea0bf2a6307b882aa045ad489234aea91e8cff054d82a7c25529cdd0e87873810da286d246d32369d1b740d0e034401a281a2c06e906a381b281b2e06a606ab81a241a8c547616813529177e88a8e02a3024fd4ba60c8e0cc10f7f4828231ac080085e86a488205d11de549307af255590a900a8f04cb024fd4b683753717308aa04d789fa844b813284f35520557b28745474723a3d0db40dba036f01bf80db8073420728f48596303d7a39c08dba0374951d85a048a7e053582aa91abc8d1606cda447853502aac7ed2fa2a0a54546b12cad141831d23168199c8a86244d8aaa8954a1b451b4c8d0e03450365c1b0e130720a13c8d1fad545a6a2207e4997494d350b188ab719a4215b90a055161a8963e3ea8ac8685a84952b9a849040142f4a2b1c0ac807c603ec83ed912fecc9a0d0b4ae60d0b4aaea8885447a89107cea86d54346f35055c052d83e9e9ee419850b9c0b9e04bf816a4a860d4381795055c055d8cd62a1ac1f440fed50da1cbc98fe65d3097fa7b90abe58ef066145330299c12fedca2088205a902848f1691cbc8730436d036e80db34d361ffe07e203ff53de84bf83ffc0fc407fe03f422e3e9ee41fa112fe54164954a36990d140d870978303798ea24bc10a1206c246c32361d0d8a8d0e034401a280d180d2706cb81ae81a5c0d6b06d30345ca80085a6488f116b08b453e683f72dce40b5005a529f8210c410fe143d4793a1b7122d60dba218283a380f789002a7d32e40080114f9522d61168218281ef114ae3fc107c32293e27e43c9d0b8a0fe74573018e90b408c5b2b01097f29eda11059fb41fa1a744534929e0a27180a12143d443f81b711e4e8dba07470c83c200407ee6410a16980a4c33fd452b81ef17efa33c5483e0b5080b83454a138c050902d294e7820748dba036e01b881bbc0dff038e01cb00e6853a74293015448fe69002563e0b9001e4e87ee452794e011f0c861967c353a403f7311229afcb9002004b7b2140e05040283113607b354d240b5007ee622414d7d0a4c055104e3014248fe6900243a2a1d191d1c8e8f436d036dc1b7406de037001bf81c6e0e57036e01cd0a700861902762cf84417e5922080085e84baf042083e6244e3228a0cf1518ecbfcc06cba1b311e4e8d0e0344045a00b8234244527812201a3606a103640367c1a3406a41da20329c0be28ace1dd9a1615734a4a7a138c05091fbe841f0678a8c765a6d8366d8fe68d160ad42cff514ae0d5e08b58170466f444880f790401699405e98200b4cb02f4c10050bd28cff034004aa50da286d246d3234380d10068a03590365c0d7406c103448361ca60607fe07ff81f88a622097f2992a186425e007e84284816a40882103a46dd01b701bfe071e039a32f999e2b4c680fd085092410a56a10b82342448b4145707fbe1fba0b5205090220840e91b7406dc038f0efdc20a0d006168e097f028494c29a616bbf5677705a50fd105a503f4266791b7406dc038f0efdd9ddc17a5a5b285f802fc8296c12fe0509297a01f9925e052eb03c8a21fc2b4a8b47905504014623016a40882103346dd01b701bfe071e69fd057c08b40c0dd0b8207f1696e14b880fd885a6a2b92bee45d3836e8179e86dc0a1eadb085a3816a0a2b81fb20bd28661695ca2fd818fc0c7f04bf94afc1e4c8a5b028486ba55a1a074147e7a1b6825e01168036c8c87d287a05c11a842d480168e515c1fb7052e0d74a1d050db406d913653779852dd2ad875303b6c1e6c07a207a3a3d380f540f5743428296c0b90097fa3b1132f2201097f02848bb6282ac10051196046613f68ed6828294a691d5e0ee603cc03e1c1f3e097f052d81426439410018f2252924204022181d360ecb28a3875c8200217a1a3ec852602a901538a504856102b102b181d6c0774077583edc0fbc097f713351ff28a501005a468844803b203ae912fe05a803af311200a1228024218821fc1d3e8529052783aad7efa040042f42c87d89c610820baf0b4250b820d97436623af91a1c0688065789fc171f006a506b7836781b560cbe46dd01d050e12073c074701b68666e0e66039b01d5120ba524202f8aaac00c8a05855ddc82b3c9e588cce440ba307c1154405e0bd28661463502fec18ae0ace05fd21615137e057227d6a18610ba2424f0c6905e8691221894189c0eff05eb017b025ec897f06cba1b31a1b88d0e034404c710d48c4fa12fe38e42903348150a520a4f0200a16a0a28c8509046581198119c0ef643bca3b790ee085c117d42b4fd1b740619038b03a380cc0afb503a12bf111b6e0e1a5a4f0eefa287040168a3214241196046617ea8ed682f4231e818f6063e076701e041e0c097f0284d0c5a8f8a3b381e0c097f052dd1438200217a1a3c6856102b102b181d6c0774077583edc12fe05a807d5a296d5ddd477d0ec80eff28a38fcb84e31452812fe51d7077783ae814b60509a0ab040168bc211200b500509052d81d7950048431043f83a7d901231d462718b5082ebc107c02e083af94fe08dba038483a381d2c51b5434004aa50da286d2468701a201b2e06ba0360d15c8248b11205a129f3106cba1b311b368d0e0344034580d3406a10352835381b3e06d6034c81a901ade0d7f06d583578a32cb37a2880012650c5c51970667214e59c2cce088dbc12450cc289da03aa2bfd81d56d1520285145ed14fc0aab02a402aa90ce0ab5a433885f150bb40cce4e112598418ac199f51c082b38093284a5165d09fe44d38ca48a21c1005a28c88cb0233016a00a120a5b03bcabf5471c82802476b23bd9086205c1165924bc10d848d874362a91e11a1c068a0346012e01a4e0d2e068bc8748248a17a10c728c5702f8a2b9c747a858545dda2c7d5c0d11205a12c48846cda29fc6a068d16029b1428823101d381ddc897f052d81426518c883036cc142686e411d8e93d43f95a8405a41684a7cc42104142e06cba1b311b368d0e0344034580d4a0d9f036881b581b560d5e02848296ca2528abe112bb0418330a3118a1ec511107bfacde81ebcb73d46dd03a3857b21d0f19af01981197e8642064d8ce5114d422d21681224fd0a9004a03c290a3620602fe141b7406e907470af64a1a4339c07af3440020e284a0049fa1518157e8a6a7cff08ab02a1344087eb22d3de5f4376d1bbc86da06dd01d140e2cc13a0de8a25746df81d215ecd0301a1cc0dba02482247d0dd20de607470679011f42bd90d161d2f86eda377d0db406de036c839980e0032e967c30fca5ee10ff782f432085a0aa8bde05ef831e818f6063e076581e06862c17a50cc286d946df2669d0db40dbf0657032ac0e820e6b05fd271083384acb81f9cd0ba07ed216a0641ea0ef15eb036e81bfe0e866f6705a604e301001945607b160b781e4986da33c5430c89aa5945438e40e702743c39ba225703f9236e815cc06e9037c0381c1c1c0709038901c500e5c0730039e03a3809dc508b48b5a34ad0d2c8d2e468701a200d1406b206bd01a2416de9168023c04aa82c2541fd0b00489724c403dd909d889d74294929580f828a7f023cb1fd8248b419522d08d0f4344a1a200d140d7a0697016d916de85da05db811e41796849943e0a1280947ac09b244b8175093100abf429f251e94e8416110d648d67435a234380d140d160343034ac0d780d9a069502dbd4fa2091b42a924478200217a1a084503e42b0015840ac40ac603ac81dd00f380f8707db81414565c3fef03ea23ead0b4caeee09800798079b8acba3c8c141681cc1d448e6e3a9e0b8321d26f6c50e2080285e9643913731158e05640565817f00eb40eea07dd01038082005f405f71408d168e335646dd01c780b4a2c0a1f554e3219e2b3edd090c501803eb216a066accfbe06dd0b02c7d54163820f8108208b593ee90b82116807d7a5d788a2844e327df33fec1eb4cfef680393fb83df431a8195e4fcc46dd037380e780e9a022d2319c0a8c096a067f2b5aa7f881ef9195e4fcc46dd037980df00716039803a39de0428d8149f161a9fca905045278365d1b368d0e068b01b441abc12a966f5049143df232bc9f988dba06f301be00e600e8e1dce824fd91ae36f2425002ea827da116c42ed01265340c8d9742a1022ac0ce20d0e7047072a039603a1816fca7d8065f223a809023fe50325016c51ed484680294848a99ab236e80e54072c89e10faa52f8011052bec1e318cf8ce9967522163820f81082043f939189f583d6a9f3010022ebc44e327a413df514fe105046cba1b311b348d0e034401a281aac06c8036881aa40d8c06be095493e2a7cb415d09f0e205e0b8498a30573089cc1ed4c60c02c2a5049149c0a6e1ff1219ca76ec17099f0c8ace338f0897165d18a302e123da944e606500ce3a504928c60c5760b504004248a1ef98cfc0faf45730628c1ed4b91a08b627cc41b2e86cc468701a200d4a0d4e06bb01aa41ade146005ab13d5516d40b4642d0222ac11540499440ba14d8159e08d7044b01615105e051042a8881b50b2247f60800cf2c2796816152824c99f062d029b8102eb26c4417020bc0ce4289e1936065c2792b19f81f5e8ae62796016157234040048b627cc41b2e86cc468701a200d4a0d760352035bc16ac499f040ba1058105e4f2d080b141285431d128200217a1159c0acf02f8a205d09b328be0f7c8a7f2790232a89bd01986080084914330a3ebd15cc463522d4a256c277a04996755816159d668cef066793bf91b740dde039501241123e85b04234011c011d405d107b5214d8149c4edd42aa0def59aa289af2e71040046e501ba40e243dc855e0a29a80ba24ec6436d037dc09c44ed3045da2598123e86ee46db81ca416cc8468023803da9149c4edd42aa04aa59aa286d2420b01a20102e8d57671b0400538d845b12824b38d036623168102e868806b7b26c82250229913d604e846ff236dc0e520b664234135450aa8116c4fd3941286ed81bf80920891f4234011c011d4096607b5214f911768a4e0225027ac9aa284e842aa0269c4e3628ee0cc28cb7439f239f90db40db7039401d191fcc10010bd08ace0567817c5102e84da945f07d642d40c83d59e60dba08a90377810fe4e46048fab1a823053a540fac85a8043fce38883e0198510fe4e386271939189cdcc509233f13930197e8660673c0138813ae86fe46ffa1c010db40dba036f01cf80e8a073006ef819c1123e86741e3c8bcb86fba37e91bf686da06dd01b781bb60740048faf1e5c8a419851f5e8ae6231a937c1199e4e61065fa3a199c988dba0c60a2f195e0c124519360cab03df316a512b604996726019819caa870063cabcbd82f4213b113ae898f04d3928bc0be28c5705674e4583a0a3a1d0db406de06fb81c00efcc13e23d0c12450c84064a0603a3da91b1c8a4e029b070bd0d140946025201ae05974cd59269c34f706dd019811bed13da0c324e1519ab24d381b740df6038f01ca80e580e8602c4019811f5492f043612361d0d8a8d0e034501a301a4e0d2e068b819281ed4c4f66278045a022d70c160b5025f043eb21868186e12f04361236191b0e86c44362a34380d10068a068b01a301a4e0d5b03590365c0d9c0daa069b01ae81af406d00697036981aee0d170954937980f18887f26f5137c119de980e0cc2c51211fc019c10e8ab6c80e8d066162848ffa88b188fe60cc2916808b5937481f5ec509228908fe00ce08745436d01d04197e86604657819080c9407be47b530dd256e42b980b82156342c222ed8300c18ea080285e94330a31a8963684c4026281318131c075103b601e981036081f05f502fbc97ce8b4726a781e819b2286190274a1bf91bfc8dff43802d6910db40db706dd01b78174e05d405d50375c0de20dee038701d140e0c0711039c8377c1d0e0670449fa317c0cc0cb1d0de4a192816bc053e44f7222e8116e0490024236e999e2a16a00b520f3e479db138c20f810820573017041e1c84914330a21fc9a9c92e1437f237f91bfe8700436d036dc1b7406de037881c980e8a0719039481ba41bbe05ac02b8812418c6a23f80234024fd5782901f03382256c12cc1bc942e883cbd19de0499445da29a808944d5142aa111205a12941246cba1b3118b40d0e034401b201ade460c165d38275036907482da4d4c843f8d37c274419859a5c0f0e669e218649a824c240330232380ce0b77d0e8b066146678177819544d3b197f35ae678b0741474321d110db40dba06df839586de49c184378023ec0b7c8b5b5d4f048602d4819851e76cce546678177819544c2602d403cf989c610820baf0b50822d04cf0268b03cbd99e88a4f268321b680c94a3ae18d44b1d454701c391c3c8e1f436d036dc1b740e2a072f01d180df0073c074d0ef00deb431a8146c4cf4436d01bf80e0a07100715039780e700bcb462f82ea898dc8548027422afd11747cca1bae0e0f071b0395a5bfc1bc50de486da06db839780e820e37072b82f2d197c8b5a702f0661661403cbd149e4c4526342326c990e0670433881750191c0660430c816a01e7cc4e3084105d785a841168266521bc50db407180394015c665dd32a41e548a7f2658132ed0acc057142c2a1c6915ce399c46dd0315c56b4b868679305b053fca16e408d02b5a628ca36e809400dd6070d853ec23a41ca50e548db706dd0397c56b4c8d767930c6a264f1324d0e508729436d036dc1c1e0e7606ff0319a638415980ae28585438d22b9c73388dba062b8907d70d004a0385705b053fca16e416ec0b7702340ad698a328dba025001cb04fee24fe0e8a874643a421b681b6e0dbf037f039780e100e77037a131e90c3213a618d405a8079f2319889c610820baf0b50822d04c6e428021170970c3ca991ae0c7646cda34581abccdea0cc28c6a065fa32f90c32064a064701e590ce0874543a321d210b5006da06db836fc1e7c86fe072f01c201cee06f42271842082ebc2d420633045a009d0845c160703ca914d60a7f246b94328330a31a80e828742474321b681b6e0dba03788383c1c4c0e7603a281c180e72074a038b0ad690ce0abe045df0319819d60abf42a5216a00a008631445b84f68657930890c320cbf4743a8be8274c19850b500f3e48410b5088a28116825fa81e590a524c05065f232380ce0874543a321b681b6e0dea037f038780a488a464274223a81556120745d5022e9c59419850e828742474321b681b6e0dba038701d140e32072915ad214910ce0857102dd23f883250898c197c874143a123a190db40db706dd01d141bd60719039481d29c4b4cd591b740dd606ed0386c1c3e071a038e01ca80e580e86087521218963c0f3b65e62cce1149e0529030c83cbd0f2cb3c542e081e810c940caf6a3d066159d52cce10862061919e2a17040f40cb7825c41139c0ce08bcf4647039791cbeb51e436d036dc195e06f10707838981cec074a0797ad1b40b4a451425cfa13e0965609ff454785f15145e093f462b01e5909400a6b1351a15502552c51d96ad0491479532dd114fe109304ad845ac093292fe0537850c90d0012a94368a1b491b4e8d0e0344034581b2e06ba036081ada5b941985199e05de258e832a8179c8e5e436d0383c1cec0c6a057b02dfd120c896604b39be083a2adeb10db40baa2951093f42a524ef8248a2bd80b4a0639462b12da90bbc0caa966505e84330b139c0ce08bcf4647039791cbe86da06db81bc40e9414a3049fa18b80c58095b058d017c51776767e963e0f2f65a1ab024174e0bcf457b039791cbecb35036d036dc1cec074506f58d1b496560500445b4802879f215c40b4c0af6259a9139c179e8e5e436d0383c1cec07451a3692ca44ffc1245299205de065f22dfd0c9408ea048321e598ff0122a0cc295440ce106614555815200ce08c8e13fca28bc08d00474425045198657ad3386233338865582a38523528c495ce8b475a3d04914317018e91b2e86cc46cda34380d100d16069581a680d6206b9036881b580d3206a40358035bc1b560d5e257b22a580a700a6f066721265177422320455812c9168c88eb047705788200212450bd08aaa42a102a1867ce8499466722ff8089805d2080b2253d67f62cba565c075c077703f2c95bc8486043f905bd09f11fd21e3489c695b744dc67292d1e5ff78e3901f8c8fc765508b50864ae107c15838a98039c09cdd06dd01cf01d1c0e9a1c8d0124564dead0944ad8365d0d988d9b424ca34380d100d16035081b440d480dab06af0ca4d0bd286614635013e066f40f7e42a302afd14d40aaa4543033390ce20c5a03382cf9d19560bbf0321032f919fc90b242f90c67830c89f4c560e2a600e7027374912e0dba07b5a1ba40df00e07038481c500e5c073c0747014a4931009d742762269c94a80f5b652b03df908f20a7f25340c9bd12b64a72653e8911d1b2e91cf715504914244818b80c748d9746cda34381a2c0d2b06af0cf3c24cc17a10c5c063a65262365d17fc0d0e1c5ca3558183452fe08008a9f0954adef50da286d246d3219401a1c068803450e2e50d5006a603448dd3d13f488d6209f04014d0f4a3d8200acd7813762be404152dbc9083c04585005063a46cba1b311b348d9b468701a200d140d16069581b441b56069406af045ae51b41985813610b2055fa32fd0cc08cea25b30a4f023c8ce51122e8a6a66cd057c02d2ca0f8308b1e515acc1b267ee6fdf209f10dda0cc2943d421c81b651b6c86dc46df2c8380db40db706dd036fc0dfc0e2a03a081bf01c4e0e8e0735832fd0cc0b06a055fa33e80a948670433a1bcd8248a17a190542a6024ec218940c4c0c4e076301df8198c079064eca186439c0c87561b91225c1b7407b94747014a4931009d744d3927b522d0858003432ffbc1a1c0fd746b7035fa239d278c25ec8d9746cd234380d140686069581a5022d6a0161536055404fb21a950d4c8d0e03440349c1a1e0696500b4372678b489524a181da8932a89c60e702ac1c39ba0dba037481be01c0e0709038901c500e5c0730039e03a3866acc87364c78cf1515fe057e1ff783c6d89c649965c8d010010bd09f3122240b4251b2e86cc468701a200d4a0d760352035bc1afe06c605ab1267c50b2882f020b126880be2925e45432227862b8301d519ac9b20800b2b9421281090108e0b6a0e9624add0ba4d9aa85163c3e39c08dba07470cd5990e6c982497821b091b0ebfef068701a286e063c6e0dfc8700436d01b781ccc0e874eeb040042f42cf1521043fef078da5d7815cc107c227181615159c0acf02f8a205d0c1849634954a1b450da48d0e03440365c0d7406c91d1ea18e516d40b1f0308a213c2d0c100109229f3122240b425742e0d974366212651a1c06880250035d80d900d9e06d582d588c18078964a583339444eb0554214223b8330a19c418b405d215e0a19c1178c0cab530d09c60e702ac1c39ba0dba037481be01c0e0709038901c500e5c0730039e03a3866acb8e41ff79247910cc086a249024bc10d848d874362a34380d14068c06cb836981a2e12a908b42911c3bc4cf1586d647a6080085e8645a0cf150b82436b03f4ab50889c64514084105d7820f8489c646b8b4253cec0d9743662366d1a1c0688068b01a680d900d6f06bf81b181abc48d807b721928912e905d4310839991cd486da036f01c600e5007410727832f90b580c9b24750aac00be285854308a2b3d126c100118ae0ace02c2a15d0102e882b1cd2015c416cc85b051fc023980ba2093f45972432d14d46f260a53232e0bd08680034084aa567f406d14369234380d100d97035d0e8f553a41001092285e85684a7cc40d988688068d122ec556005f142c2a2b3c102eb9e65d0b9435820022b380b0a8574040ba265c11ace50a08008491430c84bc10d848d874362a34380d14068c06938365c1a5c0da6068b84aa4912e489f44630231c86d684a622d6489a122387e9a14587ae829b259282e090c14488e1eda0c943f730cc104004248a1110088a04041a96a30e80c3412f04e702ac1c39ba0d8646dd01a200dd206f8070381c240e240714039701cc00e780e8e069f01a9890ec89f744dba29fca5cd0a2c753d20107afcb235666ce3903c74124514be05300298814c80eac077103cd01f101f340494024b03328565c0f8e642aa10c490bc858202c0b3c5a41501e2922d08d17531121a30905286c502e0c82282d2810019054078a53e98ffbc54c007c854ddb20a50b820ae6154ea18640c3412f0641401b091b0c86c44362a34380d100d16034601ac81aae0d7a0368035dc1a2e058445ab02b3c102e847805b7a326c0ca48cbf451bacd7c135e1eb2090d0dde71c81f2a149e052907bd21ed17ef6064a0cc112f0678b47fa47ab83e980fc20f5603b401f881ff60ffe2409214100a0c0f66422090f683f451ff40fd0c80545a3816a00fdcc80a043f8f27a4042dc1c9784cf15684885c177592ca066ad09c689b13292093304914a132256909400468268305a915a2a46a19ab43d5c1ead1fde08d4509e8f5007e203f0c7f3a3c78f1a83b401e101ff60ffe07d301fa10b4a050523f283c9d6dfe861909782ee99df3c12188f7a47c9430c830e825e0c3cb03612361d1ecc8d0e03450356c1b2e0d2e08b58ee7c66ac8dba036e037fc0e6833e107c32293c14fe0aaa4537a59299e2a17046848bbbb0a680d0a82ebc108203f7245a05a8439187647055202aa04aa50da28da6468701a280d64068906c3845a025e033c542e08d0910b4a3b7a0a680d0a80fdcb918753b057c0200a17a56f348ac702b2097c094751e7c3c641639e3c417a18f1e8bdb02f701e981f7407fc07fdaaea88e6e3f2e16bcd6920c228c7648e806c882002205a3c4410018f0e8816026003cdc0f502baa20db8f3aa33c119bc8ee88b4719ab2c9a42514165b492e2562c1b740dde06ff81c788eea12e10abe882b055fc169599ed1db90ea2075a15d50271887b41d72080285e963aea1314098c0bef0970a37fd0e008dba036f0377c0920846e080f8907d0a91175a8e6c475703f10aea865a089c687b5040142f4a19858e7285640565810400fac85a80a7d0aefd29a0128a1a7b8596d24b8acf3088f9136d0ce08dba0230a11811bb4072c0228811604fb0153b4937048595d50cb41138d0d920b1c05052398827186e351796080285e945638159015960eea0207010408cf887e2631a916581f5e8ae6234b91bfd0aa40a9702a7111208e1c107c1684a365d0d988d0e034401a840d4809da2387a407c13741c3b09d1463b09230619061b84bc18c7406c246c3a34380d140d3a06a381a8813b446f003df229398d3d1b7d0c3212f043612361d1a1c068a06d5034b81b4c12a92377229a815564679480f826e84ebc1245446e45a162d4a33bc12b61bc60deaa33390932866042e8831680a72064219cd04914330a41f08d5c223722d0a1ef98b528ccf02a40256c08b01bc60deaa6f252b140abf424ca17441b7408bb4715238ad1bbc0dff022501b681b6e0490448fa383c0dc80468023802d7811d408a647b5232f9607e8536064d833dc134e37bd138d8b42527428a9a40db0a6a0555919e5203e09ba02742263c8d3c12a91684a365d0d988d0e034401a840d491a620da28da74687034581a8e0d4604ed404b8200217a1187410820baf1138c26d80585456702b3c0be2881744d711a18687889ca496e92a982a9014a05a128f6a46cba628d1a1c0c9b3e9d08ff0c4ec67a87d5297c1991423fcac6d19c83df417a50cc28bf605fb831f818fedde68cda8b47232fa15800f38aed666ac9c000b2da55e45d940dba02302376808b004855fe902f3d179c85de89cf460222eb027188bcac65642be10f690eb405058cab45aa6e3504014248a17a56e348ac702b202b2c1dd4041022cb0d7841f5e87d662d522b988890463143612361d1a1c068a06a3834b80d4409da231a916d22d4c3168199c8cef05db1141523fc11b81754049050c285b18248a4bc020f80c7648410365d0d988d9b468701a201a2c06a106bb01b200d480d6f06af0276816ac4605454d089cc199c8c5a23061183c0932895b023d116c53a588a760ce3a88247b541245094204a2165d040042f422b38159e05f14ce387d7040bc1245155485408b67040142f4a2a9c255286d146d32369d0da88d0e0345034580d180d4706c3835181a5e45be04ed027188bac45c422f2adc69158e05640565916586bc245e20fad07e215d5113603f4410050bd2c5b6423702ea8092086ee4e28a36dc158e0acb039485b18200a17a5098a04c6040f84b850dfc8700436d01b781bae06f107078377c13fcac514cbb01160242c12451dd4092604950aea86e4083260922875103ad0249c1256352d55d504bc1064c12458b62895b024ca11309b441005127ec5a946f32207c08200dba6e7b25f02969093f4378a1bc90db40db706ed81bb0090ab1468b34093f5ff281bc5377e86da039423f88330a2a3c37aab0612b7f06615ff51163047f006704655017784fb08e56436d1c14839421ca50db40db7037881bb8cbb515890a900caa02ef09f611cac8e57439621b681b6e0dba03a0838180df00709039e0dbc9197cc28644ad8192811d40f6a5c551159c88868d27628a23438154e06d14fdd0d2f483e21a30154e06d44fdd066162a20141420f8451422a98ff94127e86f1437a21b681b7e072803a4098102d84124512b60a8f022c02ef80932ab5a5112812d91b7408ea03950122908d0046a5053049a025002ea88a3887284394a1ca98a2486da06db836e81bae06f1072b01d141c560e5f037b01ce81d2c2b5a448302df93dbe2be0455faff1114fc089f04ad211a08a328aa71446a34381a4e0d97223929f5922ee34be0b62846802828124520f80499423b012291a4ea6d8424f07284394a1ca90db40db706dd01d140e842be456b50caa13ec232fd4418395a0e828e86436d036e80de207020707839d84fd2ad6a080084915be02246908ec08ef4f9d078c443f8497109d889de051709a68330a17041f5ea7d8227382f3d0b608e5e464712a58330a1750175437ac0ce106c246c3a34380d140d9706d304aa5684c29ba2494198529a0128a224143da4293015701574055602ac8296c14ae33fd4ad421e100ed00ffe07fd83fdd0f7885a5221d9113887a285c002e08d075896e8aa70954a1b451b4c8d0e03450365c1b0e12f020a1446d225922c1822d085052c7504004248a141488904488461b84bc115fc06c246c321b151a1c068803460349c1ab60d6e0367036a81a6c0d172249229b818b4102859ca215000ce404994597211a8112c4d6e0800849146672321c0a823394429b0126508ec0bba888d2d0948410849c3e620d9743662366d1a1c0688068b01a680d4206b106b501b580d4806c606af10fb81554862e2cd32b520b290491425002ea8113e38b309330d2b434b234b91a5e8d0e034401a280d1806b206cb81a440d7406c906d701a241b0e06d408b404bc00bd08c6f462d8315c199c85f14573832780b0aaab10de0011594774155022d68d2e43450361c25e0b2ce0da2a46e1b4d04b2422a09140245412456de4895b022c01265096c846a0475048a8218850f5139e09ce036ca36d90db886da06db836e80e0a0e5e0384037981c0e0505220c215502552c3d14368a36990b803424468701a2828988d9706c3822e808b812f004ff2276d63fc27be48e243d142e0017046848b20f0a2621fb91174045c04ff2276d13de8c56031d2365d0d988d9a46cda34380d10068a068b01a181a56069a0358835a80d7206c0036101b440dac06990363036781b56069406b38357825e043eb454b029b846f6333a092285e845552ef646728854002a0817c555600c874339012651776343d42c2a11a80b20253e86ec078403b403ff81ff60ff744bf816940a0b0f36643e92f04362a91d960150f2c86ee3c9e8752321f430c84bc10d848d874362a34380d14068c0693834b81b4c0d1708b584aa422d0430503de30ebc7f820f8645278df011234a7d107f3a2e1a1c0c156020048d061df803a39287ac1c20b8005c11a1230e0519fe0558055b040091a0c068403a2a1d191d1c8e8f43a421b681b6e0dba036f036fc1b9e06fe038281ce00e100e77036e01cd00e0806f40a1e84f556844306f5a368a1540c3234bc5a378293c7c34eeb064d23fda0a1e811812960045805e722f3d0bbcff960b92dcd286c8bcb581cb0a4f02948f6782e010db90b8243670fe137ad0f2105c121b387f282e00e4550b82077a5c7209fc11b74cd5a81ca8dba0374837980dec06f8070381c240e240714038b01c940e5c0730039d01cf01d1c0e9615ec90a2c0ff007fa03b083be885800f1f618e210c4287a86d946df21b681b7e0741073584174863a321f461b84bc10d848d874362a34380d14068c0693834e81a8e0d2e0351036981a2e116b04ed10c140f70c323055fa1514151e0f7f449fa293c09410b3a0cc28a6a053b819c10a0a32b5634f05c04d7f42e5455590bf10b80321f497821b091b0e86c5468701a280d180d2706cb834b81b4c0d1708b584aa422d04304453b01ee10a52a016127e93e5422c022ed85fa09db0282c29386353dc98e8784f5585d0093f422c10bd10c3205057bf7066159af01981197e8cea0338232ac19540cf7033e08f057c08276e18d4053c04edbdd88330a2afd0a8a0548054783dfd0ce0893f452781280859c85c00e8784f5548e825d30647017640cc08cee5fe2216647a9e22ee643e92f043612361d0d8a8d0e034501a301a4e0d2e068b841c522d6116848670661443f90a78157e8a7e02a281520151e0f7f4338224fd0ce204a02152a1700171c321f47efa4bc11b0c8d87434401a281b5c0d2e06d310728838c100538a23dc402482247d33ee84a83961040145cb871440920891f4254824fd08b0047c045da20ece97c24fd27ca845805a3818e918b60cce4677a853a0eba29a81556425e02e4428593f413e88330affbc66acc0eb05a3819c183e241ff430c8417562d40e664735a1e400f240f1b436d036fc0e820dbe0a1e89db813b605050317019858416849a053b025586de48788445da1768114e1029468701b442552dc9e0cc284862125226e8849c40eb1907019c1287a276e1fe48276c0a7c89ff4256033ec5e5c17000b88321f430cc1e4820021245846288c7023201df80f020405076fb08e90b80321f49783071d0d8491b92ff9066159ab303ac0ce0b91320ffa1de90c3205c1643f066142e40ffbc66acc0eb05a3819c183e241ff430c841750c42321f4733239a91cd685c1036d01b781b7e38e4037c81bf80e5007410727836f80fe407f002d6050f44edc09db0282842082ebc11682104014f94782864a6de104004200a29d8095804a91c0d816c5105485666f6906616078214f009581edf04ed82f2d197e8cfb03a0a14050db4045c036cb35f820021245110e0445076303b2c6a5a8ebb497821b091a1c0d470282936884dd1047c13ae86fe436d01b640e14276e1fe48b4ad142e08af022c12c98330a2afd0a900a8f0338224fd175c41c1430c8c87d0b80335660dc0bcb866724aa4193e73de25e08d864344034f81aae1344309341be4a1ea17220dec17220de4de1ce9342f2d3a1e1f3359af384e9c721f338200217a1098004c1026102618130e075003a903b5c1db40799079b81e841e8c87a403d283d3c0f500807020302f5c17b40f564342901990c320a5b0282819850a12097f02d29053d0aa40a9702a7105b80f28c16f03c32293c0a520f2e4795afe1481808dba06f303a381d2c4179055fa2a380a8c0670449fa19c4175c12e24a0c231596b44198514ee067044fb21a950d4c8d0e03440365c0da4fdb21737023681ca8dba0374837980df00e07038481c480e2c0730039e03a3882a68aab20ac81e191736406d065fb03ac3dbf03c2149e0529079723cad13742b3c7f930abf603e01514806a1e1a8186c0e546dd01ba41bcc06f8070381c240e240716039801cf01d1c413f03c322e6db9a41985090c4107454d02a7822d68d2b434b234380d100d4706ab90479287a86d9436d01d04824a0abf42a2815201e5c8670428e232381936197a1556410842e203cfd823e2d6a1e5d09ba823b31d58099143d421c81b651b6c8dbb436d036dc0dbc06fe0376038781c2e04e96085824fd08b02ff6582189db824d029d8120f01ba7fdf01320cc2c0fb079721514157e85c820758c8380ce0943d19af032ac65fd03a114d405c81ff781e7981d640f042500510d1a1c0d47809727d315300cd7c4edc33ff0cc10661453d819d9ad2c2afd0a900a8f81c706dc0a1eb73d8330a37980dec0716039701cc01d1c0e96049fa19c109400bae0a21a34381a4e0d470647033b918ac40ca05e5a19813e66b7870a1ea5d382e0017101e7e8479048ba11a08182256a0f2885c8817d044a09e306dc0a1eaffb9ff781e79812a0f2e59070fe14287a22570e70236e80dd206f8070381c240e28072e039e03a3881360abf45351028119560cbf43a0a3a1d0db406de073301c019f0c19850ce086712025a4960a0c42a380a8c093f510ca974c709c7cce14fe11f244fb234380d4c8d97034401b49b80c10050cc2a6b8443f836e84f0c22570e8781c500920891f4cd9901a410549a11423e0333dc08c1985173626b86036819811b740e8e1ee4215140a900f2e433822938191e3cae142ea0020e8286da036c850099af410054452847e27cf0505201d21a000d020a9b054f81548255286d14369234380d100d47036701a981aae06d0052d90145141c09f60f2940484218825fc8094c03b03cf218b827841e1917369fae12fe316a03c3300ec0f3cacb242e001704190e0f3f43288a98055c283167fd6ffbe12fe09c6052d816940b9100d2149e3cba0922bfec42848ffbc0f3cc0031659210c444ae1ce05311273741b7406f8039701cc01d1c3ff8200381e5123a4116c4a4921b3122e80d0e0344034ac0d4a222d46cf036ac13ee89f6462d0229c11560a9619f3aa009093286720322a112808d481b6282c8a6a16eba2a3cfa6c17041e7eab0713f82a98071f03fee06dd098890df00e8e156f2ef00282c862e07972153814de0c7748e8144382d42cb587152e3d838b4c5a83c3417016b641d150e9086da06df8376dfe9c19850ba80baa2409040059c68a1ec40bc16a057ac05090a1e8b98da15419851b9e86ea436d01b780e8a073165d106f432ed0e5e439821b681b7406f106ef197688012cf214da43a3a1bcc0e07038481c58249ab2260bd28c6a03020631830c84bc10d848d8646c3a34380d10068a06a38365c0d4c0da61fc28ee7c7f343fab07b32151460de8abf46dd029d89f2cfe7d254e8a77036d01b640de20e6603a28cf851bfc8db703a53f8f8330a4a9d0db40745195b063a8a1ea1b650db886da06dd01d241bcc0e8e1fc7a2aac7ed8efc20cc28abf42a302a38127e867045d7018e918ac0c9719dd0e2a438b21b681b7406d90733037fc287acf860c5c9a9e791232fe0bd287414743a1b680dbc0e6603800de7027641d051d0e86da036f039980e0020bf2b590cef06672316c31d4fad40bd0bef6427c027787e4a3f2942a1029fc150c0f7f5bc5236e81b94073c074703a687e888d0e06cb818e90bfc0c5b03170e2e5199c8fd6460d81b491b4e8b4f03440345808c086ba035b0229c843412450bd08661463501a181a5606b903688fc0409328cce5f2d819c418b60670431d232ac0d98868803520dd487172860c060d8319c168c85da19fd0aaa46ada34380d4afbe20800849142f422a6c255286d14369236990da88d0e034401a280d180d47035301a241b0e0d2f1f41236e81b940dce1f80827e90c1c05f15ba9211287cb608bb4f3b812651fac895b044b8bfd422d41001114e08aa0230222ed102e8b4f04ab020ac45342aa92840fafe1ebcb73d46dd037981c0e07160200217a17c383e2d07eb2276c0c5c3eca07bfafb4d255286d146d32369d1a1c068a068b0351c0d120d460aab2276817fe2c941c5ca205d1834060e0477b7bd9352234381a5606a11f6082aa91abc8d1606cd863a84dd0de9913ae84580457849340dfc86da0385253f8b34aad98352417a10c7485fe1c5ca183813f488a7031701181169e3f5a168e3eb24cceac888200a118108c2bea54378a37990db40dba037f01b70281e89d7420f158182302118512ac05a4049fa3f59115c3c8f5e4922278791a86da06db217180df206fe071d01d045a7c8db702762b48c1c6e101304d322bdc15ae162a7c760f5e5b9d0424c22d63e8246dd01ba5f40c1728e70437981d1c04914330af9650aa40a970527814a418ec8f7f43dc2365d14ec0a770687024fd0ce086a504ad833bc195604995df40f96c23fa898f027621bf90e0086da036f01b640e1c0e8719ba829191454197a0894044c3cf105ca0e878f939255286d146870365c0c72862e07eb22d3de45c198518ec94310a192365d14fe0a86068703dfd0da20cce4338819c119562d1443a0a3a1d0db406de6ebd373d46dd01ba41bcc0e07038481c581d1c3e3142aa24809f168276c609a05ca7c3704014330a14f014f4143c5bb3824fd63f28cf7067d818c808b008bb5194027a8105489bb37bd0b4f294504914330a743c6738335e07bfab4510cc08c9b0675019c119540cf707efa27fd4782847904d3812806f7a14310a1705e94555414050a0484b644f3826ec09d88484437f21b686ebc15f07b8486800954a1b450da48da646d3a34380d10068a068b0365c0d7406c106c381ad818d430b442e00170444ae1d0f0e70236e80dd20e07038481c9413bc09db02d28f75c1ebc93d55eb705aa82f424140163406394316017c515ce1d9f55dd0bbb8200a121810fe30b442e0277b822885aa86f301c581d1c3760609d26b85bc437b5990fa17007a760fd6452d8f6a57b742bd97b5b0745474723a3d0e9086da06dd01b781b7e0ddb037f01b700e6806f47a2d3d0e078fa170479b43f7e0b4a3d4a078fa17041fbebd9e455d8c1050de28de65eab8de79eae014246f123d8007af2424c22d609de0248a50c418ec8d9753f8250f444ae0d0e06dd01b440e2407141e6802aa914fc0a7f02a102a185bae8f7f424caf34c66749fc1287a1cdd112b836e80dec0e07038483a381d2c14a25eb18276c7adc2d025ea782a3c22eaa00a08028aab1eb4222dc113c285613fd04015401222bc10548adf611b04511eb02b24540141985157e8a8f02a43cc182af0af650e8a8e8e4747a1b681b7406de037f01b700e683d214849916b8200a22bc08b0082a5e5d093f8243012f87a882bd90284821fd83dc1d151d1c8748436d036e81b7e0ddb036e01bd1e92416380b4c142e052d8f44d0abc0abe15eca1d151d1c8e8f43a421b681b7406de06df8376c0dfc06dc039a01bd07a2c3d2353652274878fa45ac287a105d0ad62dcf45ff620bf07af23dfd0f708a7f053594329e8a0e26078fc9b29e444f418798c0fdf42e08f42478fc142410fe1c510e878895de44410050a12087f4ef705b41e812c1054fe2379a0a122d094f988365d0d988d9b468701a201a2c06a503600367c0da206d606b78357879ba3cdc4635045ac4fe08dba0374837980e4a0e8e02d50de1c287a13d50230a11811ebc844a04538cde868c8d10279b40f1f443fb73c8527814a41efe87b842848c838287a873a0ce221ce0250053e8248a29ac0a700a6f03dc233390932a1ce06778256dc08c3f291fbe84be190fa170478fc24fd0ce085d84d613cbb1fad34dd09210a5b1fef3ca2797105d802391dfa82848f2cd568c8dba06f3304195a3236e80dd23c945e47a36f90db40dbf037f038e81cd605e9597481631162e89d7456bb2ea855b81570792c86d946df21b681b7e0e3a07358cba415ac1632175e33ba589a8dba0374837980802846056349e7782302b538f3bcf20457b2f1da69e00c4678e713120cc104015bb00af38123e849043dc22939e3d41d151d1c86da06dd038e80db807345a111a8a1eff05bc196f3c68449f3c5686230296c69e005091e31238e91c7c8e3f436d01b781b7e0e66074381c04e244f1991576b19678c82c2258af055e58cb2bc0197f04015e12a1631162e86da02b601bf8584e20aa17948abe0bc906da036cabc29e2721dd80f8c04411bb7accf5157c128c58ef06615e11a299c0a680ee7079b024d80cd8097f1645814245a028aba15a3236e81b9c06e9039701cc03cee8460444f0f0bd0db40e3a05d382b581794858956790d3fc22d410050db20e661e12a20a965d20e3f442d036fc0e02275e0db20e66579b040142f4aefed098804c5076d8206c17d40ba7056b0110478268abe02ae02aec29a4b1de58988dba06eb037fc0cc28509027422ae814b40a5705e7a39791cbe86da06db81c801c8c0739058d8b8d931fa92910673811d08f5c110477f0897f59af097f58af2e400801330684bfac7d8330a6a380db82bc267c10661436ca1b710db40dba071503a3820044f8e18b6504a0802b35659e3836e81bbc0dfa06ff81cd060de2c5142482275d67c2dcfe090020aa08008491462b82b3818de86cc46cd21a200d140d6f06bf81a501ace058542ba0205d7736048a423b0126509400896049fa81b5177caea20a8a0abf49f6824fd08b0ee76775837341e4f06614338831680ce08ce642e89bfe82f42d37109d08bfb04d3817c555601846090c3b8047d303fec1ffc12f043612361d1a1c068a06cb83698255205a8122387ee85df01205dc84100109228419023482358093287bc44adbb8f849fab530177c474e6dd22f2e0cc28de6039803a381d2c36f2449fa177827da067043388325c2f8a8ba6062b0b2e9a968cf151f4c078407fd83ff8080085e842d401fb921042d420baf045a0723005091d91a1d150e8c8e8e436d036dc1b7406e0037f038dc1cae06dc039a050f472342d094f988365d0d988d9a468701a200d140d1b035081b080d900d1a0352035bc1afe06c6034a0ed100be28bfb062b82b3869b8858544c7815d0102eb9a472850400430602b9c0b0a8acf040bae4f5767008460294813a162561ef25a129f3106cba1b311b348d0e034401a281a3606a1035281b080d9006a4034a0e4f5152e0a4f07c3226e866ea3d9a0800840142f42ea750aa40a9702a70293c0a5204880a170b4253e620f8643de2365d0d988d0e034401a780d4a06c20368834681a7606a406cf036ac75a005f15558019140c18058542b302b3c102e84cc04230eb84287a082a44738ebc518b40b2702c902c7c199ca25340db3aec46dd01b882398844a13cd049146f301cc0742e04994250024fd177c0bcb55ad21744be6412451b6c86dc46db836e81c6e0e5706f30e85c15ec04994250024fd177c048115ad219645bfc10010bd085e94330a17a817f60ace02c2a15c80ae8081744db820ac734a3aa405fd226fc755e86d946db21b710db40db706dd01bf80e180e5e03a60379809d2b8530338229dd9e741005287a082a5a6e212080dfc86da06e301c380860947b21ef0e664735a1b681b7e06fe06df050f5a6e41001080285e85cb80e9a91ccc8e67439a239ad0db40db706dd036fc1b9e06fe072b837981b7c3a4d4a1e817a817f60c5705670d3710b0a898f02b9015d0102e882b1c34020a95a1286cc46cd21a200d140d1a06b7835fc0d8c06941cd201229107488ea02250e64c117694764c53040042f42e84d1b6c86dc46db836e81cae0de61d26a17a818ae0ace02c2a15c80ae808175ccf0e1a05a1286cc46cd21a200d140d6f06bf81b180d2839a4091505e85d1d21a000d0212a959fd01b450da48da6468701a200d140d97035d0361c0be28ae70ecfaa9d42c2c1001092285e84a170b4253e622ab006cba1b311b368585468701a201a2c0acf06ad01b080da20d9e06d583578102e85f15cf322438742e04995c550251c0c8a0aaa59ca029f873d433e767b9095b022a0dbc90bb47dfa0800849142f4250f47382081742ba01615159c39e65c8d050b85a129f3106cba1b311b368d0e0344034580d8406d10349035780be2b9f1024ca11b108a81f7e45dd012c4199c8a6e1555049142490251c128c11a70555247f518b40b1f0a09219e82d0410010bd0b9d4434004aa50da286d246d3234380d10068a069381ae80d820d870245217c511d6a98a080085e85684a7cc41b2e8d9a468701a280d8406c8034a017c50914884e0214023bc168c8611433c19a9820021008159e058542b902b9c73388bfb062b8e1a05a1286cc46cd21a200d140d1a06b7835fc0d8c06941cd20122911d43998472b21b680dfc34dc44c7b94282002106408d2083605972b428603c23a8121ce6620bd085f1555824d646c3c17a517f60c5705fd2e1a0092285e84a170b4252bc00d9743662366d1a1c0688068b034981b3e0d1a06b7836ac1abc397a024ca23dd112c083a459721808129cce52092286614249011d81f0c8ca7032d070ad16fe867124e10e5e472fa1cc10db40db706dd01b641c6c0e56073301b840e32072906ff850f472342d094f988365d0d988d9a468701a200d140d1b035081b080d900d1a0352035bc0d8c06941c9ea20ac159e0585555822fec18ae34dc42b88263c180e86421ca08225c41d4100108d0041909b48b678200210050bd085e9440ba21180ae8082a42c2a1598159c05f1430602fe915ec04d002742269c0c228c9b1c8f8122910ac8468045501150084489da08d3811299d44100111d4084e05bfa17685a344aa554ee1b46417837b11c3338549b9a076a847da2199c7c0e40d1ccc8e67439a21b681b6e0dba038c01ca00e820749071b8395c1bcc0e8e7099105d1bcc8142471e28745474721b681b7406fe03a081b71bd9c39790e6086da06dd039980e8a0e864e99378713a621d050e848e864743a1b681b6e0dba036f038980e220700718f27f046dd037380dd20de6037c0381c0e120714038b01cc00e74073c074703a581d34384f43a0a1d091d0e86da06db81b780db20df7072b039980e5207007161143d1bbd856b167c220bf1bbd0e2ec1796b6f242ea02ea80a7c6f26177c05de702305e842f8a30ed567e1b0a702e86324e8b047604ad211a02454198571568a66053383b9d6ebce289c44412451b2e8d9a468701a281a5606941c3884998200a19851196046604678e26d0bbcdbbe56b48caa0b7d05a857870a4f0294b88e8330a19c156b485d4053b82ef8127e88e6710505090a1e856b120ba33e1105f8f679c3e8ad69177c093f4284850f525bc10054ff2895a4ed0820f82b8c10050cc28ccf0655017781796b6f245d5015245ab68cfe420638708235048a82f4a1424287a1a07482e8cf846ef60c2b09c506394aab92a984e52272d2552b40b1c2881b450da48da6468701a200d140d3f069f0361c139689ca49870de0c26e4d0ada1e41778151c4526674412a9486537da70750cbf5bfa06608200a19857078067055ad232380ba82be455f0232f90c4205b902d8216c9165e04200ae30caa0cfc38009bfba41750c420c3e07332399d1cd686da06db836fc0e300728071b8395c1b7c05a80284850f45050e042129ea06d034c241608efc1ae41b3e06d1036b07df8194e0cce49548cf68200a1030137609a609d1040146550177816f485be442f0af69bb0893f8330a31a87000067055f90ad690ba80cbe45df0af810b72093f4318a16c1607a089f3c6f0caa02ef032f91796b6f245ad06e8116f4848015ed0cbf4330232a8195e04014330a14245050378713a6219c1287a0e664647833a80c8c0674036d02afd379a06f9037f0152913ae84ec53b7013f8134c841e11770401446581198119e049c040d020784e988e664733a1b681b6e07180394038dc1cae36ec1be2032fd0cc0865606552bf2861f016a00ae20af64fb506c54346091d5666c2a6c3a6c4aa64d5eb6ec05fd21959b9f432bc0c9432fa2804dcf245f21616287a050938910d3f468701b4425524fce6e683f2e0e8a8748436d036fc1cbc06f424130a0e04dd0bfd91c1e8708436d036dc0dfc0e67197489d784cf856e84ebc25fd92941bc51bcc86f4436d036e81b7e0741039a01d21360c84051b7406dc038f01cd0568a842e0db8cf820db892c4036ca36f90db40dbf4f25040042f4210a8135c0585460305f1836d01bf8274c41759af4cee82f4c3ffd0d0a0cbe43a0a1d110db40dbf036c81bc40de0a00e080285e94563815900fb20fbb03eb2cea47d541b651b7c86da06df81bf81cd6dd5a0a9493da097404bc127f0e660380013b167c220bf07bfa1ee114fe51160bd29d9a0a4984ec83070a3b82f4217f817fe279a0bd08bff05ff05148200a1631162e842031e90401471fab12d1b7e083f038084ec8200adcf4340e90495c670c2716fd0a0e593b37374eac905d83fd109682f42189858d4771c3ab223ac4d83372d475703b1c0ed095a803428acf9b8d419856e408a66053383e786e423e9e0bd086a1035c81b0813b41f7e69c106855baf36e5043f8cf206e003714429709f4c560e2b3346dd03a386df0a00e1ff605e8452d014246dfe9693461b818680b500fa607ff01fb90be286c246c3a34380d140d9706d304aa5223cdbf47ab429680a128d8e0a5c27d31583814244f0ca00e1bb686f0436d036fc1ccc07444eeb0de60398351f867b8cbe833822f18191c16ca0bd286480f1d0b6682ea02f1837928aab096d05e94330a18900c50062a077f01e941f360ffa05f302fac0cd00cd703ff21a140a5c35e003f8ad7840fd8887f14f78ace06d2c861902848daf90db28db6436d036dc1bb606fe03a0839f8123e89d7465fa148465bc10056d6a86da06ed81bf8123e849044eba10b882a410051b9606f1039f0accd1b740712038b0a00d1bbe86f0436f036fc0e00074402762275d197e8660465ba19281374147a04df028fc1176882a422d22afd1336049a0a7d10821b14a1744175436381b2321b680de2073e1599a24fd1b74095b038901c586ca0091f4284810010802849151e085d7815cc07b04849812656cec8acf1b322205d11be4e920b0a905042002365d0d988d0e034401a941ade366a040ba18b99364100111540425080b847fc08982cba08008566056782b38442688174321022a86caa1f3105a321685176c0b1f0efc14128954a1b451a1c0d5f06cb90899a71a23e812ce0966065b8628c0a1208bb455fa113829f410051bb60741048fa124111be0b5e0415232f908fc047c065ba24fd6a5439fa0db28db6436e21b681b6e0dba06ed81d041cfc0de6048fa1241127e8b5e047d15ab85e5a17686c4486d94e9321b683e74770e2ebc0ae602848a7a46bdc05855b0aa1b681bb6091f5401a7ce86b521bca08008491437883968566685e146dd0256c09341bd544b50372814d408bb42250424c0932b5f442aa04aa50da286d2468701a200d300d97035d018e50b40b2b902c88205d105c253e08009f31195c8205d105609de114d04004200a1598159e08174423020a911be049042d8a376d0b5886da0e4d0ba76b3505b4043f8d4191bb686ee46ef2377d0de086da06db836e80dbc0dbf0378837dc1cac0719039481cc00e0007441ae38d4980fd8b5ae555d0401430c832fd0cc08caf1a9301424206689d742762d6ac6b668baa05ad02f186586093f4271223ec10be2dee17968bbe02dc824fd08dc16c60b848d7b4bae06be8200a10842b8c36dc1cb6178610fe0509500527e9179706fe46ffa1c010db40dba036f01d140e600e8715f20bcb8330ad5f9173c0b9f02e801d800f4407d907f583fb80cd20bcb472fa1cc11b6e0dba072301ca40e720dde02d40d4a41fde852e1a95a12410c900b5f5c6d04015ab1a1048104c088e04478112412760eca0767816a0179e9100472fa1cc51b74076946db81b781d0c052e072301ce40dd40b3b445fa14216e2c19856a8a8f3603e303e780fa4066a02d402f3d1cbc8e5f439821b681b6e0dba039001c981c8c0729039c837780b58352907d3a14b86a568490432402d7c1636b8da0bd2b54242fd35269a99816a0641e8bcf55eb036e81cbc8e5f46ef01ca80db40db70378839180e72b6521ffe852e0adf23a191b74073037430ec60765a76195ed10fd86db86f282d409b293a202f3e0bd2866142fc8313c0c5205a85b5705a86a1112331797351a465f22ef8321c3a1a197c8741474321b681b7406f10398024fd17542f3e0bd286f146f321b681b740741039a032f80ffc2fea0a1235051fff197c3efb0685052daf7582d20b5084c508662494f05790bc3058c458ba275d09d8885f0210882a85d515d3874321d112b788dba06df81cc00de056a60bd286d946df2669d0db40dbf071d039ac41a6058c458ba2b5c0c2c2fea080286d90378a10d910485f1848fa1c010dbc377e22bab6160ab00ab6055d0157820048685068301a106790195c03a2a1d191d1c8e8f436d036dc1b7406de06e781bf80e0a07380384039dc0db8073403820d1ad69783c9e133c04821055049147d3017041ffc0ffb02d40a1540fdc908216a1050b85a129f3108b40365d0d988d9a46cda34380d10068a068b034980d4206a506a70367c0da206d6034c81a901b56069406af0d225152c348c07c32cf8568da346f07b321508150c049946672174818b4ce120a820cce462d166985552d1f166f40f66581d2ab7468da09db04ffa29ac14de09a7028514438248a3e1967c2b46d1a3783d99688088aa0455847a511ee04994234848a956e826e88acc17a518d4ceb229de2e40023021185114e044a1a318f279a2484918248a3e980b820ffe07fd81fb91eccad4208b6250b83e620d9743662366d1a1c0688068b01a940d800d9f036881b581ade0d5e19bd0d1010a840a86024ca3339177605d2062d02d1915f42cba09f88aaa44efb3828f989d9f82f42b4251b2e8d9a468701a280d3c06c203500cc1c139489cb5a05813710be28574056705859970116c8330a53405b602cb045e722eac93841fa10b823f9e0b5053be5a128d9a434501a81a0e4d0007b34272d1394b40b0200217a149380c764baf0365d64c80d0e034f01b0809b885f14215030182c2c10010bd0861004d7042082ebc0585420e081782d48296d910ccff83f74c7ec3f74192829f4296d925c296c14ac3e1a106c15a6199cab8d436921a20360c16a467e28dba074704009080c10050bd286dc038f01cd065d20b1742c622b6815b6af1209228a9602a102a180932ab42199d24b409d90dff039a0503d65d292d21bcc0716039803a38157e93ed0535024fd1554895b05df0151119dead6a0a6c2aaa0ba80c9705e5a1469177c47560bb4708a1574c5460db8aa73674f3336455d0157820048685068301a101d1c8dba036e33b882d207ee84cd81338f98410050bd2b3b2456381590643ecc9a675eb21f16452c268a1e8c87c67561fa20c24319a0b52afe629a4cd5a169cb0c60c5c13c60db2938348f2a1b680968770e0da28da6468701a281a7e068966930a0e0e702737466bc0dba168a2381c1d1cce3209228aaa42a00150409328cce42e91f4f8fbb840084dd0151429840cab06570276c49ec907e0ba4044c19b7094f8248a2a5814de0538024ca4bb43856a5934c510a7f0555229bc0a7024a74c5104004200a269c137c09fa4415222a917c412450924094704a30129008d22dc308d391fd8248a895c64dead0244ad829f823d81266141c07414743a1b680dbc0e660380303a86dd01b719a541c580e60110045e7219855672912c433f13f48330232fd0c920c8f25b32bc2568d0d87660f0401436e037fc0e3c07341389820a965d22d0f13ad0734074310668200a17a5158e056402c48faa89a704e985072ff6990f8ccc51e7685a9167b0f57999623ba81ddc85a90caf32218200a17a56450330b4563815904be00faa428481104947411000b12928e471d238ed0e3c8e3e455b814200db40db706dd01b780de20745037201ba40e60110046ef82f39092084aa256332e4455b8cb950b52cc0e459a17a20802adbe592e2cb08220810050bd2999e46dd01b701bfe071e039a0cba40b188b17597a21084182eaf120802b2f002752217c415417a565d2058c458ba13a90adc0c2f17f51c190bd30bcf45e7217509384296c3f44c95c0a0a3253553032da86cba36691a1c068a036101a80987ccb1d0d000681196aac9487c74cb20199c86d146870365d966c3d6d1f8c8a0f63f7324b168f22d1c0b5010501f8d32521f970509159703e381f96cad232f81f7d46eda1b680de20dee049fa2a3c08b00bbe60c504004423810985a3419c118b65f2e0922ad1e58b50895c168e05a8078d23f195a12ad4208410365d0d988d9a46cda34380d10068a068b034ac0d4206d10352035bc1b3c0dab034a0357864de895b024caca41650a09da0317029bcb32410011236891a4234811a84fa2081747b5a3f1d11de21ce1efd062e0248ac9f964d885d204a7046dca0941001092288174212022a8084a091748f824add094809470235025182340adc30c8b093f4250097e9347c100108300416165d06dc46dd0ace52258854827f50d9746cd234380d140686036101a8041a44c3e0bac059a044f0454858ce16260aa00552054b8c9440fd085a96443324b1924ac5a81e34852903250f6b82d481425367c3e381f962d1e45a3816a00a12316a07e323c695a128a4f02948365d1efc8f6b46870c8380da2143d17fda36e81d1c322f065f23a1d30c242ca0cc28c9b0657832ac1f8e86704e89303887df83f390b52322142ab015645bae3ffa0a1204415691057c18ea218f019960ecb076701e041e0c07a903e883efc0fec0ffa03fd225fc0a12c80a0b50b1320db286dc46df21b681b740dbf03a083a381cd6105d03302833c65fc141463fe86851ffd31f11ffd0c560c73091a55840a3a82d40af59638c1ba41bcc071611e0a24fd08b00a8f0fbd08bb852d8c5000f24b1e54218845a163ac868645a3816a01a1c2a761fb52a6018eb22d1c0b500fda4828210011b2e8d9a468701a280d0c0d670587ab25c9554b5a5311416a0a51417a162768624031281898189c0666076301d900efc0eff03d301f381f740fea03fe02f580bd807f844bf814146324131c18da210c462a8079048b421a191a1c0d9702d2863998d1214980aa4054e091c21b310d100d3b03520c6940f20852a0294813c1592813326346316a634306851ff731a01ff7087f6295040058b581e410b4a063946cba36691a1c068a0343034ac0d280d6708b5a6c7827c0c5a519fe0a9b02a9015501ff6b174052d8c5a80f2085c818c18142454c0988a168e05a8031ca3f5d1b2e86cc46cd234380d10068a098da35bc1afe069413d1091b82188c5ac0f209168484b2142414b60b4716b2a6228297014258a0448e11b2e86cc46cd234380d10068a0343034ac0d48069418aca10c422d007904284b15482848c4f862920790443f829686280314a480121d151d1c8748436d036e81b7eaace0b4a5ea60922916b048d2246d232e91fa4252025180b4c70fa090c087f50f30a9702a70b25098dcc0dc0ff20ff603b081d881df40efb07a383e5c0f980fb603fa014140a122f9018938ff78200a17a5133e099e587730b4052db123848fa7cbd67bcc3cd12dc0abe025f0c1051e3e86f146f32379d44ae86da06dd01b780dfc073417fd8b2742b58905d07bfa3d79417e0a7f052781ee114d6310248b421a19210493234687018d8a10cc3e8155492a94368a3438170e0d2713728fdf86ada1ab91a1c068a0343034ac0d28a01661bc858e02d28c3b5210411685ba70f1f5847233fc57b2975e16e9a45b11b2e8d0e06b502c682f508ae607efa2e38ee3c3f59596485a60841045a01e3e8c6a0baf0c2f519fe055815ecab42560a8074547472ab001b2e86da06dd03d791a1c06fe039201cd05ff606a51697a16a81efe89a70230229fca3dcaae8160e8ae607efa2e385baea2570f978b5bd15ec15640ab40ab6185103f59596485a60841045a01e3eaaba0baf02c1d15cc0fdf45c70895c38a29dc20b1c309042a9016942ebc2dd34841045b122d00d97478fa343860f68d6a05c702c681fbe8ae62f51306c424302e5d83dc31a80dd20721072381ce811768b1b022c024fd09580a7b0254816790c609f0a4268037f923cc108a08029d0f112b871443e5e091f449fa11f012cc082a444f280286dd01b701bfe073460750f1f569a304682f4a1985197e866046750833c0ce0b059568708fb096d074543a421b681b7e0e2a037a0c10455fc3218603c17a50be40c16027104e985752f0386e7a1ba90db406de03a2838b857b22afe0a520a4f07fba1ee11efeabd90926aff682d285d784f16c07609cc09e713fd097a04bb093f84ff213d027441ba41bcc0e8e4e9709d7543584ec83388cce84bf8c031168e05a813b08aab85fe807d607ed81de01e7c07c903f601fa80f90075e1812a1a143f741fb914b63016028285d78601ca78b1765810010bd08b0e4587ab6f115ce0837599d055002a905d780a12300f16b72bb2d3c7c12193bfc3c6d0a129dfe5fe42ff416c20b4fc0fac0fdb079f01f240fd807ea03af0bffd14b61fba0a1207ee43428a9814ddc1b701bfe07340d03a8310ad6415149504211840bc3a6c5a7e1de60802858e1760a14980aa0055202a70b2305f348827020a0232c08cc08ce024e024e81dcc07800783814245f94078543428bf541dac8a4f029481dc15fa83b7a17369fb65f508dba038b03a385f6a2fc443108267c5a4eaa7f09d90431043f83b590a52078557d18ede82f4a2fe91ccc8e67436d036dc0e180e1e17dc0291d157e8a7725b30661455582a38e7cc1985137e0cae061f014910e1c86da037f01d0409d2865e4647828ac929417a51c360e1f039a0b49d694c16942ebc2c900587a3bd90acc05c405d3819288de4bded14bc075803b903cd80f8c0f9e03e9024d85f1e84315ba70fa74200a1a140a122828471521c591c5c86da06dd01b780db20dcb0733037fc0dd4142202302116910b4681e5ef08efe07cdaf7397b0a1e080fa0bdce2b7c95a62067040042f4216945b00916c4baf0365d1a1c0d6a036102c682f5084260573847a50be284160417964997a7215780d0a0d06034201f880802866147f7819c11d1c8dba036e0bd45111c088f5a252f4f47ab943d971c2e408330abcc90b9c0b9e03b001e880fb205e6472f21cc10e6286da06dd01b780db20e6606ff8bcd01e3c852907f7a3dbd20ba05090a1e882fc27649b280a12b21e0802af0242430bcad104c0509043fa87497838bc900fc40fa60284821fc5afc9ffe080285e945cd8b13157ac0dba03950bc215e188ac705658104014340a4e0284821fc174e05b043df2534025140c8e0a45a2778a9dcbc211ed48509043f9558936521148200a17a5098a158e1eaf064e0c232ef703b501e281e1c078c074f816945df284315b05050914dd97b882848bb405db02c4c55eb036e81bac0dff0395010050bd2aee4456382b2c0bf8040e02fa01f8959e6b6d60b4a2ede07ab83e980f08143d2f772cb543b601e6825c2975e0218ade08200a1048104c088e044781da55d4c22fe0b901da60b900fa603c2016942c8ab512210445a20802842c228d05244291232e819760aab0274aa9fc517cb2300802ae9c173ea209c082804620465811981dcc078007838bacd0d0a1e160f0a8505175722e6c5ad83b5a0a120a5b13f683b590b4a108208b42dc68297091e86e7a1ba50dd486da06dd01b781ccc0745074301cc4aa3410050824082604470223c1276049e03a703abc1d940ecf168901424117e86e946dd014145d002e8403b4a296c39c085c416480ebe83b4a296c50e82d341d3f0431043f8b71874fc14145ce48f960d9403fbd5ce82c9007ef21711739cb7ac0a12b2da5c9c8a5e03cd01f101f3607d01732ab9a00f14ad6c592b048613652b5b55eb4b9890abc2e4020052e5e03c52b5b414b484520802ad6c15eb0b13141de0dba06ff83e990a122cb056df21758113c115204152b4c82304b8c919fe0aba02af01a141a0c0684171ba10c41f4e2e381720a1f8972041ff971cc1d150e909215436d036fc1b9e06f459510fff20050f4e584d07845b010c6a02ce2b2c459bc10b8271419855bd4843116f58b89914cc0a67079b01f181f3c07d216eb8fa78200a17a55c028ac7056503ba81f7607e016798b13122a40dba02d2837781d0c050902302118508a2108208b401e3114b42c51492e25ee112cc093f4378a45150db420bb038801c88197cad2e028b053e82f4ab7f90bf4b7b6080285e956f6a1310098a07aa05f502fbc58988dba06ff839bc18d405090970a13a914b6311e0a12b6ca174eb2c25ad8b5ee5ba6876c03b903ba81dfc078203c22b7855ad8b5f60a12b41e161c8ae75bbb087f2b4b05e8484b05ed94f1213b025530b9b02848296c157e943f5a0505e856c024aa50da28da6468701a280d64068906c381694161ca7892f0b2cc75b79108e08aa90fd82f4218b013cc91b7030111f48230a48b5658410010bd085a50baf0b4944f162771161d0ba70875ab3d02d8cb6c0174e2f3e1cbc8731436d01b780dd4b542174e0bcf472f2397d0e608731436d036dc1b7406de036c81bc41c8c0dde037509b28166e8b3b542722b7c08a00ab716a6046096c80b6184d940a5a509d040142f4a2b1c15940acb02fa02cdd0b3885b04228915583d52c818a3b04ec93b0a169875dc3a780ed405a50baf278f96b821e1117361daa086205c816b68b5d90b921daa5ae885c91dad0fef0793a142414b405a52f770549127f2d3f1e3705c90f152d6942e40fa6823c8a3796b3ad65892c04f082e40f5688bb12a996b1a17207fdcb57d1d96276142d2875c96aea17207ff417205a961fa208028661436c81bc41bdc074516a6020a9127e86704240108a823021185113c04500aba040196a22219810d4078403f0810015a62205e170c2c901fcf055408b5a4b71684c16995574373c0df206fe0230a13a113ae84500310830f82026269a5a6245a21374b4c210b4b4be0b4a420a0a8a291a14b6681e0cc28bab06758b3783810383d644c2fe9137e930e133e06490a3305a50baf2c9782f4a17c8185c09a64515865e82848296c4d52905d439a239ad1b740dbf081d236f8a1ec311814b632fe0abc1002542688bf842f8b1787330bfa8330a19b80882acca0ce42e9a0b4831da41a6af2a5898abd606dd050f414b6738214b6737a174e0bcf472f21cc10db40dba036c839980e3c2b4557a10967127f2c8a052d935783250474822811129672a1b650db88dbe436d036e81b7e0e3a039101c841cd6138b058d94aa8200a31a81054942244578373d0dd286da06dd0383c1cec071e0280a4e1863341005119608cf078382e9c171e0ad602d8a46e8880417c50d848d87468701a281a4e0d2e239b0400565ba2a7c0aa812a94368a34381a4e0d4703590246d106c0419041b82c3d0c6c279a5966b29614b6a09641de105d4d5305a5490305a6565b04510c610bcf48e4a39790e6286da036f01bc40dd404604230a22b88bac10010b4a21270baf05118587c36e93d7c3f990b8856fa0db80dff039a056b120ba286b13af05a502ba0b0e95eb143d8200213c9083413c208b0acea0b4a0ae60baf0b0e93e8891a82d2a76182208f8f82208f3b84ed89fe82d20fd68330a1738173c077c03d1029694e54100558fc17a60b483aee098a491a57acad1615741002492e2247d2afe1d160cc28de60398041b90b9c0b9e0bc92c6d4a5805089589e55e62844945e4ac5915284b312a48228022788024118110b620aa0cc2ac5a42e702e7858ba2c2245e522ae962742af80ab82c4e0bc92c5742ae0b0a8837417a55850ac3a455d030fc0c4483c212fc0a5a123f05d6179f2b470e61071e58190e8e5857040142f4a38e91c7c8e3f436d01b781b7e06d907330377c0e02082a448fa10b83832275e46de20aa57d4abd6080121d151d1c86da06dd038e80e68af2a0b128e3a438f21b681b74074508012bbf8378aafd46f34af59609c217c4ebc19851e6c07a203d51a9d8330a1738173c07a207f583fb80fd48bcb45a7039790e6086da06dd01b641cccb03e57f22bbf5077836e80e3caf360a008aae140d0734579b071e062305888707a1c210db40db7072f01bc80e8c9b320d848d874362a34380d14068c0693834b81a2ea0160abc100243a2a3a390db40dba071d2b4482f4a19850c900c8e25ab0de60398083d45e7c1c7907942d3841de2bbf55eb036e80e3caf2a0cc28660465fa3238932c19850bbc0bbe0338224fd191c528e15bc16c20cc28d0703410670836e247951b740de607470845488042b58271663f60a58894a0bd2abc20e0c810050bd2858c458ba2b5c0ad8210217f52bbb1f572b4108030de64ec50cae26270de6039803a384d9644020a12aee611561686574e0f17443f81724080287e1535c29e1844ae0dba048fa12410dd219b30cf19d2f82d489080fb7c17445e5cad400fa8ab80434004aa50fc286d1436921b511a1c0688034601ac81adc06ba0360834bc571285c002e08ac1c54c01ce046dd01cc00b4085da05dda2f2d12b648ce09228b07463582cad0b2884a6024ca1681096016860fc2aa6015b98124556f00fae55bba34395ab417115b241ae40da20cce45db1d99862d017200c748d974366234380d1006b906b781685165688a702252802834401b3031d4a98056ae8d0e035c81b443b328cce42ed033bc39c20661439803a389d9412451adc0d7e031709af5165684a6174d057c02d4852ec42028dba036e01c78568aad1220748dba038f2b44906f04019389940f832a0bfa82e90ce6843b821f84154343836549f4ca01436e9357c26680a74ac460a7824fe484444b21cbc8730436d036e80de20dde509d0fff4adf264fc743416a4ad2c16a5367c10010bd0ab2742b083e1c3ef82c3e080085e85561a1300098204c204c30261c0ea40ed7076d01e600f320f3703d083d190f4a07a8040382f5c17b4050955fd09ba02a282afd1c548716436d036e81ccc0dff20df11561a4f06f146f321bd10db40dba06df81d040e6807484eeb097f157da296c7ab4ab7d19fe0680034082a6c153e05520954a3d590da286d2468701a200d6406ce06ab81b40161c8c8702e409f4c3dfc943d057303cfd0ca221ce028e0f2e956c8f568a0f07948200a17a5511429b4105506851530014140c5c1416463ba1538153c0a6b053781b311b3485c813e981a200d142257034901a5008d8091b13cd8786955703be81f2eaaee18d4074549ef21b680e4816aa0a0a9eba08008acf040ba2e5c108c1c510cd99d2f86ed81bd142743278fae417a115ce598e092289c6152fa297814be0532075781dc41dcc079a03e203e581f3607d0024a012581994097f02848141454fc0fa643428296c54c00400553d29e151acc8d67435a21a200d140d16034901a901b340d2a0937a15480aa8091b4317013c1106c2a7244cb046c89bb8e1a821883e9914b62a79143c878a88b421a191a1c0d9720a10b1f0c7310410be312c42005040042f429e150d6486b44687034580d0c06b9036001b081a54081742f8a246908f0084e05dd9f7e93e9943d8200212455474846204630231c08c8074e03b601dc81dd40ef7077f01e08100c0405151ea12184254097f028481414425a975e0218865c9159c0b0743c221a1414b621ff42e202b983bd41da912fc0a5a4f1b284f42188a1a40a12040144bf8a88d104e04140465811981274078007838a16c1dac8a5a02472376d0db40745080109e183c2ca825154e12a9484101b450da48da648b4034380d10068a03590365c0d740d870200217a1208205f1457382c1d0c728acf058f8a165108e9b8e540a8a5a052d8a16c793c17a50cc2a9e245fb02fdc18fc0c7f066d83b3c1ffe868502e4032f90e828744436d036fc0db206f103780a00c50b63c9a1b9e86e9436d036e80de20dde44e907284394a1b681b6e06d9037881bb9401c1005539c8412041302238111e049e0765022ed1b9e86e9436d036e81ccc07450743040084eea1da6099c1f0a13dd29bc43d101f641fd6a6fe0b920bca472f21cc10e6286da06dd01b780db20dde037513d0942d83c7950f23fbe52b2a6ea0b90988a50b6078c078701e44535e86851e4f09bb045788da513ae86120a05040042f4251411b2e86cc46cd234380d10068a034301ae40d8406c8036881a901ade0d7f0363036781b560d6714b402c1d159c0acf02f8aa1650c181703042381094168c861142d0a33390bb40c9b058f82c780ce227904330a31a80b9027d30e6e8895c39c08dba037481be01c0e0709038901cc00e780e8e074d02f2d0ce08baa049fa6f250a920a6a067f2339918ce864553b70286829f410010bd08afb021302b9c50b285f1420b020bc18ae0c074597219c82cc2050513cd05e94330a12180b92291242fc817e80c50062a05f58335c0ffc86850a28210010bd08d974366236691a1c0688034501ae41aec06bc036101b201ade0d7f03630359c16ac281646dd037980e602923457d8109815cc0ae7142ca1fc50be2841604178315c180e8b2e42e8819c8174c8bcb425012088200217a1160e8ace0567817c550b28847021282d190c2285da0ddaa2f2d0a080baa11e087b08200a17a551e886850342040095110284c43a2a1d191d1c8748427c01b681b6e0dba06df8376c0df806f402482247d08dc223e449fa10400be80bee047d013891ec410050bd2a8ac42b202b2c51d8a1f218de8b1f0b43050551d50741197d040042f4242082ebc0c7646cba1b311a1c0688035c81b080d9006d10352035bc1afe06c606d58a32d15f6042605738a1650be2841604178315c165c8c074339059844f3410010bd08b07456702b3c0be2a8594bd205c0c108e042502d0a3339168c8611458f01768193618a307b5229b819cc8642065f21d05318206da03df23958338e0b7a1f5f040142f4aa23950f284c5026302fbc25c28505037f21c0118ec86da036f0365d0de20ddf068701241123e8d76035e011b811d40b56049fa23ec37fa87a0464d92f194442363869581b440dac9f9e1336044e13df040142f4a13140f440f4e03d502fa817de23d846dd03a38200405052f77082e04178514834282e6c44ae1d0f1412a79b8200a1048111c088f076503b3c0ed2868505cda8028200a90d42f4c198514cc0a67079b01f181f3c07d204bf814241f4e8685052d82afd0b90737622d0850521050400443724cc840bc26ec415431a83e14317e18d409fe4280a1378633414153e6c172513a448006e7c10050bd2900243a2a3a390e9086da06dd036fc1b9e0ddb037f01ca01cf406f4024824b8408dc223e4238024fd158e0acb02fa03d6908b00c9a023022f1c2d841d051d0c86da06dd01b64287a40ce2aa23daa0cc28a6605338abf8330a1738173c076003d101f641fd60fee05e5a39790e6086da06dd01b64287a73820db80dde073f8247d09209f7d04750237c447c87f1481c01bc515cc0b6e465b81b680bb470521234a7fd12371b91080308bb488a1ce084dd221a8793a21fd1b1c10010922846a046b119a82ea032385b3c2a3c08b00bbe025b22dfd195488961b740734082ea6af8677a773843f8714448f4743c44ae9e6e127e8a8f2bb304914330a2ded16fc8bbe02ef0326c127e86704250019c409329bbb199d05b145e30b7b8655017785bd43a381d2c27ad18df06dc4962279882002124508f045ea22f0205e080085e8484109ef1255286d146d3234380d1406b206c382c3d161c8ace0567817c50aec205e080085e84baf02c3d161c8ace05678205d0aec05f14361234381b2e49be0db850f62ebc9e160cc28c56062d0333919de143c518ea19c115560bc606470cee820022b3c083204690595a2ca918b42e9a0802940213c32778836ca36f90db40dbf03a0839ad3bac1d041cd69d320a0a5ea6161c8ae72f6d087f02e4a2068841045a008008b0f4bb38b0e85cd9c518200217a1161e8b0e456702b3d3b94100510fe17a945cd8895c38a21d0f0f978247d278624fe0b90105d4d7f17b718df05740573904d8f97865cc48fc10054e968548055fa14f0127e84580aec812d91176a32804f511628e0c093f820021245101c080f020402218110e044402228111809300e9b03a883ab80eb40ebf03b0a3b1c0ecc092b0282a742882ea6c18330a19c128788a7a0547891d049fc17780a900caa19fd05e844bf89c3c4e548cff034004aa50ed086d246d32296c0d10068a035d01b041b0e05091396216a04dc80ebb538005f1936807c0c3ae49c7c4e4285c0139201d710b981da24e40271902e417bb938d2296c3b4428381d4ea6e2111e941289f88d56938c21a143b441da10a121ce046dd09b5881d417a542808622060b858c937309bfc287a86dc46dd03a3820040768452d850f51b7c8dbf0735841744dac4cba18ae9b7e0bd08cff0954a1da10da286d246d32296c1a1c06880345035b80d740d870a1ea11041b7c875c46df839ac20ba132e42d409b9049523aee0b901da208f2246a23b48ae70b43053810712316c9f7c16a023b48ebb4851a2b381adc9c3a468701b44954c16a023b48ebb52598c7686dd01b713654173041c013671079903385e7a84545e7410050870043c10550b0e4587a246d1234883702148817865fa9af0330432fd4d6c19820c5c16520bd28661465501959065c1b70280473820bd2866143240323817f486540ce10c8e22a705e9439a03a18197e8660432b105e8997050f531144bc10d848d0e06cb863a8248a17a118ee8d9746cda34381a2c0d2b035081ae40d840d5e08b58126513b40aaa5104812c412be1f7e0be30661530b2333c4c420f8e07e583ce81ddc075c03ea03f380a0a262245a3816a01f8ca63f132d0420839bc84004248a17a114d40a7607b5a18b818ee8d9743662366d1a1c0688068b034ac0d4206b9036101a901abc116b024ca2aa90a8404b104af827682aaca2090265017c5102e8aef168d0401430c87374157e89560e87873811b740dce037481cc01d1c08bb4f6f832fd0e828e87436d01b781ccc07000ad62275d10b4082a422d2134117f410050cc28a7e05558152019f42628430c832fd0e828e864743a1b681b7406de06e581ba4340c870004ab822ed08b4885a13af14125240831d91b368d1606af13338e70903a82d484d9c41e48dba038b01cb80e60110045e7212b00bbc7dee4b0a8b470330a47680b520f8e07e583bb81f9c2602430c873743a1e1ce052e9836e80cc08e8e064706708bdb863a8330a93d939c08a7e06dd03a380ce086714bcf0cc703320332819de066212bc09615168e25f008ed25ef82d48faa82d4816a01e740eee07e321f5049ee25ce12408198539ba1d0f0e70236e81d1c05050338231d938568d9b464d834581abc0aaa52e9832f9191e0a6b1ed707414743a1b680dbc0e664971061912cb073743a1e1ce046dd088650bb425c21064a14144b4c96ee1a568696468701a200d940dae12da0cf685dd096b50d140d9612da033d948921b5a0bd08c9b060d032fd1876a44c45fd90b282f4236681b5e063a4de02315c183417c60bd086c246c32361d1a1c0688034501b281b2e0dae0697018e941928c570de02306861dc1418260ea4490d852232194f04914361236191b0e8d0e034401a281ab60d970353034b8155491ef0c75242246dd01b701c2c0e1f039a03a1849be840142f4a2b1c0ac8129f1f55040142f4a93b50ac00ac702b202b2c0eb40eea079b810404ad08b4702d30444908a01f5a0cc2a55f12112562c29a00dba033821ca8175c16c6092285a803eb291c84a82861a0978236191b0e8688034501b401b5c0d2e024ca2a1c17741bc0523fa1d051d0c86da06dd0375c1cac0e5a110ca17850b68253e194f24f90282a535850b92c9851b0241816fc8c9b1234a33d922d08dae43440d0f8248a31d921041c2b4a170365d0d988d9a46cda45a019360678024ca34380d10068a068b034980d34069e0350835381aac06b106b501ae40d8406c806cf81b580d4806c6034a01a801abc0aaa453509404157ea5065253822ac446404b245a32329d16d65eda1eb489da02a281ef93c2e90620cc28e2a438b21b681b7407450743073d8338415300cf270ae14fc06614e6e82afd14f6067043a2a8954747493a049d62afe49841ce148450661453d812b0906419851c548e2f436d036fc0e8a0732033822eb85e7c10050bd286614ac585340485c867045d7029ec179e8e5e472fa1cc50db40db7036f037ac0e9406ea04ad2745808c09257496182fe9085804e1050b832b8292492690e828e864743a1b681b7406de036c839980e2c0700082e891312b58a0c413af05e846cba1b311a1c0688035c81b081ade05a14573817c518ae428e09228504082c2424c38568d97424ca19e01a1c0476045592e38283010d92194198518d41cdd0e87891291b7406e9038a01cb80e740e8e074b088650ce08bc6053d82afd3a2c05a802f0a3238217014a342a5291d0318c2a98285c45ae0c3212f0465fa36191936068806d70cf68362a4c150d180d1722d10401444fa44f8553045ad1a568d2e468701a281b2e0d8709780c76867b2919923721b5a08008491467b236b91b5e86d8434401a280d180d0f034b0353c0d580d37024ca11d809648a3b42452886d109e050a446b08178e1aa22ed133650260e8299fe488d0dff44950d0e06cb818b831d410050bd2866143a0a3a1d0db406de0713039980e8a070003382275d09d88a7b055fa1529137604de4181047612351082063b23669484289260cc2928a0a68019c1175c0a7b05e7a2afd1cbc94b0036d038982a544ff0330c48d514f4562c92e431a81bcc0709039e024fd18cc0a8f13ff04014248a17a547aa8ac7056581f180fb20fb647dd81f8017dc0f5a47d7a1f890d0a238703c628fd91b740dde03950247d092088fb023701985127e86f446df81d200ce08c8e02ea05b08330a31a81bcc0e07039801cf01d1c0c66033828f9844e48f6a464d829dc33b01d04127f049151ef0276c4412199f0de00126509408f06463a8bbe049fa2eb8113e046e3def0c6a06ff839bc94a41985476e23a5466f0337c0ff2a3b803c8a1ff90d0a049151dd28ef0093285360555212842b4a85a809b407ec86f301c24127e8a8f022c05018ddda8824ccfc1ee9314a89ca470e124609228661466d819b81fec8fe651c383c991ffe86850adf21d050e8886da06df81b640de206f033f5236d51d0a1f310d0a3e9e0cc2a38943428341c0fe80fdf43382771c0e8a8e8e4747a3c7d0db40dba036f045ac459e06fe039a02aa946f615ac482e882fc3dc4124546e8916b116782aa946f6050a08d722ee837768476064f012c908a8881609228536024ca2ee83776a251464f22f787fba3f9d1fde0f274ee3900286df249645fd48d5c1f4e236211b28ff782f4a37fc0e68149309d10fef0793a7cbd13fc124522d622cf0555229bc09328bba0ddda11d844a28c9e461b066151a908d2d14cc0a6739bd066142e702e780fe88bcb472f2736c39848b2c45caa342516788b251e1ea29e49b60837078d41001080285e8518c88c7c0f1c8f0f512b8743c127e895b05df02a3c444a0458025b223a80900082a44158205d464ca2090ccf817c509b48a1a3400044e117704004285089c5264c90bb033c0213c5a3445ac46362aaa44328a8f28790491512b942d8248a128009328bba0ddda326c193c199f45fd88c2522d60476117b812c9264c8454136d06614787a88240f10a2fe473321cd10db40dba03a083a3912e417a517f4905d026f1cb7836f070082ba020ac40bc100122d604760555212c908a808175102a265c11ac0a1b0245221a8083005780603a168118ae2c6a09228f1f48b582aa9459e22d1433c03278333ea2571169024fd09400499423b012c908a809b6110493268a1604918248a6f008d7417a141a409ca514f15c0824307cbd162417a1333e05f14de00135914348af545828bfb455b05e84ccf817c537808a620cc28fdf4eac8771c38a2105d03382247d11fc22b14cc501918330417a53ab2225b432b0bfa905828a6d1936229f0e28889b1123e8e664733a1b681b6e1c14472d812d02f0c7565136410011394923641c31d120de008825138c10010c182286426d0205d10561caf5145871443a5e8490448fa11f1141417a53ab21d6005fd219188334100114768611421488f6849fa41b116bc744e0a1220b0480121d151d1c8748436d036e81b7e0ddb037a088f82484327ce8946f000800850a110da1471085023da080285e9482e82fe9197e8e874cc521b78081873d60cc286f1437a21b681b7e074103a407b2c65f4756411fc105d0cc50cbf8378a37990db40dba44990bba0b411b0e092105e84361017c5193c74d209b2205e0dfc0741039a1c4882f42365d1b348d0e034501a180d8406a009b6017c509ac272a2b726e3220b091d0293f0679033d031d920a616e20a8a1f51055fa247d22941c5a0bd08bba0ddda22ac183c2d1a080085e8426102618a0c471444416247e176c064e3771066146f7237bd0db40db70715039780e8c0abf48908bcb82a08a3a82a285228330a37980e600e8e049fa493c5e5c376d0ddc86da06db81c980e5205ac16cd06da0e8308fa08a618ef83160265814d647d60a0a880a0d3c0d5604db0a3790ff084a832b821eb43f7195c10f5887e83c241424cb94142432e485520cb9271440d000681054f84aa5092086d14238034383dc686ce190f05e842f502fec138c212610a42858c4308215150e6a877d159c86660f08a19b42d401de118ae0c7746cd21a281ace0b074527814a41dbe876e428482b980ef48caf30cb219d02d4014240ef08c570567031dd1b2e86cc46cd234380d10068a06ab0367c0d8c069406b385ff0160e8ae603bd21e1139c20de6039801ce81d1c0e960330a86a10ba806704677842d80ca210b831490661463502f2d177c05de049fa19c114f60c8e067722778318c121843302199462b97ca82d4077882f421598180c0600030082b3818ee877843c222e9c0d9886880354828980edc864a02380124116ce90970ddd0431063b236690d14069406b3884a40ed484420a0123bb90db286dc4587a2c390db40dba02b302b381bb60728072f037980ef08ba705e5a2b980ef48bbe049fa11b80b6285ba123d0680034082a6c153e05520954a1e1141f286d14369212181a1c0688034701ac81aae087f10a8016a47774853810dc2c3e0bd086010f71a628d42240c9b314921321080a36e81bfe073407430142438901e12080285e9436e037fc0e3c073405fd24e19187e0b1742bd030bc1054842113ad04311096a50090db88dba4203076a5094a849d0aa483e6122c8551091913e00d290b471091211040b4a3bba0b4a0eee4200a17a5422c8dba036e01c780e680bfa461f884109c341424ccf48394330c14243e5e7dd60bd284700c51a1241195c74c6127e847c105505e950698841c3b3c163208029386506982b6c162e857a1055066146f301cc01d1c110045e7217501754838e0aa812a94368a46e4a5d42f390bac48221b740734074320db85fd219851ccc8734436d036e81cbc0de6074704401179c85d605d58440449fc316c279426ac40bc10052680043a043d882a82d4954f82f4a834c33388660458ba16310c2c060a17f513150bd304004219010d040bc17a50cc28cae065582fe90c8c19c209228f8e077701d7024cc1e90f7f410050bd289bf04df069405fd417a5133c099f3e61052a1e4f0661449fa1bc50de486da06db839781cb60bce42de019f02f0c7d9041548b470fb6912c84b387dc049fc1e101f4c0ffe07fd83d580ed007e103f427e8c1fcea098455384aa50da28d0e06cb87dd420a01fba08029fcf103f024fd0de286f246f321b681b6e0dba06e78376c0dfc0e2a037601b700920891f455fa237c2070082a4ddd010b011769f8b3e95095b0adca36e81b9406e9037c0381c0e120712038b01cc00e780e9a089622afd14d4050540cd049146cba1b311a1c0688069581a6493241001092285e84fba81fb915cc200507b32424c22d8849946cba1b311a1c0688036101b200da206a406b7836ac4038062e022602799131e203907c3229fc408085d1059721070180c11e9498da671c135e18463ef21c1845e5a1ef10ce205da04cb1d958330a23e8123e8ddb437721b681b6e06d9038501c380e7c06e1101407de438308a170667939d8200a17440ba80bc60597214f9096c85660238022b8116e0422105505e84635050f114f4053a067782efc383087bc4a092174418b40ce64643017c50c180c67067f2326c0c2284d807c32407ca3a410050bd085e94aec81160179693a3025b222ed0ba808fa07c327f91089c09ea0415227f90a028dbe44d3830ac1b7e0c7647358365d17f48d0e05fd81b080d9006d10ce3818442f8c10050bd289db0fa5022990a7c89fe4280a1241083c0c2b06eda1bb90db40db70385039981c34050c05fd2193028cc4ef40802893f4378a1bc91bcc86f4436d036dc1b740dbf06e78376c1cbc0e27072d81b700e900490448fa237c2070082a4423010b03f4a1f75045da1fb93e9a1f3302250152917968cef08f4a45b10ba21412456781b3118b449420a081f4d1ecd04014330a75643b8e197c0fbea376d1bbc86da06dd01bc41bdc0e56074b81cc02258893f447d82ef827780bcb425b217503f1419c213d613a23f0a08ae045b820a911be7e060bd28658067f230a85bfc17a517f485702be70ae7168d1057080305052ebd1f33157f09ea157f1c18453b9bd582120109451dc16a02258965b492e24548d09c55fc378c16a4333c925c4b2da36e80db80dde09e7255f41b9e9398225b05a90896236e80db80dde038f012413eb6247e09b41846080288df0adc820a9127e885e0378a16250db405ae295108fa02a291ad862d0ce6836406118330a15203e664eca0cc284700fa1256e53e748dba033b01c4829f424fd0de286f2436d036dc0e200e5e072d9f38825a060a8adcc198508e0053e466781750968c66e4330c27b829f44fc435cc73d45fd412683d488680034082a9c3da01edb4f8201e101f4c0ffe07fd83d580ed007e1066721b451a1c0d7b0f8981fa127cc8dde46dd01c580b521c000e070abf82be05e693e181c000e0302afd381c4f9a3e0e85b40b8505e9430201824276411b817541e2a09211eef3e0105a242d0a2b985ddc11b839981242080085e842608261c0f300f2b4f720511824821bb91bbc8db706dd037ac0e6013ed12b5066147332399d3ab206da06db8376c1c540e5e072d866f42484504066741df80edc948f4a08105a8330a12b014f6126517970ff74e2922368095004014e97a73451ccc86da06e78376ce6942d1c3d4a0ff74f5b87b287e54323c33847149080288da0255012a409501cdd055fa72851ccc8e6b436d036fc1bb60e3a06df0247d1054885e326705a60f21a3f591b9e86e94375211400db40dba036f039981bbc0e2e024822368095404a90e508abf8e001e1f8330a78c9155604a90256029ec12ac1c1f02482376d0ddc8dde46efa1bc10db40db706dd01b781b7e06d906e58383c0e4c0e56072d039980e8a0e970370837ac0e320729073d81ba40e4a07300380038f80e8806704f34a79e50b5270023cea3fde1fac8b4f08c313e00d7d040142f4a66e10ca80bfa4310019810c140c16021102c593b5420aa0bd29e4549f681fe00ec207da07e5214143c860ff74655032fd33be8612030a027fc1ebc84014635013e022d89d75422d2365d114e0461442d810b01a1c05aa45bfa35a80d72058e02ed02c682d1416b03c72790a168e70de1fee85e942f0016c90c900bfa48a48195065fc18183304700138907762080285a8045da15c50818116a3ac41e1207fba788008dc0baa024824de51bb686ee436d036dc0e4c0deb038c81ca41cf605ac2b9905a93c350b470e0302afd381c158b09211c06055fa76c09f3470ad193e06502bc3067043389c2b8200a75643b8e1de9447f077fc157e9e093b370cfa0ce108da02482376d1bbc86da06dd0372c0dd21dd142a41df4838b276391b7408da06ef04908229095a827109d7863ba1b310d100dab21791dc2446d012410ddc8ddf46db81b781bd6072903a501c00ee84247d1bb686ee46ef2377d0db40db706dd01b781b960deb039481d280dd2071603800775c55fc11b8ae6411b808029dd042a4076410818089b3a2f040142f4a19850ce09dc242ec825693b42041e246907454ccca1b6811fc0ddb123f06614ece8247d1bb686ee46efa1b681b6e06de03a2837ac0df40719039481d280e0006704ed78ff782d49c0e8e07216a4175c1da90237095a842d88bb82540227c3b4215cf464b82d9d19dc8b360ae31165064b0b67857385a0856d0bfa8200a23f832f820aa09bc410a080085e842b102b182d041b440dac0cce467b2667c7c34198519f4762e08028e2a482007168200a19853ae2091f46eda37790db40dba036c839580dd20716039281cc010548abf433f02dfd10b605790ebaa2ea85e5c31a811768460422805aa8200a23f8105486d946db21b681b6e0dcf06ed838a80dcc0490455fa12a00a90745e3a481d373aa1040143a0a1d110db40dbf036c81bc081e439990e688e6b436d036e81b7e0ddb06f3036f8cfd474f43a129d4b4ea007450e88c17a53a841d4405fd239990db40ddb27cd06460e780cbe8e618677c9f341d111b7e06f027cd1b99055fa11b809208ddb4c7f1cb382551c52851da4ce436941b440dac0cf6199d18ff1bb7057116cf0401441526628e6c412451a5606bc024ca2edc2dc4150051d41b65373a36da11b404904378236fc0e8808da02482376d1bbe86da036f039980e00712208b422ee0c8c108e19dd0c8e3a130c8e377f0bb6377110f90bd310990db306d946df21b681b7e06fe03a09cd38330a19c108dc07454c4d84908330a236c09208ddb437721b681b6e070a03a2838680a1806704647851882ee0cf686470cbe8200a36ec0e00082a427009d78e618423819dc92d003a4a1d291d2c86da06db836e80de2073e037706cb0398a12421b740dff039a1cc6855fa38a90e2c86da06dd03998e63c1b651b7c86da06df81bf81cd67122229a22ee398e8dba037487320123e8ddf437821b781b7e712a396010061bfe0e863891091f4ce00cb78200a1d050e8886da06df81b640e7c06f004152247d11fc047e196f0cbf4743a1b780e00275e0de09c4046df8744821608bb8200a19850ce0874543a323a390db40db706dd0376c1cfc06dc081c07208c82c2d1c38ec1c9d02d28fca82f4a19853928861e0e40233e80c2c067049630b178200a17a50cc28bfa43100720119f4067043a2a1d191d1c86da06db836e81bb60e7e036e040e0123e9934196f04014cdc032fd334e091f4743a20a910bc06de071f0b178200a17a50b4a0fca4e3421d250e9486da06db81b640e84082a4e21071585fd410050bd29c5c05fd2187838ac082a436ca669d0db40616071d0b1783100710922ca0e8742c621b7871f415e80c3c0b174924071e82482376d1bbe86f0436d01b781b7e0e66038001d100bd2905d0c45832fd13ae8c2e17f50646031006608330a33e8cf8c18b818ee9c380b2d098f282d0c774595a47583664169829403f5a0dd20e0e038b022ed09ec89fb157f0c07428a2363d1a2c1aaa09228c7646cba34381a5606d1036b012653780333a18ec9bb808ef8d978254814f0092089db46eda1b6838141888905419850e600e8e08808bcb86ed839780e82049045e5a2d7865f419851bb68dde4832a1b681b74067e03a293fb838b238bd1b740dbf06ef01cc8ad4c12a409584de60bbc2f2e0cc29bf60de306f55197c86740a691bc9855586ae10cc28966025a06fb519d406760c158cbe863506f791b740dde074301241197c8b5e05e5a39790db40e0f073b0513d13fc319e0cc28c6a038481cf01d1c0e9a04ff019c118ce33fa379a8dba06ef0247d12ce04b4055fa4e405e5c1c580e600abf44b58bcb8330a1c581d1c50d21d0c874446dd036fc0e2c06f02b550a8737770661433821d15373a1d1a177433da0802842e090b0c76467b24aa06cbc17a50cc28c9b052d05044365c85f802fd033781d8e0cd703fca420836ce07c04ccf81ff9199c8b9b03429b8b82d40bcf85df016f916b42f2e0db40db7072f0396c968c10051c548716436d036e80db206f106ef01241123e88df0415211f008dc24fe0bd099fc42f4230780ca00c764baf0365d0d988d0e0344034ac0d4206a506ab035d80d7806c806cf81a641a7606a406d582d5c36e218a30f750a6e0527056950b5205a803f321fb1161c8c5a09b6168b82f4217240ffc86850bdca307c18ec8d974687034ac0d4a1b4946dd037980e2c1b4e055fa29f80a8c0545049fa1ec1094009fa44559073855586cf4368488ff047d1b4786ef066cc81c437980e5c0730049fa12b0968c247d1bb686da038501c388f3c409914ec0dba06f3024fd11f4091f46eda1bc10db40dbf038701d10148e8a2a197d1af34d7a9b2a824826bdc48fc6c9d0fe886851fdf1b2447a3a1a147abc17a135ec1b0c4342840090e8a8e8e43a421b681b740dbf06ed81b700de80490448fa670035ee0fe747c32667c0ca06b36278208db127f0ff74330a341c0d04067043a2a3a390e9086da06dd036fc1bb606dc037a01241123e99c007efa5ee50ca00f7f4ce4103882e49ad287fb21a147ffc17a10bd286614d6aa2fdc19b60ff64d6c0598d35d015be1fff040143a0a1d110db40dbf036c81bc40de00490448fa67001fcc86500d4507c284cd014e8517c2e68173617bb1f9f1acc4d6786b44172e3fde17340b9b351707f445cd8fef8cfe0cce8330a6b010b9c0b9e03d101fd11796873046dd03fbd2f72860c320b040142f4a6a49098a098e0d5403cbd3568091f46efa1b780e004b862f72865003d0223ec25c286fe438021b680dbc06f106ef84f9849fc1985352888ff03d025ee50c9c0cce433886a68148c8a8e033821d150db452d60e1c8e1f436d036e81bb61a310921091f492285248cf803fdd0bd09a882cc70dba038b03a3892945eec3f4423e808fc66fa080285e94330a18302f761a40464f01940199c87e847f3a19c434c488fb047f0693c3332049043382376d0ddc8dde42ef01b681b6e0dba036c81bc41ccc06e10398020a9127e8bfa45e5a13400adc09570845040142f4a1985123e8ddb46efa1b680dbc06d9072b039980e8a070005fd219c10c441a15027621340415410050cc288fb047f068b03332082a433821b650db885de036d036e81cbc0de6343517bb03f423e1934560490448fa23fc11f40fe74327033390ce21a3146dd068b081c419851bcc071607470686433846874200c10050bd28ddb46efa1b680dbc06d9073301c0017f4862202762275d09a04052107e08da08a6140f89980bcb847d02a38127e84a9157f05de02bc8b7f86dd01b709e741005085c047c049fa12a809521a0646dd037fc0e68105d13af0661438b01cc01d1c0abf48850bcb86e7a55c90db40e6620bb05f149ff86c282482670048fc30f865fc1005127e8485446d01bb12aa020aa20ba32fe2f72860c0c82a36e80dd20de60ce78677c0920891f4200a4fa50802842c023e024fd095022ee0bd28ddb437821b681b7e0e6603a219028330a23ec177c091f45e5a1bc10ce80dbf03a20cbe82f4a1b651b7c86da06df81d041cd6640a11f4662e0bd0999f0328033390be28c5a092486c28200a23f8cc6c662c415412a809520bcb455fa19f82f0c1bc133648dbf030f01d1065fc237c248417a51bb686f0436d036fc1ccc074405fd2188065fc329927e2367e0bd286d946df21b681b7e0741073584c5465fc3278bdcc16a481d42d3c9e3c3a18320a861e197f040143a2a3a390e9086da06dd036fc1bb606dc037a01241123e882a447d8236849fc10050e828e8743a221b680dbc0dbf036c839980e0006f00415256b1107e12420db286dc436d036e81bb60de602482247d08dc08fb127f04004248a2318118e04640465024b80ed80ef7077d23bf80f040806020282498125418f3077722e3c32ba8a5b0f09195b4342878482f4231d91b2e8d9a468701a281aac06b9035e01b000d840d9f036881a500be2860c0c99064d80ed497fc0ca2864d43bd464f414740edf43c2232bc320a85a906dd103382f4a293c0a520784476fa1db9195e647a0b525a4e15dc2dbe11fc20aa188c2c5e0bd08c9b060f0307c324485a90c8686448199c8bbb033882d19114e0460492e2562c88fc1da92ff8184902d499148623032fd0e828e87436d01b781ccc070005fd2267cad646434194c8b6e43c221768320a9102179d0661467781e11320a8dba074704401249e44b20bd28734074302fe9197e8605197d0bfa436d0e6685d382b58179e8e5e472fa1b681b6e0720072311aa842f082a82f421e110d0a18e72cc705e946ff81cd01d0c188b082e82fe9195c32fe0c180a5b0c0f031dd1b2e86cc46cd2366d1a1c06880345034580d200d5606b501ae40d7806c003640367c0da20d1f069d81a900d520d9e06d5834780d2806a006b381a701abc189a424302e6c15ce18b524650741474321d110db40dba06df81bc40e6006f005e5a247d1754493a10dc98a90c57818452fd004d61dbf05e8464d8307c314604e44264076e84e3814a00c22876e464d98a3851d0edf8325011c0197c849043a2236fc3784247d1cac86da1bb705e943b525ff030ee0778458d022680b5018870819a36e81bfe0734074302fe90bd295ac482e83058330417100ef48aea0bf7833390b4288a702302373d0dd286da06dd040591ccc0dff04c795ac82e40615015ce0b0745b7818450ef4985e06672321c2ff40edf4657861940edc8529028922a78a5d41928197c90b84743a1884133e06de306f066205dd82d190b408456427c81640163c109d08ea14ba82f42326c183c0c1f091922c1d086c182906672612430903b7e149e28de146c0ca645b721768306614ba454f060d90c840645465f251511d0e90b244c781b780c42070009d90ce6428902c988ff415380a52076e43228192819cc8cbe42e883a1922042f2e0cc406780643816810b20182142a7014a4984452e9153c05122f890c560bea05d7818ec8d974366234380d100d5606b501ae40d7806c8036881ac0199c8cef0bf781de90b8817f703b525fe8300a3b7e163e168215ce0b0742b3018b80ef08b1a02d40490d24581686152e0a9a29750a4f02a08327851d417a12fda0edf42a0832780a3c861008440b078575019385b7c2b9c160e97e8433c0421c2d0417a50c228b6f04d381de9195e08ff048fa376d0de086da06df81c280e1c0e6603a20149117f48cbe43248a17862d05d7818ec86cc434401ac00ad40ae7160f0ce606778cce863ba47611b34886e43450d1e82ea0cee85a32168108ac859008ff210d809720aaa427d04f287d381da0bdc4598c2f441f88bd4c3168667410010bd0975e0841031d9161e8b0e46cba15d01a1c08174361015a02f8c3fecbcd41001160e84182c57054009330400457385d7818ec8b0746cba10601a1c162b46b5108782f425d602ecc0f5703ff03ffc2f08178d0954831dd24648d974573915882f421b451b4c8d0e034501ac81b0e0b0e457385f1820025dd9255286d146d3234380d1406b2034482c3d161c8ace02b405db03f74100118ee923248ec2365d159c0568068701fb90d0c05a8040ba211815d611cb1fcf0568253d176002f4218b00be286c248400d878baf02b9c58741ac91ace8d0e034501b441b3441da080085e84b2f83d5c0ffc0fff0b9ba4aa50da286d246d3234380d10068a03590365c0d74068906c3845a01e4e85c90b49a16a00fdc904102f8a2b9c0c728b07458f81060b12c105840bc1001092285e84b7305be818ee8d974366236691b368d0e034401a281a2c068606a701ae40d8406c8036881aa41ade0d7f0363036781ace0d5e08b4033391e4e85c90b49a16a00fdc970302f8a2b38160e8426040ba1058105c082f05972301d174c96610322212880a208aaa42a08a16820022b9c160e8418040ba211c084a0b46433c0611820025ba118ec8d9746cd234380d14068606b3845a01e4e85c90b49a16a00fdc8ae70583a1060b1644fc4268417a20cc416c6062d810010bd08c7746cba1b311b348d0e034401a280d0c06c206b781b181ace116802f8a3c9d0b92169342d401fb9159c0b0742130205d082c082f0597219c8603c1001092285e842f5031d91b2e86cc46cd234380d10068a0343034ac0d4206a506ab01ae41aec06bc03640367c0d320d3b0352036ac1ace116809b602d581e4e85c9062d85a4d0b5007ee457382c1d0830081742120211c084a0b464308a5a31152c0539053701265264c0bb7194d1033492e236e808dc06dc06ef05128ac7c2b9c080084914583a1060102e84240423810940c229672065322db92c568bb702c802c7809329016427923399099889da450f827e91534253e2cd209fa099ba28dd13b41556427921438164c339a09228540053f8126513b4044c09e505f149f886c28248a25385d3415440aa4054e0b2296598819a452848fc10010bd09646420b01060105e0c7646cba36691a1c068a03610359c160e8ae702f8a18b08fec3e19149c1ef227c259122c7445a208008f5703ff03ffc1e4e85c90b1c82c1d084c081749f88686820022bec2bfa16234b16015a90fdc8d5f42d402e9c23928d0e04231160858f8100118ec8d97468701a180d720817442385a18200217a118ee8d974366234380d100686069581ae40d8406c806cf81b440d3206b006cf036ac102e85f142b52211c084a06114248a1685168c8590058f019e0199c8ce64322a2938143c0ca644a782edc24cc10010bd085ea056704ebc0fdc881742d402e9c108c4726080285e942482376d0ddc8dde436d036dc1b7406d9073301b840e220716041522fe9157e915f08450cce42f421b451b4c8d0e03450365c1b0e44be0bd28c6a05df825a8287809db285705e94330a31f80c8016ca0bd28bfa44d3115d8200a17a50b6485b143050570c12b4883e02cc05718330a33a814ec326a09ac17c60ba819c20bd295b60cc307414ada112d84df8bfa8200a1b701bbc4f1218fc0c7f197d0e8643a2236e81b7e0730037802f390968247e20ba13b2196e32fa2718247e2086124214b60a5a1e4f0dba1d0d05e942fc817e80ffc8791434282e6c20668dba036e03778123e849049e72562c1b9e86ea436d01b780de2073109c3893f89e7091f85cd90ea82e2032bc5bf412a0a40419851b9e86ea436d01b780de207450717050d049fc216841542ed866741b681b9e4f3a24b8891f425484f390cc286ea488fa1b780cec453a0db206f12009040142f4a373d0dd286da06dd01b641ccc0dff04eba13b1099c099b05fd213804154100122d0116b02c222b3c16ac0817423c02dbd12348a4f0ca5047024bb11d00da304004248a279909e0888713b5064a16cd0db71b6d103a4945053401b7406dc06ff839380e5407342a6f0bcf49b50bce8330a31a81556067605e7a39790db40e0f073b129d8330a19c10a901530157f06614a70054340ce08548055fa548c2a4e8e5f4398a36dc0dbc07110375014f912ac1186179e8bce425602efca70c4a0414ec093f488f81bc524f60461436d016b01b8e0e5e05e7a10050bd28ba704532206c1076083e020f02d990c9848d2080286614a7d04b8429600bcf433b0529d175c0abf4378a1b681b8e0dcf02302118509fc1376114d0a77145f0bab05e7a39790e6286da036f01bc40dd404604230a11608bac10050bd28c6a02ac034182004874649ef236dc098a04c605f781c201cee4a76297c24fe29b292e10a5805031179e8dcf482714a78330a19c10a900abf429e0447c25c250321b740dff25c3074543a421b681b7e0dcf072f01bd0818419850a900cf7033e027fd179c90991c1f066142a2832aca1cc11e451dc1bc50a7c86da0e210b8f0fa914580ed504004248a1110088a13f20dfc4b86080285e9456381590949c39790e6286da036f01bc40dd44f5615ac0ba7166f0e5e179f066145d7019d8281024fe14f651120dd213e542280461835281b44199c8a8609f9049148b582aa914fe0542050b0126508d4144a099c2fea0d1c0d9708b6086f820021245118c04640a2505c9092e240e908dc0dba06ef0247d11f4147e449fa4808801412a8278c118608dc144a09520460845389fa8200a13b113ae841e202905e94635146782f4217a518d406c20364017c50c180aea0308a269c09d089d7460702fe9188e8e66436d0e6e82f421b08132c17c609228531142d14224374245491b6e05d6022813f2820021245118c08c7122f04004248a231808c814420a0a31da0cc28745074b940489baa2ef88f2c1ba9223e86de02ea114e841b891b85358aaa85d70cee8248a34ac1aac135d09330e2a481504294200c19850e2c0e8e0a018abf870b0387c142e291a08d412660ce08549157f0aaa46af234581b3631da27e234ae127e895b235d050144ff230ac633435785554256c24cc4514127e8a8f089c93928a0a840186ad8aaa86af234586cdc50590c5c0538063ba365d1a1c06a5036893c8831711f5823021185115e4836199c93f10da313c90da305e946ff81cd0918c100508c0937a0457882a854781160157e938e08c10cfe0ce10a7a0ce10401421f021d84154343818b60d9718ef0e8e09279100836ca1b710db40dba07150440109582afe27c01a821bd6256a1a1c0d9718ed06a448288c778330a12b014f612701797105409210458096d08da1055046e092106e906f31296855fa29dc3384359d0d140d9a18ed0745474721d210db40dba06df8373c0db806f40200a118108c288af022c1254848fa1241080284604230a10b0107620aa1a1c1aa22116333a08a211860dd4922e179f091f4248211f082a41005123e8490423e102084b58198512ce0549048fa376d1bbc86da06dd01d140e60067042ea0bcb884f85f182f421a191a2e8d0e034601ac81b2e06c50583a31dd0c0017c6108c20aa08f80459096d08ea04b3028ed134e140a0bd288fa0523a1489185c32da22588dba06ef0247d0968096705e722afd0e648dbf1c5f0e2e436f06ea84b38abf82f4a1631270c060417f504b4179d05e942c4a309c2c641b650db886da06dd0376c1cbc0de6024824cc05e7c1138230c1241229444021b6e37fa083c13a20cc286dc48f2a36e80bbc0de6074704401249e24fe0800886b2671105d24d305d1165d062e09e50e3a438f238f90db40dba036f039980e8a07300743931a823b0150051bc205d11de122a0d140da625530f3b4623010050bd284c4026283ced13ac85cc037f237fd0e0086da06dd01b780e8a0730088023a1c997c17a10c1c26da0c58456a2352122a0bd28dbe4997236fc0c40061e07358bfa83440d5784338817820021a18264c8424102f0538155506864687068e8255093f89348bce836ca1b7123ca86da06dd01d041d1c126922010d4e06ab0142851bc1a190d128d0e03450365c1b4c12a90c710a0f1ebf1311080105e942e602f3d179c9269430f018805fd419245fd4323c95c41a18247e205e1394840042f4226a8210a05f1491b0817826609e682f4230d8962c12450d848d87468701a281a4e0d2e25e906c246c3a34380d140d9706d3041602336428a0bd086250c75049948b5823b848d42b985b7c17a1186e061a0be304914849818e50932916b06cba1508176e08ab04771290834d04b286478cee8200a17a5098804c509d111981a7f11d01a570471044d895a82f4a198519560cae033822fe91d1c8dba0e6905e117970661436ca1b710db40dba03a483a388f8c1c3825688caf148d12001c75061c0be30dba1d1d0661488022f3d1b740e5e487ea1b68191e07450ce10b9b02e60f1a86558670835281b44202e333a1bae070e048385228330a24fd12d40bbf022f219c11756229a159e205e0d00420e1a1c1b5a1b9e06fe253912000ce1093f4379236dc0dcc116a137427fa0b984a3a0ae8205e18cc27fe08c0846144eba13b1114e044a24c3093f422c0460862389d787d522e3c947411402ce412c91a1c1a6a2074858946dd071e85df12338715238b91c5e86da036f036fc0de206ea03991030824d0116008c086ea488fa1b78931c19850de286f4436d036fc1c540e5e03a402afd179c8a7702ef067083170c778330a29dc0a2c067046558cbe8330a1981197e8674033e067084a784998717029dc55fc263c134e1017080b0cce82e481241229440ea133e2fea1b7e39ae1a1c351e080286d90378820a9113624fe157e8a8e0ce111d6165d0bae0ce108fa127f045802a2824fd14ec2afe23a031de1b7406e908c30a5a21d50ddb436d070e8330a4725242a0bab0ce1040042f421a940d8405f14627046e027e417a10c4a18e20992272e0d141a8222ba2fea175424fe226431de09d8915d03110bfa836f073182eb1152824101985114e046046e7a1ba10db40db70378837b80e400745072302c6c20040b3a459ba11401756111f449fa19c10bc4422a08028745474721b681b740dcf036e01185113c20aa179e909a0ce10c3f17f50bce45df093f8330a1518151c093f433821bd11b7e1d220db41d160da2466e099809e6431c24144352412451a5606a5024ca15088bdc47cc63bc33986674468836641a944fb433b8338429bc5554126513be08ab09f9094715550ad605d391de82002425840bc285c523c36dc370c1b650db886da06dd039781d1c417e2330333a16ce91bc43942413883741d710b521d86161e913118ef06881adf08e6127f0a9e09e50546096d116b48b98d2b86870d978687034ac8b5c45ac48dc267821142e9c170c04014880236e80db8082a444f011851b9e86ea436d01b780e8a073121fd110045b3a36e839543438693c213c4fb42a180c708d9746cda34381a2c0d2b06af045ac555429bc24cc24fd157e91030de30b1b166f047609330dba0db90491434b034ec0932846a09990688035204f08248a1508152c049942520ce6862d8cce840ba23ac24cc3438368c12450bd08625062703b180efc0bd607afa18e11b2e86cc46cd234380d10068a0343034ac0d4a06b0034a0359c22d0116b048d2246d22e4049944af012b827e4205d11dc04690933068c0da906880da50450127f06d14687116d8200211a4102e856a0214858686cb8169463b412450970096f093304004433021a840bc17a50c10060a19dd082a421709fe8343081782690134429f417a509d8861409d106c20be309db13ff05f1468706c286870d568330a31a884c4317867741ba9223e86de05d581cc45e7c10b048fc36e81bcc24fe1b74377a0bd28c2603090cfe842b84608330a1bc50de886da06df838a81cbc0748055fa2f3d179c8bab2215096b0884a2afd17560e2f45e7a36fc39942c391b34868a1acf05f1462b8c778827093f8330a37980e2c0730074704401127e8bce44b582efc157e86760ce11113157f066146e7a1ba90db406de037881d140e62093f433822efc5e7436e8374c1520338410050bd28ac7056501f590bac0bcf4850059c833f06708330a2efc12d60670455fa1d150db438aa1b741cc2177e19c20e600e8e08010bcf82f4a1cd01d0c0bfa465f23098330410050bd287e207b323e191fce882a45fd2151413740482032d0525834290dd8200a17a509880ea6076d83cd80f440f0e4284821fc207484e846dd0dff8200a17a5179e8e5e472fa1cc10db40db706dd039980e520e860330232f9184c0bfa456382b2c2d841245112c0594424ca2cf8167e0ae602e1225bc217e8a97048784b28248a2aa912bc122a0a70339a0800842a02148a378657842c865f419080c940c0744cb076e8200a17a50e828e87436d01b780db20e66038002fe920ba09bf04eba10e410f420aa159c2cae20b0108318ef10841c8d0d8743450da682a7014a40c8a339a0e8a86da1cbd0ce70c610db70e5305e8434324240841417a11a56907c468701894814c17a50c080c0f0cc10a8613ed0549096d06394317056a858f8b1a858d05a1826a09ca86db8e5f83408cce834321a251a1c068a06cb8369883b434ad1a5e8d0e03460365c0da81058066721a0463b412451f36126609228f970933105d09d3097704bd893f8378a37990db40dba03a081cd020ba19821bb68dde436d036e80e8a073008010bce83240bfa82f4a1884187c2fea0922892f199d068018ed091f4248223f811be20aa1b2e8d0e0d7906880d99062e0c7308aa102f06da0de305f1440ba1b150d18345e080285e94270018501054883f09d904aa179f0c3f13af0c570c7306da06dd01b641bbc082a447f091f874704008819c10050db80dde0415211f848fc1ba41bcc07300230a1181179c8bcf44b50255c49fc1b6836cc365c31cc29b8149c2aaa080286dc06ef0247d0920847e046f082a837f21c010db406de03788377c127e88fa123f0a8613f50c5b029c09e684df082a8200a17a5133c099f05fd239990e688e6b436d036e81b7e0dcf06f3036f808c0893f4457082a8330a34180d0819c2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19818 23913 == pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19818 23913 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b61 : f 61 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 96, 110, 113, 120, 123, 145, 155, 169, 193, 206, 213] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 48 ||| pos 55 ||| neg 56 ||| pos 60 ||| neg 61 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b48 b55 b56 b60 b61 b72 b77 b84 b96 b103 b106

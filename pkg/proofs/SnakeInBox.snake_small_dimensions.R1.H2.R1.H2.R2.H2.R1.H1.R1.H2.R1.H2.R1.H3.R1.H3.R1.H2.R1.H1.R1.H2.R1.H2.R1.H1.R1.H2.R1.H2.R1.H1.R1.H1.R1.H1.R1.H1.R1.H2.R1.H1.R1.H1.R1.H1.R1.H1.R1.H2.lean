import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 738238467)) (.fork (leaf 1275109379) (leaf 4496334851))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 78624276406403)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 1171471) (.fork (leaf 43431850270727) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117108525670533)))) (.fork (.fork (leaf 122108149311589196837830788) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 18143619768329) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550660251) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 18144022454287)) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 95119098552453) (leaf 125905692598437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130303739076749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904807) (leaf 105015105904783)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490087439629828242) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730988573316399126) (leaf 135802505322663)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 55530505150469)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 48933166964745) (leaf 48933166948361)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))) (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 51132727140421) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)))) (.fork (.fork (leaf 114912724033677) (leaf 130306155323533)) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 52232238784527) (leaf 52232104534087)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 134705007206611) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 65427317923927) (leaf 65426780905495)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068499) (leaf 142057860602721072089546950)))))) (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 105181121531399715726983244) (leaf 105181121531399715726983196)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 141302345490641) (.fork (leaf 141302345474265) (leaf 141302345474257)))) (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031237) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 149311710749391465442230478)))))) (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 139104664461525)))) (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440393785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615723)) (.fork (leaf 8523833451) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337)))) (.fork (.fork (leaf 4309257) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4211031)) (.fork (leaf 4227417) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4243821)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829))))) (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335307) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 136353133035596)))) (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2b0544836cc621135c98bd78972610020c1d0b40826cc7ca20db304018acc26d930c49056282e927593164505d24ab2610d608229964c20047e4216809e64c30742c3a1e1d048e83474163a320914688f94419120a891c2482004171209010678823c46d121ec9192485f8c3cd6096b06b5836cc2f6608730fb5827ac1a9633509924c3074178616dd1f848adc471120be29c24c2004171216810b8887c443f1233311ec4898c410e21f6b06d982bca7b1317e30f35835ac1b6608730fb582eac3e261f0304a14ba262ef20a049b44c200412020b711a844aa262fd60a1b0ff58586c3c8e0aa71fa0492265d621f129c44c7c4c2f4608eb0bd9859aa7e130d6b043982eac466127098bf18377412d617b3065548c263ffe08170bfa8245a6a130b891be88312272130dd5120887d0a62130af30438484261b6609aa9f04c79ac2ed60db30b3987fcc2fe630089904c200417120c81055885ac410920d37045b8c6c260132ad1054448026183a09dd0f6e8dfc62fc627f1978887d0a77e3174b0b0a4afc617c60cbd0f35836cc15552df18556823344be32c610b0d8286c16820c51045882a6c13361feb048d8229c168e24609178c286c16813cf1841185f8a59e308f112784d3c62f460be29278c33c42f4538f184008307410aa08a104ce832241a56277186d9827ca76e30b21069c4adc62d8a094304d585eac1b660c730ff982d2c55a20ba498b8c82c41515217186d98f9c615160ad89738c99842d3536718bb8831224ce3161b050d4e9c6183a0be30bf187cf416460b3904c58362c1b6617b31598823ac71a13fb184d987ecc1b6608730f358acc419d62cd091d8c3074198608b70bf18a5443cd60db304d94c6c66ba2088890d8c7c4c16461fd29758c36cc3ed536b184d582eac1b6608730fb5835ac3e260b2305f14d2c62e5217389258c5a043ee228b18fd883122616309b31058c36cc56613f319598836cc3fe62ad1122883222566309ab04a14ccc62d8a3d309198cd14418393d31860e85ce413160d8b06d985ecc13561e6b05958f1425c6317e30b6e826724c630c1d0b6e82f0c68621f129118c7944153608b09618c5944119134318b628250c2e7209ab06d98262a40630d6b043982eac4ba137d1860e87fcc10160db30439826ac3cd6172b1e284d74673a228d092e8c2bd42e8539d184f9837cc2fe60db30439859cc3ed60bab0bb58f34255a30b89063487ea418913cd184a18b34617c617e305918e34614a61f129468c307413e63091060e85fcc48a216730b6e85dac2fc5335185c487b2413920ba50b6287c4c178630e094a8c20042cc217610b404f946183a09b30539836cc2ce609ab0f35822ac78a317e304ce8d1462dba09429228c37cc10e60bab04a14c14617861f129028c21cc2e553f91850e830f44721379184008218412c2168095c8c2fcc18e616ca91c8c58f43da53d9186ac85ae413b216d892c8c26cc2d013991860c82d1253230a1d066c826f41ab13e91850e8b24419ba0d9906ac823642fd20abd0b6c87ae259230a1d064a8206418ea0bdd066c4c246133a0db306954fc4612862f119008835aa6e230c73064549c463c260c431a504ac4613061ed29988c266c41c2091b04d68d446168e081c9288c586c2eb608c89488c586c2cb531118f098356c3eb61feb058d87dec3c8e16a70bb2820743fda09ad1d304d04613aa241185d5821cc1595281184ce8220c3e852011843982eaa7fc33f8104644bf863cbe1e510fa749f863d7e1e510fe74af863c26175b067d8351c154e2c61046487fb41752176d0bb285b4c10a52ee186e7879442d7d26e1852885944199d2ae19fe0822ea65c33561045882a6c13361feb048d8356c168e22609870c7c0c16a520e18f0982a6c13361feb048d8356c114e0b4704648214c2eda1fec9ab0c32845d4125618b0d87a6a72c30a1d0b72827943cbe0dad040e8ea8410e92661860d85c1a74c31e3304294a9862c360d469930c5db410a522618464836a43fd92c6186a382a9c48c32c01040e4e186143a16e90f338315c3c1e168f05db835e42c222a8106ac8586c12753da1840082e242d020c490b90821a43fa131a185ca82a641a713ea18f708ba863fc20b409b50c5f94196926a191a087c4a75433fc10b834aa862e560873067548a863f860b529e50c229c59431feb0f234d2862ea60b829250c791c62821feb06f0830445f813f21860e826cc664223c09390c30743fe629c11990c36cc100635009e90c287417ba083d0b09494862d8a0d389c90c8d042e8637c10592823ac15d617b306398362c3d1630409910c2fc444430c250bd44f0861002340105c44d08610e61fb29210c200418c224409410c306c11753021856c85ce240430bed1fe0c306c128d2fc18bf582d026f830c1d06a185d0c100633c18b9987c4a478309b30fd98b7061b66087304d5833ac4d8129c18ff98302c1b66167304d585bac4d8323410f8985ccc2e8532c186b487da411913cc1853482644106134c1862d8596c3fd6161b04538351c7e832c010ff64bd062c460cdc9ba0c287413fa0afd066e4ad062e661f030fa148d06166617429ea0c26241b121ff112a0c59c41681394184d5836cc2f953141850e8791c1a8e1feb0b0d85fac3e8e165b049d833741b120afd11c08236248830d610b404e10613560db306154c10615b20d389020c2a6c7f031feb06ad4be06133a168113c0c22ac2ce60a7295c0c36cc3cd60be291c0c28743f3209bd05a082f0419b13981861482072530316fd046c4c60611060d4290c0c7fac2c3617eb0b2d82d043fe209889540c2a9c58023f009140c596c1276388106c482f041ab13881850d8596c168217f104c44fc063d36175b06a389c0611621f311580c7fb4103a0da90514823225a031feb0bf54d40613560d429280c22143efa16589480c58ec1a761feb048d8356c3cb608c906f882622540316c50f9c4c80617320b409100c23243da20b409600c90043c253401940085a0248030cb30b598214a50031fb304398202c1891) (ReplayFast.packedGroup 6 0x2fe58b56820726fcb098b0fb58819277cb1f31045882744413123e597d287daa7bcb0a1d049d8331c7d3125e5855685fb273cb1f3110a28c79613a20b4090f2c7f141ba21765166287cc24dcb093304294eb96128a08529572c26ac3cd61f43052985f8a59cb0c1106f082d0249cb0aa71c72c896458c128e58bf482d0261cb16290bb24839619b61e289fb2c7c4c19061e429bb2c212c3ed609f90f9187c4a66cb1e130b148351446b20bec9ab2c37442f512565863882d0272cb17e906ac4a5963d36175b18ec485961ba208c89f32c2d045ccb167106c44d9961596087305d585d0a54cb1f310458827441ba22a589632c26241b1224658f98822c415421ec105a0481964a421f129fd2c794411612fa586d98de961356174293d2c266c5532081c95d2c2624674b0d8904f8895027b4b1e130b548309413120c5b0b2d87fac2c3608a706a38da9610a616ad05f64ea9610021e6b06b582dac1b660873063989092494b2aa104ce4e296183a09b30539836cc2ce608cb04d5822ac15aa1f430f6e82672464b0999046c4f49618420b409692c28743c260c43048182c0c173a0c5d06f787a643d721ebb0ff58fb62544b0d99066e4c896143a0df10502820143f7a0b629212c26cc3fe608f30b6585a044842245904ea85c843fa13bc58b8282a8c17c533c59ae28373a478b0c51053a8b9c4116135c590a2821442d3628210b1c4c716186a0a7490e2caf842c36165b04c487aa42d521fed0bb288b162e8e0b1b0b7d4b31615f6091b04cd493162d5217649c62c7aa43fd928c5850e82f543d7a1fd49fa2c2dac2fc52f4596008229c2d4e1feb058d8316c11b61f5b04648254418e21e290b7683622628b0a3d06c14851610a208b09f22c362452222c609b22c784c1ab60b5b0ff58306c3ef61e4705bd85d943fda1e3305124a1162fd60a1b0ff58586c1536175b04588294411912b858f098286c5512161b06b685d6c154e2c61112c82322630b34d904004861610021f6111fc4ba1617c61e6b06d982e2c10960b7904fc48a166e823d589e42c201c140e0e070ff58586c12361f4704538351c2e4e3d789b82c5dc4118a1ef89d82c7fcc10160db3043987c2c2e5621790b2c494162e1e0bfd050e85ba43dd2170f0fac830b44c0b163b049d834ec3fd6161b048d8229c1a8e2c610b93897e2500b0c1d059e83262400b37110b2c4ffe6143a0d1b1cfc82c6c3dfa0cfd05638337247f31e610b404f7e613660db30f394d7e6185208c892fccf5643fd939f98bf58286c55121feb0b0d8249c154e3d5916304ebe62cf209790b274cbe61716084b05bc87be259f308c906b68896249f30801059587cac115617b30639859cc18961f8b053985a0416f208f10f7c4f5e6143a0c2d040e87fb47ab22979867e87bf419b92179860e879f442712e7985c4834ac2e560db30439827cc101627b89e3cc59cc1156099c9a3cc26744f0229509c3cc5d943ef60afb0ff58246c4cb2099b045849ee618922ad10fb88322267730c8b11dccff6419113db9860e835f42cfa099c92dcc2e241a56172b0455836cc10e6167304f98202c14e60c4915688a5443ee21708965cc28742dd21ee906ac4e2e63ea21fd0945cc2eb44e7130b99a10833aa41730853066e82a9c2c360cc6939cc23b417d93b398f0985fac14361feb0b0d87a9c154e3228929cc21ec54721e6306024c4e672320806909cc2df413393e398b0d82a9a5c73162d0616835da4c731fb30b404e8e644b21e28951cc5e6c10f6160904024f0e6166633c0961cc36cc1bd534398ff5858ea4873391904294e0e6132a1f7104ea8ae4419113fd9863982fca5fb31fa90fb8832a43c16090b06d985ecc13e60bb314a8832224bb31e990b5c4e766172a168094ecc7e0c3d7131d98464837443e613ed98b1d85b1c6db317fd046c49b665532099a9d6cc22c45ce20874996ccaa0417aa161b05034b36616da31989a6cc2d8414c225c91fd885a0261b31f7b057d85bec3fd6091b058d8356c13361747138048d661ada08529eacc784c2c260a130fa98e5661866085294acc5f2418913159841a835d242b3087306b582f8a5cb30d8914888aa024cb317eb06ad8a96616821f91046448966175a08529e2cc84243e852c598b0d87a6c1161245985c4829a410d20c48982cc5a1470c12059862d87fac10f52f999a60826226f3308011db885ce277330c1d04018250a67331f75067a820d27b330bcb0b15832b42d6925998b2c821cc1115299994c88337263331ead04644866668221f429f4cc336453220dfd066e49a66139a171505ea4aa6612360b46994cc36b466212299867a82a0a793308a7055387fac2c360a9b050d822c441330c5105a04fc66103a3ca104294dc662dfa0cdc938cc7fb476330b6d04644ac663c260bc50be28232410a635198fad82c6c2d4d39198ff58229a52330c1d1cf48b7a4403236e90501878742e3a09431bd4826ac17560db30439837cc19120a890fd88aea24033080105c485c443e220b1706008240479923a291f888e9c25bd30c1d040187d9c6dd139e98400830741c021701068e87c74605136e984008d74419120a8911b487ec4799237a91fd885a043e420d2113b48eda43cd617e305298ab224ed32b311db4c36cc131633699f3882ce246d32e691ab48c5c415b1356990b48354c15b20a8b06d98a8a242d3222910b88a9a25cd33ba91a34888a44f522a6984a5879ac174a17e30b628e34268d30c1d06a98aea41b66086b0f3585f8c2dba08229bd4cd6a44b9127a986d98aea2775320b115d4c2e243fe6098b062482b14696135a98400830741602170112548200c1626094304d582eac1b6608730535837cc1ad60c89167882f8a49530801060e826746ba20d2b0595832241b6617b30f90833c411e20d210f358362c2cd62a011a784e4a62fc61e6b04b5836cc2f661f6b04f582d4c3e253a298bfb8c0a254530a4b0b224c8a63da608529114c2e243ed616eb06d9859cc12960c0b1b644c0a610020b89060e8d72411020b170fc4826746ba2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f3106ad88592690708a70b5387fac16360a9b0f2387d6c4e012f038f098209410660c330f5c87fb459421eba9e81c2734167d2d0384e6835da6a0709cd062f4940e52060c1c9c81c2734147d290384be829f4133921039ade82e5a7c0708a7055385a9c3fd6161b058d82a6c14361f5b15324b00e10020b890b8887c442e7128038b1d8b2e260070a1d0b7287b947df92ffd8556829d26ffb1e4705a387fac12360d5b04cd8a9927bfb1e15055687ed26bfb1e47040e497f64462164e9cfec35147a2929fd8f4d8a59443fb165104584fbf614be09cd196c4dbf61b663afc937ec7fa419b93afd8f39826ac4ba20ae0917ec266c3e613cfd861489e94116134fd8f238bf9249fb088313f04e3f615b237e4947ec86342f5e2b7c907ecef942d363311060d836b42ca220e495bec307476ba17e30f35825ac1ad6176b06d985ecc10e6167304d982dcc3fe60a8b0f6585f2c3c560d2b0fb5837ac2c16162b065587aac1a960bab0bf98b6f4162e0d370b8e8ee6455a21fb9043c8d0b25b7b31bd1ca64d6f610020b89055885ac43e1131bd860e8355c6bba161d045e87c641132273d04a185d0c697a1f6715684d2f610021f670b408b0f411821f09047c82e941aa62298939ec31e43d4a1f250fb38200417121fff0b408b0f411821f090bb882bc4189216d117468f0f43e26096d04a98ce643c853c3d84898a0f2587b0b891f04832243f623670941ec200417121fff046087c242ee20c490b688ba34115a0cf50f21824d41ae935dd860e826747dba1fb9043c87a9468593edd8400829643ece2ad11a1685c644b921f451b7482b0411820ddd0f8487c0c15b216f90f898ccc4468216750fe94ed764c5a306d06ab820047d3a315d1dcc899b417561e2112cc4c57610021f6711ce8f17455a2080b1d82821cc3c420b61131c4f1761002285d0f1087c8467721658942ecbe741b661f0b18c2894025f3b080104d982c2c2d02169905b08a462473b0801060e87cf47f620b1905f185a0416d60b6110024fa7612321e19068c899b45fda0d25063487ea45e3a0db30f858940416c23c210b3382f9c6a3a0b66978ec2e2c10963e6d05bc87c8c17c60df905b582c244009351d8f0987c2c3cd625011de287e8411c20967050b8205c46120acd1c8682a6c13361feb048d8356c114e0b470ff68207416da2cf897f6c200417122ced060087e2463da0be30b7c87c8c7cda0db304f98c4243e1131ed8f35825ac1ad60db30bd9821cc7cda164b06a58244c198a3ac89676c20046eda0be30f3582dac1b660c7304d98322c70d9376d840085be43e460cf91f36836cc13e6094b064482e9416c21e530b408c2e43e253e6d860e834ac3ed638b49336c2004162e3b9904d582eac1b66087304d98222c70db168105b08940260db1f671ca68355c12de0c1d12d68ab443fe60db30f3582f8c3e7a1f23155a496b610020c1d1b9687cf42df21f2311568d7442e32291912e4823043e1122ad8400830747e9a0bc30b6e87c4c7e6208eb0f1085ecc2e160c989b96c2f8c3cd6096b06b5836cc2f6608730fb5831ac1a960bab1f16833146d1a1f129f16c2e943ca623310411498b63f7208790f52824943e4a0d5704b78df32685b08010f3585dac1b661673058585fcc531a0c989be6c200417120c1d12a682f0c2ca61f671ca68fd3417c61e6b04b585dac1b6617b30b39826cc3fe60b8b0425834ac2c1617f305bc826741bf208990bb885a045d1a0c489fa6c2004183a1f3d0b7c826741a560b2b06d985ecc13e6170b122649536529a394d8542826ba529b0801060e8a1343e261f6b0475836cc2f6609f30f3585c2c17c61f3d0b7c8913619321e2106444a136183a1f2305f1879ac12d60db30bd982c2c1716084b063582de41bf208f1064c858741045298d8f1087c841911218d86ab87d9c4d192e8d973a820026d1b0a5304a149a36183a0a851b06825bc135e17af05bc82e2c2f161f8b06d9821cc18e61e6b067587cac2fc60be3065187c8c7169230d8f098229c174e26e49a86cae1416da2a889c86cfc044ce239e49886c266c41c2091b0b568d4426c1b28b50fdc87a94124a1f2504b782004183a20b504d787fdc3f5e17af17428793c105e0ca30551829bc79ea17e30f3585dac1b66167304d9834ac14d63765197c85fcc133a2cf10f8189c242d020ac10b6082a2279eb0c1d155a883d41b660d2b1bb282f0c133920f5840082e24183a09f305058e9d4133a0b2b0b95893e42f6608730625833ac6e0a1f1306248594c5ceb1fb10be487d0415113a75840082e2417861f130475833ac119a17b304398312c2cd61fb31b8287be418922cf10b4087ec415121fa114a887d0410de17c90bfa85cb47e02081d0b0d82d1c1436091b04cd8e792556b0c1d04058302c10e616730b9585bac716b305104ce4a2d612de3b35105ac244c135e0cc50f918ae046ec93b3584008307479aa0db304d987fcc10960d2b0fb58ab443e2609af0bd78b454148a3dd504ce8328c17c60bf904b5835ac2ed608f10bd9821cc2ce616810b0582eac2fe61fb1054487d042f92095304a14f75610020b8905e187c0c2fc627091c94825ac40120b3504e485ecc7c121f4b14a882b0414293cd584f98252c1356086b0f3585f8c17c62f5505298acc25eab1f130475833ac15d616eb0bd9821cc18e6167306c58312c3f66172b0f458302c55a21ff704d78c95415b20d39112a4c9563e8a225584178200417120c1d118a83124199209af1de28328c4d2a0ba5057c87c24191208c10fd08208c14de1faf0bd785b742d021f430610823d45be20cf5063749a5617120c1d0f6487ebc2f5e0a8904ce87e8452a216dd043787d0c139a17f51f80833d42c360c6f050d8cc4477c923159b82826ba7a2b0bad0f694b45617121ff304258dc14189129158fbd8b4047d4121158f09833ec154e3ae50bb2498562f760a7b100a4a85610a60c250bb2488561aa61e531bf84b05617a6341585f1890565e2217429c0ac36e42d720bbd0fc1480562ef20c049ff2cbe943fe5) (ReplayFast.packedGroup 6 0x318104ce836541a860ad50f1a82b046e6522db8400830744e36379b0fa1826ac1b560bab06d985ecc10e609b30be5834ac15561f6b0655831ac159629510f89827dc179a356b05fa87afc58b6099d0bf282b5412421681066085f0c1bb92c5b84008365415aa0ac10b40828843c42177506e9832f26f3708011d4d85d0c13560bab06d9821cc13660acb14a8827dc179a356b05fa87afc1b2a0ad50560892ca75370c1d1e4d87afc11062ff29e4dc2fd45f4a2f1a9a4dc22c41536169b0ff58306c120e170718e24bc6e13662951118949c6e183a091319f58b46c3e0634791a354b46e10020c1d0fa1826ac1b560bab06d985ecc10e609b3069582f2c19560acb14a88267413ee0bcd1ab582fd43d7e17e5056a824842d021f41066085ad42ca60ddc99f5c200417120c1d0b0e85d0c13560dab05d5836cc2f66087304d987fcc2f960aab0535831ac13d60acb14a88d1ac1b2a0ad5056085a042c420a210f1085dd4197a2e6b0b1282914189232f9053682e8a6ad73f01172c8586c14e20a1b0b2d8c43464c52e6b840088c4c17ea1ebf06ca82b54158238b30b1a88a8268d70c83103988c4a70d71f331e958fec446560913110a8ab941b660a8b04c58792c2f961e2b0400830742e860bab0bd5821cc18e60acb06b582d2c17c6173d045187cf419460ad5056085a041442372b05c482b64167209c5045485dd26e570b890fff82e942eea0b2904b648cae6d6217429e95c30747496254b04898b0545fe60c1d1004898ac2dba362b920a85f8a4c5708010fa18c2c413560dab05d585eac430a0db30bd9821cc18e60b73058582a2c13161ecb0be58592c1796162b0565835ac16960ad505f1824841ba61f230b4082a643e8220cb1c6585ad4106a0b751c7e82e242da217890b224e32e17121fff05e4832b241970b890fff82e9415b231a116a582dd4106a16b50564832b25a970b89069485b424a970c1d0f898ab941b660d2b1f36826742fc62f1115a04e92e183a1f6b0675836cc10e609ab0f3585cac5c621f429425c2a942d4a1e250b928becc5ee60801060e8942c3e8609ab06d582eac1b6617b3043987fcc1a560deb0b0582f2c2c560cab05658decc3e820ac104608330415aa0d9504ce8377417860ae31f368ec2c3fa5370b9f808a44413113b0b85c487ffc3cda0c490be4822b43cea0cb49285c200442160ac11b328f74a421727f304418320c7fe6174304d5836ac17560db30bd9821cc3ed60c6b06b587c4c10460b230b714ffce183a2ff384ce8be941a5527f38ba1826ac17560db3043987b2c2f960d2b0fb582b2c1ad60835056a830741b2a099d0f8185b743e2616e306e982dd410ee0b5105e6831bc17ea0aad040e89b643e612f738400830747f661f410560833042e8609ab06d582eac1b6617b30439834ac17960cab063582b2c15aa0d9504ce8a1cc1bba351305fa87afc2d6a16530be14a1ce110635131039c2fd43d7d3fb39b328deca5f6729b314a84dece10023dd30527837fc2ffe09f705e68c6cc15aa09210b408a6ce5f4a09b298d9c20043eaa30331d99892cc2c2a1ebf0ba582fd4155a25f106d9830844b2124b38f1a8e2ce1002174304d5836cc136617cb1b99c5a0414420d749d99c2004183a1f4304d5836ac1b6617b304d985f2c1a560aab0fb587d2c18d609eb0b40826742c2a0a210f10832f41aea17750b1a8374c45421f129819c2004183a161d0bf28e2943d7e168105fa82ab4184225f09ee9c20046f4a0db304d987b2c2f960d2b055587dac2d02092105108788415aa174306d585ecc3e9609eb146985f9462b128d3860e826742c2a0cbd057182c8c3e260c8305a9858d41ae92353850e8362418b60a5b0b2d87fac1836161b0bf587d1c2e361e7b067d82d0419ba17651cc88208278a70cf30b3987eac2e852453850e8784c12060b0304dc4814e183a1f6b0675836cc10e609ab0b958a04267270a1d062185db41b5221150b6c8e05273270a1d066e8286453212193850e85c34161a163d1149878a41b8209b50b4a48a4e3c2608d304914b24e11b217e904d082d0271272c610b568214a61270a1d1b898784a7e270a1b0b2d8ae926e2716c30f618304a76273741066c4ac4e498a09889989ce6041b1123139a898f44e3d0a168504fb4d44e143a1e1311098a78c2d861ec30f7b85ffc3d66162d1f808304c2c360b269109c28741aba0b5d06ff82bdc3d66162d1f808586c1436165b04c48362448ca3123054d8266c3fd6091b06ad82d1c718a08c894f1c784c6a462d6304bb820fc3d660dcd15408d20c5cb2161b05388596c164e310d04c487cc4155208c906ad87fac3c8e081d0ff685ab4121a085306198304a5ac722630f598b00413ee08a7055382f343fd6161b172c82a6c18b60a1b1931c9194131122639bd1827dc3f9e0bcd15408b9642c363123050d8596c684621229bd1c37345502161b050d8596c127631a30bdb8b96413120a71188689192634722a30f228c08c3e6208b110a285f64168216a106ac48a8e61460a511891822c42d360c1b0f568839261470dcd18868c364721a1f310bb2826a411920d5b1b2287fac69fa2b189a91c28743dd20bb705e68e18262471fc91e7e4848e55022e5910e28586c119228450b2d8356c13121feb054d8919268472e5904c4820a448ca30238f098266c41c2091b0b698d4424f8717eb06ad8880257870a1d054d87a6c3fd6161b0bf587d1c127608d9066c87fa42fd20cdd0fcc82d024d870a1b049d8236419b2099914724f30e2e9a094d0bbb4d30e11ca0ce5056a4e30e11463e6c9461c307419860ac305ff8378c3e6627f093a1c87942eca3879057d82744123622fc96a1c791c5a0237fc92a1c311c62862943860d8206a62870847062387fac18360a9b05ad8a9927487081d114287fb264871e13062185e942da6081d0f2387fac3d7617c714ec4810e143a0c430432832cc58020ca71f018306c3dd209e90f2e826ec3f8e29d89cc1c586c12762cb898c1c784c10a6082506b685d943fda1e450f23883843fd6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca713c38306c101e0c7b06024e0be6c9e2ecf0f598b004114e0aa70b5387fac2c360b1b062d8286c3eb60d8904c48cf1c529e1f6f13c38ffcc114616ee9767c7ffc7e9e0aff13c387bbc7fe61fff0451836fc101224cf84c48316c3fd60bbb043d8ba227e9f1e130559822cc10a608a7055387fac2c360c5b0b1d8286c198e314f04c44a53e604e388098a7c7ffc3d9e3b131ba08b24a6c9f1fff152782f344bed2a4f847189e1c7fe608a319c7832cc58021ecd065382a9c2dde0c1b0b0d831ec3c4e0a1b0bdd88e3a671f1fff10fb48e3e2ef21e4f130a8c89417322f4505a04a63e143a1e130fff8cfdc3eba09c304c982a5c19fe27f71ff982e24183a1f3d0ba1826ac1b661ff304c58c83c612617ff13c38228c2fde087f04048262418b61feb06ad821ec140a174505e283714119216af066487ce415a20c489907c249c3e4e1feb058d85fac1ab6095b06c482624678e087f06d18af5c2fdd27f78516858b477f6173e99fbc9bdc2cde1fff1f7b8e7dc4bef082d057f4e7de3ffe3ff30451887de199a0dbe9f7bc28b42c5a3bfb043749bde2cde0a1d1bdb87ba41bd239770407883dc49ef09890f2d8246c1a762cb8907bcffcc1b460c8f05f88b2e42c760d3b0ff58246c1ab61e5b0464895de14e20d889cbbc784c7f6e080906478ffcc2d461f1306298d1dc180a17c5113bc214c114e1feb14014d1de10f60a7b0ff58586c18b6289706c44fede1312205907024dede143a1fff17938ff5c122e0aff11e089e1c3dde2cb704c48316c3cb61feb048d85fac3e8e0d3b115b8ffcc1a7a2766915bc7ffc516e1e3e965bc7ffc10120dbf04518ffca516f080104c48316c14b61feb060d85fac1ab60bbb043d87d1c2e36203704648ffcc434e3e370b40831c47a493e37840083074143a0d3d0b9e8869c19ba3e3b056a85a0417ca0c21132c82d0410320820901bc2f145d113fd791eb8ffca5faf3bfb0f9f4df5e3c260893145c4ef5e59421fec95ebc37c42fe223c691ebc28743c260d3d1dfd8a65c3d460da3065187c4c3e7e0c7f06298a55c17e21ff1102b8f51c1b120853062d8296c2cb60d6d0ff58306c2c3617eb06ad87d1c2e360d4705a08232419ba0bed040c87c541452082094abc28743c260989062d8796c3fd6091b0bf582e1c3e8e08a7069d8337410a60dfd1db38336460af081905a04815e3c260bf10ff88c05c7a8e0b41042985fac14360d6d0ff58586c3c8e175b15734a65e77f621170f9f87fbc6e2e0d8904c4820241be20c7f0b5187c4c18a628970b0d8c05c710128978f0985d6c19f60aa719738214a6e2f0a1d062d8796c3fd6091b0bf587d1c1a760cdd06fe8336411b2081919004845e143a08a3059187c4c18a639671a738f05c71ce09889e0bc8f9c5fce16ef0bf8837c41682301785e0831c44a223de497f3ccf1c3fe2175b05a08586c17823de491f3c784c2fd60a1b0ff58586c3ef61e470bad82a9c10a632e70b77835b417e22ae79afc82fb265cf0df10be282324105217649a73c28741b1238e7862d8796c3fd6091b0bf587d1c1a76276799b38337276cf0d6d052a8593266cf0dfd066c8236410320b4105cc826ba72cf1e130577828fc10120989062d87fac10f60bfb05c38229c10a60d6d0be285934120a0ba104aa4a19e2c360a1b12324819e134209f10464830a410522da70b0d824ec198e3da79ba0823625b4f1e13067d8351c154e17651d3082fb2434f0801060e85cf47c760ad5056082752554f0a9b15e188a9e3fd61f471ba04b29e1b1233c704c44929e15fa0a129c53c232412120c710fcd8a50c16812f279ff9834f4410e161b0f4d85d6c444e3e2706c4826247cca39278550827c411921fc906984f89e143a0c5b04ad87fac16361f470f938dc1a444f0a1d0bf58346c3fd60b1b049382b1c6e0d302786f88a91a404f0c1d13a38368c3e26099d06418f1641a5533c78ff88991a478f2a4705a04f71e1852082905f685d94738f1e3304764a71e12b636c7058d833f43e4e0a129b63c287418b6095b0ff582c6c3e8e1f27066e87bf4142524c7850e85fac1a361feb058d8249c158e2979050949d1e3d463ff29da3c5fd455012b4785938821c19fa0a129ea3c229c154e16a70ff58586c16360c5b050d87d6c1b1209891323c2d0417e22a47863882322648f09270b9387c9c3fd6091b058d85fac3e8e0d3b04ad82d0476260bc106c449e1e19463ff29dc3c5fac14361feb0b0d8316c2eb6358786c48262414e20bf104644c61e114617231efd4fa1e3fe20b409743c2ff42fa936878f0985d6c1bb60cfb06a382a9c10a6082506b68c8842eca336504644c21e54c21fec9043c2874198e0b271b83c3374142617dd06094ac1e3fd61f469983c287412760cc705938a01c6e820cdd0b318284a620f17f90f1282fe27c0f1feb062d4b81e1b8a1e9911408586c2e760dbb067d85ae42eca16d90f228a4047b212807850e8ec4c6e821e3d0b094bfee160a1ef89bfdc2c9c4ff72a6105f64efee175e1f6719fdc7ebc65f523fb864187c4a7bf73a4b12a54b7ee10020c1d1f1d88f042e860dd504ea826ac172a0db30b40834ac102a099c997dc25bc79f522fb84a287b4a79f70c1d0be88c8ec697629bb0527837fc2ffe3e7b11bd8f0e43e86219904d5836546121237b860e87dac19d60db304398232c2e5609d510bdc365413393e7b84008c1ec78721f6b0675836cc10e608cb0fd98375413aa17e5040a8f6ec3d7d307b840087d0c4332390904d585f94102a0db30f5f826cc7b770bf50b40830843f2a2df1063f4a6ee10020c1d0f9987d0c4332390904d5836cc13660d2b06ca82674597708151cec4d2ee183a1703189d89cec3e662ff31f9dc30743dba3e3b06ea49cee183a0dff169d826741a562dc10b954b4ee110624fd0f5f82fd4155a349a989dcf8ec1b2a09d49f1dc232c15960db3043987dac175626c0991dc2004183a284b1c358293c1bfe17ff116d8f0e43ed608eb0675836cc2f6608730465826ac3f961fb30b958a54413ee0bcd1ab582fd43d7e) (ReplayFast.packedGroup 6 0x825285087a04f0c31f913c1056186143a1e13042998e843f5a1e293e508270453315fa184e08a6441ab21ff90bb155e86114e3d470ff587fc418b60988b5d0df28419ba16bd0fde82362c7431e1334908262418b60a5b0f2d87fac1836091b0bf582e1c108e08a7066d85f6c130e09a7069d82d0410a60a1d3550829c43f5a7ca1066e879543eda164cb550c2eb4a54272a18538878a2a5431fc9052890a8673267ca19fc88788c19196ca186ca825d299430b15066e5d2861b322980aa50c315419b964a1860e8330c15861ee2ac50c2004183a0ce50572825d2a1431e13051997c8281431f7b10c0833eabe431e1334908262418b6165b0ff58586c2fd60b870f4d833ec110e0d4705a085d943c66164d0f5082954ca421ead05f65948618860d310f98859443fe969218ff892486770e0b40b890c7d1c198e0ac70ff58586c16360c5b0bad8346c594d5621a41092f02cc430b4119239cd02f44317eb1e578206ad4436d4126805288618e20d8904ad82c6c3e4e0c7106c48316c3cb61feb048d87d1c1a764b00bc10c2f441a61582186118f4843da54821925082bf48f820bed048d8591c11d95fc18bf58346c3fd60b1b0b1d8249cba8147c18f0d834ec16821f99046c52f06143a0cdd232087d1c118e0cc7056382eb43fd60c1b0b0d82c6c18b61e47062385d6c1a360d8912d782622c3830a1d06ce953048c820c2305d699b0450de0c12b360d25047a421ed31d9c87a9c134e0da70ff58306c2c360d5b0b138296c4a5e594106c4553063c2608931137828cc18661765067d85bec2c360b1b0b2d85d1c1b120c2905f653d062c367741849d8331cf28167418bb291d063ef60cfb0ff58586c3e8e4540b9a0c5fac1a361feb058d858ecba830ac725805b50614e25f00a6a0c796c12b6091b058d96c028a83093b3ca0c2c9c9601594184c48cf1c3ec54941849387c9c3fd60b1b0bf58589c12b60b4104c487fc42fe21f62b320c2a841a6146418f098214c114e0ca7055387fac1836161b062d8789c1436388126c08821ae8831fff047a98604b0820af50f1f56106143a1e1337c0833f4ab020a330bde8214c627217d4b7c0c28743c260cdd0f7e956041466085304538329c154e1feb060d8586c18b61e27050d8e2049b0309891f4387d8aab0329c705098931c1312172705a08368412360e070bea58606143a1fff057a878fce5021ea704d387fac183617eb069382d04ba025081066e5ca06143a4481066e833f4a1020b410bf58931c3fd617bd040385f5289031efd2e808fe442e4e1fd5048d8381aa1031655067e85f5458b20a06af80c3624de030c5b0f2d8256c3fd6091b058d87d1cb6030d3b0f9392c06143a374114038284c11b21fbd066e5740618461efd0b09534063ffe0a7106c48316c14b6165b0f2d87fac1836161b048d85fac16761f4704538336c11760dc704d3833ec1a8e0d3b0bb285d1488020ca50f378ac7c11ea0daf05b785fdc2f5e0d571dfd8ed1c10dd44018bfb8a6fc5ffe68018fff879ba90030a1d0f098310c2c72083906698c5125fff2b1f047a885fc3f723cdf14ef8d77c146a17af18ff878a475fe0a5106a74c7fe3c260bad0429820943db2213f0b274ebfe143a0c430f1482fb45b4e086d06298f5fc2fc60dc30f698adfc2c9e1783132c828f413320d5895bfc28743fb2168314cc4f5fe3cd60d6b06d9821cc17561e4304418db7a42ff2c3f1c1f836bc47be0c1d0f09891fc175a085304e98f7ec2c3a335e923fc78a45b4e1e9106298ec7c40122dbf19df836d43da60dc31b154cefe3fae3bfb1da3830fa5b7f1fff044187d0c627e0daa94dfc20043ffe1eb70fcf82ffc13fe0aff04cb87f7c563e08f5151f8a9bc5fae0a350fe78de7c427e1e2916d38897c3d22095106298babc16820883061085d0c4782168106d583054627f17b31ecc484fe143a0c4305d6828a45fbe3145041c4a8fe3c261fb90f578fb7c3f9d2c3f8f56878a414a2174e9c1fca30c2e060bcf17ef8ff7e14a21e2897efc784c175a0a290429858e4104a1ed891efc34dc77f63b47049f4d77e3c260aaf1f6f82f3a53bf1e1304e7822bc7dbf082505288e8e26dbf0c1d069587dac1bd621b104ce48b7e17561e429e6fcd37c4dc21e289a6fc784c175a0dad0429820941a5d20df8fff87ee454ca1f2e9bafc7ffc3dea21fd065f4ad7e2c363d5e99afc355c5d5e34149eafc7a6c19760cfb0698820e41972176498afc2e242e8609ab06d987fcc3ed60deb06248e1bc3e25225f867d8351c5b4e176505f68314c2e8a086d102fc5d0c635e248904d54de7e3c260d89062d8296c2cb61feb060d8586c2fd61f1b059d8211c114e0cdb067d8351c3db217650412832e41172085305d68df5c3c52095105a0829543fe217a0904fc37f46e313f1f8f098351c154e326105f64ec7e46563ff2958fc784c18b6165b1a6087fac2c361e3304538e392523f0cfb0b7d8586c1636165b0ba38cc4a4c3f08290b148f912543f1ead16d34c87e3c26281f10b78c3bc18261f531cc18e5ba503f17a5127b8784c15521ea919f78234c2da637fb06094cfbe18862aef0b0d8596c164e0d8906098243417da1e470ff587aec2f8e26ef918685ae410852aef8f098310c1b760827055385e9c2d7208530421824ca61df336f0b0d8596c131216a90f5485d94458a0bec99b7c33ec1a8e176505d482fb26adf396f0b0d8fc4a72df1e13067d82a9c5429216f859387c9c2c360b1b067d8256c56252a6f97eb837d43d7d226f90438f89c2c360d8906148b69a70df1ec51cd74a1be124e0b270f9387fac2c360b1b0bf58356c108e0d4704ad8362413120c2912d7ccf1c4e7139af8f3687f4a535f09a104844c6be2e861fd3161c826aa5d5f0d230b4288f941ade232e9557c2db4189a0a0d05f64f2be3fd60c1b0f238311c4e7138af8ff58586c2fd60d5b0b2d8bcbe1b1209890b3882d0413e2332f853882322465f298f0432829942ede292e9297c3624529e09889497c59bc143a1fff1c1787ba41bd2098f0f598b004149e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b890f09545261af254313e5850526119209f105a057926143a65892b24932843fa956499462996242e2a17d52d24c595416816a4990048fcec721172498f0985d6c1a8e0aa7163087fb42d5a1ead35c45d1261b4a3c390fb589dc4420578498ff6836b4763168498b0d8331c164e6388a824c3374c0931e130fa38331c3fd6161b0f2385d6c154e2c610ff69ee261b5a09ad35c4cc98411914b899ffc9ce2613c2081105a058e26143a658915a38584c2faa1fd50bde858f419b9658994bc828728b130cdd06118214ab3130a1d0bcc82e64e3133057066e54626be625e89047a912c457c15e89b94487dbadd1316b90b6c82f641a61568985c4826ac1b560db30bd987fcc2c162958b944c7ccc2fee7b09240450a2618be094d04af572263c2671212bd08ee1c7a820c5b0b2d87fac2c360d5b0f6d82e1c174e0d4715f08232417e20b6d1ed282fb42f5216ad3d048214af6135d0904648356c2eb61feb0b0d8316c14363d412a04574263c263f130b0d8376c1a8e0aa70bd38af84946217a52a049c484770e0bf105b68f5042f520bed062d85ab43fd6085305c39e826a4121ed1051882d042ce25c08a904c287412c6093306de85932b8130a1d066e82a5446a5740986ca85dd2a813086f04a6829ba88130b3f04a687efab013093f04a682efa90130b8905b79e6c4c7e2087933f895fc4170a1785064f933c2afe371b1043759fc610020c1d047283394103e0cdf062f8f8ec15a963f1843785ebc1712797105c285e14193e4cf10fdc831e4185e0d4f3e588347cd5e208c906ad85d6c3fd6161b062d8286c1b1209890b3882d0471021ff12e785abc67e260dd125188586c5c0e09451b43973c611de45b1058f533c61a9e777104648356c2eb61feb0b0d8316c14360d8904c4859c4168238810ff8823bce8620b1ebbb8cfc4c9462161b0bd28376c422a24150bb682f8c8462699105f88c884d4620b5104778328c1ba23d310617515c6b4621764bcb8dc6c43f727cb1060e921c4100609cf04578790c1756087306b59b1c411920d5b0bad87fac2c360c5b050d836241312167105a08e2043fe25870b638cfc4c94620dd10b0d825145c0e36872c38c27bc778a0bbea438c7ee418f2082f06378793cc76208c906ad85d6c3fd6161b062d8286c1b1209890b3882d0471021ff12ad858ec67e264a3106e88586c128a2e071b43956c6135e0a6f22d8d46c4778979b18652836bc10de17af38d8c355c77f551b184ca82004183a1e6b05b5836cc18e60d2b04b985b2c15aa09d50ff285f9419c2099d0f108228c57e142b198c38d052f9630bf515f08dc2c5cb233111433552c62fea3b472258cb9646e16161b050d8596c48ca3423054d887147fc17f3198c382f8abe6317f515f08586c1436165b050383624d6620988ad98c226419796b318b388fc4c168208c906d08356c17aa1feb0f068d7f29a630c8305a95d4c63c2649311f89938c42c3616d304bd82d12926308c906ad82d6c3fd60c1b0b3d8791c188e5630a718c7aa44ff63f12ab18c784c168a08930b5689ce2b46339c70f095a8c61ac624cea518cd5bc2d5a30eea918cbe942f956231a3e08337284630be31de28348c11de0df112675d0c6482a3bc4aa18c292419927251059985ccc3e6609a53fa8983449da21eb70fcf82ffc13fe0c4f04cb87f7c3e261f6b06d9828ac9ba21f3f12bb8596c2c360cfb0bfa8987c563e1764a6e8c2d5479f669d1130f8a47c2eca2b1f12bb5a7463ffe7ed1054687d32a3a30a1d05ee828f419b17ed1853887ab4f5220d88a768d0b4414e24d4106c459b461b120a5b0b2d8306c2c360cdb06a38cd943c5162d192108e2e285a31e130fa38231ce2421feb060d8316c3ef61e4706238f71c1b1168d18f09858a41a8a395905f6583463ffe6d41057f5fd463ffe08f5252882bfcf2a21e3f2f80831c4185208290fe491d042eca74410fa382b1c3fd60b1b062d8201c1a36098905a0836845d0d79518fff87bd48b220cbf054d87a6c133616510ff58586c12361f470b2d82bec1b120c710614820a4e8821764a528c987cd92172518f099da44105216290f22835141b120c5b052d8596c3cb6095b0ff58306c2c36091b058d8321c3e8e08a7066d827ec130e0a2706a3834ec3e4e08532ec88784cfb22336505f683034186629c73cf05f6463ffe1eceaec8c7ffceb2233650f675d6463ffe0c0d2cc887b3a8b2308f51baf5e6463fba1612acc8d06444c3d69918447828fc163e1fbf041b8efea83234b0139305fa4617ea0d310b4a87a0417a17691b5109b504fdc2449120485ea4618b60a5b0ff58306c190e0cdb04fd8261c144e0c0d10c95b24611ea291f0bb28ac7c62460d88a248c95dc18b6165b0ff58586c108e0d471beb8a87a81230a1d0fff85dfc11fe09170f1b87a3c3e3e1f5f057f836fc129a1e3f05388362418b60a5b0b2d87fac1836161b0bf582cec17760c870fa38229c2e3608bb04c38371c144e09a70f4d833ec181a17650ba298784197e0cf52e0882d042e2a0b0d0f86828a43f5a08210f1e8248ab8231fff3c0887ee43e5e1ecf04e8829441a61781185c4828743c2653e10be285fc410a60c530fd69f2844e420cdd0624834f410b2177910298fedc3e260d230b368817aa7c31e130fff87bbc154649e10449820943db279e10514920043d9d79e1858685c34162a0922a4f0c784c10a60c5318af587863c2a17ad05865fb86e24257a124b087fc4101260e10bb2924843c260c7106c48316c14b61e5b0ff58306c12360d7b0b138336c1a7678e10512828ccaec178e18f098209410a67d612fd087eb43c5160e1867d902842c360c710b2d836229ec30d510f145dd8647ca1f12abb0df584104a50a106388362418b6165b0ff58586c11361e9b3c305f586c7420c7106c48296c3cb60c1b048d8336c130e09a7069d9618292c30989062d8296c2cb61e5b0ff58306c2c36091b044d8336c130e09a70f4d833ec1a7652610bb25c98614e22192a930c28743c260a713a30828cc10a61fad35d05d186b0c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e739dc5aee61a6225613ba05cee6c7721f6ea9dcc7a64a19163b98ffb986e2877316ad051183232bb731e130b088b2e4b452163b049d87fac2c360d5b3e149bf2411920833190f586e6c172094104d8836c42cae0dcd3c5c85e5c19120a89206c830dcc5724ab98b0d9cae6198e37413ad458ae63c260aa706d3912e410a609450b568288cd6521ed2a25cc274c7ec978b98b089bc043d1168b98464922e63f8a3392b85cc29243c8a4570b05cc2874101a57d90b7287b941bca1f4f0f17837349c720c890544835c42f6240d906af944e4e492161b06c387e1c164e1f0d058682134149a1fe30f5682db47ab235190464544e6dfb2161b06c387e1cbc730b0d0676821329c7309770b0888c4cc8720d5f04ca9d0e41ae20989062d8296c2cb61feb060d8586c114e09a73bec5d0e6131a0c6d1fb2590e6dfb2161b0b2d8361c3f0e098906c482fc414e244293fecc218c1ada1f8cb7ecc2a9c1b4e77d9a8ac8790aafb373d9064483734a1b23ea125649c9649bb173d986b8957641b9a50d91f509bc0413124dd98fdb9d4642f6d55d9854485ec481b20dcd040082e243c261fff286c8fa84959277410b0d82b6c1a8e0aa7246c9d36418920cc90fd8823242d020b6d05ca8348417da16ad04298274c12da1774ba6cc2e24125217290464988643c8a1ead1fef52366165e751905675436614363e39312c5036610020b890678892c2deb328b10b4053d6614363ea0bbacc200418f223c1121090d647c76745906ea827543fca17210b4050d661b4a3c390fb585bac1b6616730fb98232c1816083104ea82e441b223da0b8accf8ece93151598f0985c0c19061f1304e988454ab9208530bd2833b414461ed2bd2cd426418395a5986ea9ac642fca5858b92ccb394b5326898b12cc5fac1a361feb058d8249c158e68e8ba2cde164a8b33fe5122c59166124e0ac738745e16678a61fd0ac2cc307413661fb30539836cc10e6167304d5879ac19d608ab05f196c6413396799860e9e664f6d20db304f98232ceb32295105d9829cc2f6616730fe5822ac96d17599840082a241baa16c11df85e666183a519906d9826ac3cd67b48a8ccc26cc52a26699056585b2c10e60c7305d582dac8e916699840083754597609d4ad4cc58b4de016a99860e826cc17660a7306d985ecc2ce60dcb0fe5822acfe5174998400830741baa09d50bf287f94da316899aa1882624674a08c8a84cc232c159616cb06d9821cc18e60d2b0fb582eac16d60be32e8c96c6616463f64b58cc200452a20dd504ea85f943fca38f10b40574668e92099cb68cc2e541b2a2f80ba8cd47a4554e52e906e887f141a6241190b0d824ec198e6119bc749eba282330ddb0b9d836ec19f6082705539cda42eca17eb068d85f643fd60b1b0b1d82b1c7625621986e695fa43f423ea11c1c85fac14360d1b056787fac2c360b1b0f238249c2eb60aa70563823246e821ead19b28584c14462da6abf4d2b248e82774104648586c1a8e0bc705538369c1b9a5fc1062187ab417da086d17ec82b3c66ca0d6d16d39faa4144658210bc18e7f2a3d32aa72974823243c8a0a51069882744f5d2161b2d9483734bf817ae9850d824ec198e0b410bf48ec4aa5d30a1d06ad85d6c3fd6161b0b1d8331c6e823b13046c87fa4544978e99ba088c92b1d33f1f04645a3a66e820dcd33d45c3a66e8277a8a874c79442e620dd1061a823243c8a0dad0f14820742c1a0874a3b4d50c4e5117b69860e85f2c1a564b6990bd835d2e6d34569041285d943c8a08c906e88ce4c9b9217a905a082684dd1145698f098214c422a09450fe296ca4119151698fe585ecc11d61f1304e98214c144616ad117d559a6554e3fa4b334cbe9410954669850e92d241bfa093d0fea529a692923ff3060e8f8ec2e8609d505d585cf442b14c6986ca835d2e8d3172d045a551a6a8625f30b234c586c14366fa8bc34d2e24790a68491f80521a6154e3e030b0d8204413c222f0bfd4c214416815fa9b8a487fb2df5316e10bf082d02ef530a133dd48584acf530a1323d4d8ea42c257ba9850e8784c10c60a6322c45cea614362ce53ba058ea6143a1e130b118288c19ba1fa304295d6a6143a0cc705938284c2c260a6317a05a6a66a1a3ea0a4d4ce7e47d4251a9a7a08aa02c35323fb05a1506a62fea0a5ebf54c249c2e4e1feb048d87d1c915156a9ab948f6e2cd531e1323a085d941a8a0853045394b24154d52a9b65485d943c260d450b148fc62d9531e130fbd85bec3fd60b1b045385d1c10a60bad040e522a61a7670a99ba0934a4762640a9acc482362fe530d7506ca82674110636a0bb94c29442c71572984558b9e42ce67b2985398a542b6530a513e945aca62e061e42a594c36cc10e609ab0b958f6e42e857d299eaf834c42fd231e4a694c249c454e0a1d0f098249c2e4e1feb048d835ec3e8e08a7069d8214c11b20cd906a285d94144a562984cc83664e311462992728784af4533123172c568a63f720bf706fb8b2e43c8a0a5115af824eaf8530c430bad836ec104e08c90fc187f143d7144298f09823243eb60b1b0b538214ca0530a230b568343280530c43049d87b1c6db16fc98bad836ec11921fc506e8836e28f9309270f9387fac163617eb06ad8256c594d63c9850e824ec198e26fd06ac5b726a86269c8a6e4caa9c10a20d30aae4d83243f8a2114a2e4c2e542e821680ace4caa9c1a6169c986bc94624580208a7055385a9c3fd6161b058d8316c3eb656c9b66483622cd93080105bc9c32413f21f210b7852b261ab6175b2964c7fac2c36163b04938331c96016cc99f898ccba99930bd30be985d0c70820b8ca264ce50412e978c9b78095d24131168c9863685a8c635d70c98662837e2a1930dc50402583263c26175b06a382a9c1192225905f65dd263fd60926aba4c37c44a223306a3a4c3074f69317e30b6e8790ad6931e79052b52d26143a0a1b049d8281c198e0cdd146285bf42faa1655043e82d043f821f58bca4c5a94e89159498b8482a941111494986429a922e293) (ReplayFast.packedGroup 6 0x8c905118e7f2e8ab1e130559822cc10a54455850d8aa242c36175b05539c52458c15055850e96394413e7f95850e87f542faa0915068a95e56b4920cdcb3cac7f542faa0b152a5056e562eb658e8b5cac5d6c1a8e0aa72fd48b182c72b559532ca50e561b960bcb06d985ecc3ed60dab1350556563cf2174eb2cad2a543cee161105e69a656f52a0c5f334a9cea4b5324ac90b0d826241b121e9b17328e49ccc4166958fef85df4d5297a958bfa9e8a4a9616a95aa3491da2952b72e5062f9d45416661f331e1c87f7c3ed608eb0b75836cc2f66167304658372c3f96092b060592c543c9a0d4d21d291a94ee82161b06a3825d43ffe086d04b682fb412523198a58ac2e2415aa0a43065a87cd41b920c4904ba934563e520d74ba8add054b22a1fdf235291854d22959158bbe99fc2d22b6e1504af938541b660dcd06e5826ace3ca7740b70ac5b34d7c94e158be587dac3e260c6d2c505185619060dcd05a1826ac1b560db30bd985f2c17960d75065a82d443d226bb8ba0ac784c3c9a174d06a687f7c12be6be506298320c8d4a77410b0d8351c154e085306b682fb42e5a1f3505e585ecc1b560b42b5f2d1a948bca0db30be587dacb1421f1304368274c9e8275e58f098351c154e36a4a2f2c372c135625d1063e9d6a4e3cb161b06a382a9c1b4e174f0f0982d0c2e0651692b72c35d412ea0b5104369672417da1e913a345cb9616aa17f51a819c9242c360a1b05039ce2489c974e59540953962c360a072272d19a47bc978e585aa8d40ab1cb0be1050882d0291cb1e4504645c3968c522be0a872c791c1a8e1feb0b0d8356cdecb165b350253d9659420becbbb2c5fd4f0d157658400830743ffe63a50fb28239415ca1e9d0bf385b5c13ae0d0f040f8287c16be1f5f056f8377c1c021701068e8375411960ccb0b65836cc2f660c730f7987dac1ae60d0b05e5858ac17e60b6b1e1c8f8ec2f721fb9043c831e43d4a0ca50b1785d3c17d20ae92432825942d0a1e850f3b8a3f43fbd4865ab5282e243fbe0be30bf19ce9419126ba50f8985c8c3e461ef10bc485e44ed4a08b4b5d2c320c2ca61f34b9d2c79dc2c225ea4b1d2c5fdc934943a586ad85d6c3eb61feb0b0d82c6c124e0cc70b539a3a2f34b0a1d2dc298894168149a5b0d29a002e34b0c5b0fad9a812c34b0a5906d79ea92fd4b1e3506a157a96179a47690b59947e2ed4b1fff065655a963d6666a5ba8c91a96a1b23ea0bd52c355ceeb259050fd082ebc1af20ae905ab9ac94134a3c3911e087dac11d60ceb14a8836cc2f6608730465826ac3f96172b0400830746302099d06ca82b541a861fe50f1a92c1414424c68b592d74942d0a1e853e929c89410ed43258f568c432fa4b53c504fb574962ede4924b692c2a6c715e1e9aba92c7a1c130e1feb060d85fac1ab60a5b17975249611ce4e24b892d789419ba0d9904dc82af411b15e258ff49474414714e258b379a892ec4b1feb0b0d8246c2fd6165b04cd8b192d44b5ac52912528961b9a51a8b912c321486095225a9e2821dac44b099904e898f2411b20abd05dc530963c260c4306e6943648e824ac93ba08586c3d360ddb0b9d836ec12f60d47041382a9c2f4e0bed042987ab41192396f0612824cc108673c5b9b482d12a78b29510b30826cc17661fb3053988f041b6617b30439859cc3f7208cb04d585dcc3f960ceb0455942143eaa1e43064185cd43c6a1f13354c825d43cda16d0ad62c3424179a0d6f26625cb163f724b8506578373c2ce26c79148883622998b0a1d3ea287acc2d662c013cc2947e4114e0ca7055385a9c12721feb060d8586c16360c5b061d87d6c1b12098905389b32411920a410fce859741be20c5920145f5163f5e0a1d3e229f2142dd21ee904f487974597262850b1d834ec2e861feb048d826ac1ab61e5b06d9836241312082b0615829c41ae2080d046482fc4643e0c8f0691826541b197c45bcc29b722b88b0cb316008229c194e0aa70b5387fac1836161b058d82a6c18b617870f13900a43eb609890f4c82fc42ec608c90fc68294415da08b0adc2c5fa410a21e38a5c2c7ee4195e0dcf363c8586c1436630520145b61611621f310f6882a8411921fc90b445e616143a16e90f74827a42d1e178f0427821743cba40290b0d85d6c1b760aa716008efec3f725a2905fb823243f8a0dd10b5c58a163f725db905fb5f2163d66162d256497f049ef27258aa42c590411220c91044b87a5c1b2e1eb30b169aee2a10b0ad5060e83654133a08830f215bc162d9a09bf246c5dc16ac520a1cab82c274413321ff10b5c826247c0e1ebaa582c200419c23df90b4058c1613320b40a182ca544f3325858ae82c310ca3a20d82a682c310c2d720db906cc87e0a8a0b17e90428820e2b20b71590bdc87ee43d4a09a504928329415d278f904328259419661eb30b5996814a1f2085ead02d83e494096a0585e695b22940b1e132202826c41b620d490f9b85adc2f2e08530b088229c7c0e1688a202d6014a1f20b7eac02dc3e4179a16113bfc82244192208970f4b834c458024ff99c8c82a6aeff30a1d0f099c7e4a3f20d5d05ae8380c12060b0305ce83174195e0dcf16929b1e43ef2161b050d8216c2cb63f132014826247a8229aeb8fcd43e42ffd51f9850e8b004114e0aa70b5387fac2c360b1b054d8316c2c761e87061387d6c1b122cb905389b324119216e506f287e743c5e0dd1049187cc43dda0d0cbc7cd2de42d0a1e85307c9c3e613ee50f9bd2c9d262c1f31f6f3d2c96962fef31e130fc2821142ec94f798f09824b41a5a1e170b4785d7c3cfe0d7f3d3c52de63c267499046582b2c2d967a5906d9821cc18e609b30ff985f2c10560c2b0f1587dac17560bf3213c824b41a5a1e170b1b85a3c2ebe1e7f06bf82dfc1b9a7a7985f68791c1a8e1feb0b0d85fac7d427740a13cc5dbc1ade5478ae3ccc7941a616c79865d9bf243c8a7728aa3cc784cb7721f8504228279c15ae1e0f0b0f828bc10be0b4f0bb287dec19f61feb0b0d85fac3e8e093b1f5098462b773))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17eb06ad85c1c2cb6099b37d487ed414ea6a05044a859442cca27c30f9851eb6179a0aad040e8791c128e0d470ff58306c2c3617eb06ad85c1c130e0dc70b2d926b4f35945ad8b28878a2f35b76ad37d485a14d40949ad850e85b9413ca0de50fce87ed410ea0d0d0f2889c42ed5b084f381a55ab6179a66ad863382e5cf55b0af51f1d827541b2a2dfab956c319c2c5a0996b156c7adc2c5a0b96be56c7e843ece58ad0471858b43eee17970b3b835e4462558ada1969c2b4179a0b96b856d82b4179a1796b056decb416fe09f706bc85a1415ea3bfabb96d6cb4183a0a731fd88f1e2f65b0af51c3556cb6183a09b306d9879ac2fc616dd185850cb6179a0a76be96c3424f85a0ae70fab8303c103e0c9f04cf8787c1b9a692d8fcf87ccc183a0af525168de941b6609b30695968b4133a6699100485b2cfd9a3908ad16c36546cca09d4a516c23842cc2176114a88dbf413657c2d8bfb970b6183a682d044e878741a26782d06e6827faf05b1f33223a8ee62d05b1f67060e9f734153a08b7059f9bf341b9a0bfeb7e6c7cccc94223b10f3585dac7c120db30b39826cc3fe617f315688322481b277f4bee6c3734dd9a086eb6e6c784c2fd60d5b0f6d8229c4f860b4104648214c18122220b8e6c7cc411620c510b2889f0afd9b0c730b6e8fd12dd9b5ccd0b3085d84b59a64cd0400923342d015acd840082a043d6e7949216682334106d42cd857a880c4fe615ccdb26695334999b08cd3b06831faa99b1f33249a593363fbe0af52c8a5e3363dea61a4ac66c7a64e19968cd8b5094332919b0af511e05c3361b8a0c04a866c7a147b4d60cd859d87aec90697f4d86b28b0049ff21730a7a6c33d42e85774d867a90ac2ae9b2d4304e882074864a1f30ada6deb5488aa161b1f5087a14ee81634db3268f7f2869b1e8533a05f536d06a1e8512825b5362ca23960a6a6c28743c260b5d07018340c3e6e0d3f1efe827343c2a0aad058385c1c3fd60c1b0bf585a6c180e738925ea599362e0e3fc1040e5e9361a56172b06d9821cc13e6080b180458936155a0dcd040e8791c128e0b470ff58306c123617eb06ad8336c133608c90b2885cc411621e290650879141bee0b40a7c6c7a149ef1778db0248dd049351678d8f7a95d928f1b44551f5096e36103a25f10f2382d1c3fd6091b06ad8266cbb1b1f31045887b445861758d8f429a632ab1b0aa70b0d93d628b1b1e512546881042e61698dab348593c53fa161b30c6c286c12760cc71d898dd04ee0a08d8bb46c27cc11967598b346c229c7c061feb12fe56a3688aa3ea0b546c7a14acd14a8db24682a6c2d361feb060d87aec117608390bd28791442ca16b8b246c5cc41ba208c90f22820e43e7608bb055d85aec3fd60c1b048d82c6c120e09470b6d87c1ca1d1470d8f09824b41a5a168f05bf8fa843d6617eb165085fb2fa1b6c35230683294190a1e77057b87bdc3eee0bb706db833dc2dee3ea1211a8286c16ee161b3d6a823342eee760d857a826547c7609d4a306c3074afea0a9d0b4e8230c192e08b70fc7825fc3dfe64a10b7b8fa843cd6176b1f048286c1b6616730b0d826cc3fe617f305538ab4419122c01206c9c924efeb08cd0fdf55fd610020b89060e8784c2fee70f504728339415ca0de70b6b8343c16be0adf06ef838041a3a1e770f6a8fa8411960ccb0b6585fac14360db30bd9831cc3fd6161b0ff985bcc17960c6b05f982dac3c8e175b05538ab44151217e31600821c410460cc90b648272418a60a5304648214c156a176d12f28597ae1eb4375057b87bdc3eee0bb7067b8fa84846a0a1b05bb8586cf5aa08cd0bbb82bd4132a09d51f1d87ee4e2694375850e8784c2cde7e7505ae87ff41c060d031f50908d42fd616bf0ff582ab4160e2ee1053a505d681b20c88bf3ac30749f6a0803060182e3c2dfe1e1d06898fa842fd60a1b0ff58586c3c8e0aa716009c924119a0bbf283a82afc3dea1e43223ac36ac175617b30439831ac1ad63cf0a83ac2ab42fda086d057a8265489921e42a7dad08d418de47b50fb39a6d28f6b080105c482ac42d621f97065b965247d4209f30bf9911541b661673046685dac106e17e305f185c8c718569b5a49a87ee43d4a176f385a85f8c17c60dc3239a87fdc7d4217eb0f0d911543fd6091b0f4385a1c155a5335046685c8c11460c0d1f36836cc13e608cb064482a243d1a17b10f6a82f94111970b58f3585dac7c120db30b39826cc3fe617f3064490364966a4735960082a9c2c360a1b399a52cd6a66a73358ffb8fa82a66b17eb050d911543fd6161b046682a6c11b60b070f2385d6c1a0e0b2f287482b3a926b0af525345c4d615ee1ef70fbb82edc2f6e1fb71f5085fac14361feb0b0d82a6c11b60b070f2385d6c1a0e0aa71600943a2846b0a350f7a87d9cc3496c358f2685d3479860af70f7b87ddc176e69a8ac1ac2444123d6835848885c3a906b16d90b5c5c0d6143a1ee9182c580d688aa7388a01ac344414cd7fd5bbea8dff477ca56d518115df5677ca20fd18918cc428fab32c106ad87fac160e3dfca5eac2f54478a53d58f9887a84168143d58f099a754125a0d2d22ea9c3541bda0965236a5175616ca1e65236a827b2d3ab51d50f3293354658151d5850e95354b5aa09650b7e837f4a0914ed5867485a14131156d586d682072cdab0aad040e51b56a9ca0d46bd6ac2a9cd9a95ad5bb2a91154580208a7055387fac2c36080706639fe52d9ab2c0135ca533561ab669550bad5535688aa4b54b26ac202cfaaa2720bc6ac784c3c1e168f0427889dae1ab1e130496834b42d1e1e7f06bf822fc17da0df50f238351c3fd6161b0bf587d1c86a94b55b2aa9ae54c092161b21aac281ca0a97d5590288940abaab2ae1041c5b5563cf20ccea6aac27dc145a1f3eaaaac79e41bed655586b28b004114e0aa734aac7fac2c360807227254556143a1e130b118288c41715e558bad8351cf092081cbb2ac37d4c0926b95222a8586c140e7f94b52ac784c2c260a1305118e562c4ab1e1306b682db410a6) (ReplayFast.packedGroup 6 0x7d4386e289762ba870a352e4183414194a16a50fb382d5cb28579438b169e2e2b2870baf06b785dbcb8860d650f59832cc2d661faf0f09859bc10a60aa70b0d8286c9486089106489fd3294877c430b088fa84176e0c8505275f10e863a571cae21c59bcc0860d0904739210c11c61611057a835e41b5e71b0a421c35e42c223512a821c5a8c19796043bdc182e5c14ee0a67057a95e0c3f4266acabc1c35e467f608e31a895ee0e190a0d7927419460cf5aa44550b0d824ec3f5e0af522c18293c3f3e1eb71f508efea8b07778d0fcb8583c59723e3b0fd09abb2a30716410f208224419220d97324185cc29d0708e7294185b343f5e1ff706d7829bcec1a1fa12b348793aa5071f9f0f5b82bd45f664cccae41c7d9cfe060b572e015d20e2d0a16110b445920e15361e9b04cd87fac2c36091b0fa38229c164e0b471d215fc0e2c821e410448832441522169105a485d2410ce1ee7044b87a5c1af21731054d85a6c3fd60c1b0f5d87d1c114e08bb0b838359c143a1e1329018214c84060cdd069e82bd4ec0617670412836642d7176038fdc8f8ec7e4252ed14a887e84f65a0a670b4295212a40709ad04c1829d284071e830ff4828e2b8070a1d302e85ee43f721ea504d29abf42dca09e50f6b8587c2ebe1e2f17f097ff4155a3ad8affec7e842c22097733fe87acc8ff967fda8fe91ff6107e080105c48307415ea79993b46836cc16e61ecb0be5834ac106a099d33cc9b2841b2a1f2904ea85b442d960d2111dc547f6ddfa17310b4d8306c2e0e5afcb77ec3744f5fa1feb06ad823241b9a6d4cbd7ec2c1cb5fb0aad043a5abf6143a5b7d0b7487ba413d2160f0f0785a3c2f1e0b81042e8797417ee0df70f289edf43f4216113e868293c3d66458d2546837441ab61feb06cd87cecaeda477d84b898932f6fb55ed14fe56df6143a1e133fae945f41c060903068182c0c2f260caf17708373cd8f2161b050d8fa841162169b060d85c1c5ff9517da5de941f4175e3ea10b0885fac14361feb0b0d82a6c11b60b070f2385d6c1a0e0aa7223e8b004c8fa747d2874830bcfa1a1eaeba3ec353cfa1a1fceb23ec7a14a1b1447d86cf85abc2f9e7d0d287487acc2ffd507da03e85dbcaf79407d8f0987e14108a0c450b49938f4145d57bdb3469d5b458026bbd311e8593ad77b1e51369e52ef63f4271bd050e8784c3d6669bd0b6187b0c1b2616af14fe87a142c360b2706e68304ad37b758d354682d3ae37b0a1d0f098310c967a0d93065b85e7414ba0c93054985abc2f9e668d057a8a7f43ca2161b04588286c12761ec7054d85a6c2ffa1feb060d87aec2f8e08bb0fc19fcf4168209d104cc900a43f4a0bb8bf9ec5fa419b20c650b4296e14fa3a170314a8826cc1b6609ab0f2152cf6f5ba513d0b27828bc3ca2668d3ab69b4f6ceda08b1054d85a6c3fd60c1b06ad8241c19b61707061a94772a27b1e13311e87e14108a0c450b49938f6169e1e51045882a6c2d361feb060d85fac3d7617c7045d98372c47b2d431f018950c53fa161b050d8331c77ca7fd5054d85a6c3fd60c1b06ad8241c19b6170706e3830d4e3ba0aad0bf69cf7418a2165105a0823244f8609990fe298332e7bb0a1d0f098310c10ea0a75061e8337417060d99044982254168209d10466983343f8a08ecb8eec7944a3bb0aad0f09821d42fda0a7504c18214c2eda08c90f22858343c517add843282994196662dd0f289f374116162dd8b2782d3c40857cdd8f0982a6c2d361feb060d85fac3d7617c70453822ec58020c45051782d3cc1bb4d0522828c792febb0a1d0f09824b41a5a0b2d0fc985c7c3cfe0d7f0b9785b3c3ca2485d05bf82bd484ba1fa1045882a6c2d361e9b04cd87fac1836161b048d85fac16761ebb0fa385c1c12760b47053a85fb43d06086504b2833747d222bc314c88366416820abd06ec827441371425da90e822c475b2169b05f28306c1baa17070565829d410e61703116f5217611c61e852386959a2c0bb439d051b85c7c973a5b9d23ce9d834137e16cd3dce51e76c3da7b9d86bc93e32b73b0b7f0f9998e72973b0d330f5982dfcc73b7b2d3d5650e76993a0d850fab8583c183e0a9f06cf94674d33a0a773e9696a32d33b0d0937d490cb488a9519dbf4e83594833b571d16005fa76ed3a0a77219685a14a291769dbe9691154f5aa60490b0d824ecd25a0d792dc699db41b5a0c51198882d04d19a1f30a64ed08741a66096506b287acc196616b32a8e87e84813a08d73d968217a813b431d378e87ebcae396f1da68e9cc74f65a0dfeab8ec229c2d4e3c990ff582c6c15361f5b2ec65cc769a3a2c013d9685ffa863b178f3c6a5f4763c261ef7057b8214a9a3b0b37065b8b002aa3b1e133d5687e5c11ae1ed7059b832dc3d6e0853045382a9c2d4e1feb0b0d82c6c15360c5b050d87d6cd43a6fa9390e5a87679326d85390ed24d4172d521d8b089f432c43b09a1062c508763c2641ed0fd0987b49fda1f8504228235c3c1e161f0f4f85e7c1af274ed042f87cccee5a29510b3b85a14ecd94fedb5f687b7c2fbe6d4d1988835e45fc208b0b5f6c2874a7da0b5d28f654fb6143a51ed0b7487ba4109e085d0f2e9eb54abdb161b049d87b1c18860d79165c85d643d0a17fca8f6c35e49ad961edbe969f2b283db7b6d3c7687e5c11ae1ed7059b832dc3d6e5aed3e9698ab2b5db0d792da65abb613aa0d9529765cbb62c222212a976c30747e422dfb334c8929478716ced984985ffa99db162d3a76c35e43d0a1765148a90d32f1db0c1d3d568f0e43ed60ceb06d9821cc11961fb30b9582bd413aa669910bd55db63c8a0838b3b6c22c465325b8cbdb6c7cccd2da596d31b690db4926a0976b1b6df4b4ad59436daeb6924d4176d5d6d86bc9f4349adb66d53ab6c791c168e1feb048d8266ce399596da49a859dad2db0d093d3682f34155a081d0ba382c6c2df60d790b429fde2ecdb7f790fbd833ecec4a0afabd36c28743c2647ad06ae82d741c060d0305e682ab4103a1e4704a38351c168e1feb060d8586c1236)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbd062c5c6cee0667cb2a8d9c284cec661612a0d9c784cc56608533af28288c2d5a6a55312a8304c13fa178d068685c343d6a17c10b4a58ace10c624a73c995f2cebc66374104fe82bf43e8e08c7056387fac18360b1b0f7d87a1c2ff61787068d82fd41af23ea13fbc9ecca9e6717c92b448282c46822488a399de94c11917b338f098310cf266085328aa9d7942d5a0c1305b6989542f1a08c90bc183434fe860a513f485e4ce10c60d6d060982fb49fc60a0d155787e3418120954af19c284c2c2608633b19c798c3c260d793fbc9a54ce1d208531f5087d1c11a60c230fa987fac2eca336f05ed858ec144a08d9066c9cda415720a1904e0834c2e06709b106d882ec412920d8104209c3a43e8e08c70ff58306c3df61e870bfd85e1cf7c65dd305098584c14c6086328aa5774e15fa0bf50b4a82554bc7155d3bd69822aacba70a0d27b25174e3c260c4304298229cc3a61feb04e38360ac3a708a7065387fac18361f3b04dd87f1c3c7243630bd282ee2f5a716733d949e932d5a775a93df18337414c65c52b169cb394e8a542d39f50835e496015cd384bc878e2d9a708a70b5387fac16361e470fad89c62f1a709f53d715634e3c2609b106d885f5c1b123e4517cc9cd0c18b6094d0ff5830dc114e47c2b3a9dce8c8225475385748d434e7115b5385749170ad6a70d5b0bad87d6c3fd6161b058d8249c198e16a73bd45354ee492161b050d8281c198e73892f245654e7c7269538bf58346c3fd60b1b322c5854e2efa4ce2a0a9cdd04e1457e53b1d182872bca7252130d45b94e2fd60d1b0ff582c6c2c760ac725295e94e144a66a8ad29c79a416d208c8a529c2874e94226fd066c5894e98a63da711c098872b8a71ebd05265b14e12aa084ca629c29e4c3197453b4299c4846e8164538fff823fc7e417853860e8300c10696853abd09c4848f9277a8a829c7d9c175e7f92a029c7acce9d97f9386b785844e746711329c9826148f25679384d99458a8f2750d921d29bd942c360aa733098bcbaa7276d9304ff85df42d0a72a336e45b64e183a168506bc9044cda4a50e5063e85df41afa167d0fcf82ffcea4a099d059585cac2f66087306c585a2cf626489304c48362414e2167135b187fac2c7608d9066c8268416820a1b0b0d85d6c11924a3105549d4c42fb20d30a449c316c3cb61feb048d85fac3e8e0d3b27a182364af461eaf0b0c99e8c3fdd7b13abd09c484bec65c89052d8596c3cb61ead053899b4466ca0c1b0b0d8246c3f220a5116d385f6c134e0d3b21505c44ebc260c4f0bbe9044e2d0a0d7936e45784e130a50d921d2835e4b5322f2eb309c316c12b61feb058d87d1c3e4e68e8b909dbea4d826081b050d8d4341ada6012b609c784cdf5217eb050d8d4343fd6161b0f188236c2eb60aa739718214ac0270c1b0b0d858c413b6322127f1c5d6c1a8e4ae2abf1c214c19da0a230b865ef8e143a16233cc887c3297c7080106688788466d163e38fb28243c2c3e175f0f6f8357c107e177d04a690c8a8bc768b905f65e78e2c76093b069d87fac2c36091b04538351c2e4e6a5505f65bb8e143a1e1307018340c1a7e0df531a65eb8e9b4675a2ad71d102417fd6ae3ac04827fa95c7319905f65cb8e3c2608930b569d79416da08c906a29ca8299c7174d37615d38ef1c60c1305b68c21c164d78e386098249c164e1feb0b0d8356c1a8e08c90f5682072bec73b871ea05bd8e3faa17d5046c8336417421fc105a05ed8e15361e4713805ad8e2fd60d5b20a45cd8e179a2d02a9b1c7c4c3e4666c8a1b1c287418865da2aeb1cc08417121fff056285b1418921f1304b687cb4190617750baa85ad2a2c7080b122c94a8a82c71e131a419d5b4b71a4e638ff6826b446b15663bd3185d341a9a0c7ebd31c7cfc169a0a3eb531c2fd440854a638bfa87a14f3855263b6aa9718c3d7e17f521ea5718e3d0a7764b631c7a14150a1feeba31c5fd4b0c6161b05538b004e4915863850e8286c140e0cc73be185f543faa0b150b8a95e52df473c5311e08de448b4557a3a05483362cf471f45182051e8e3e86234106419dd82d747167924349848ae74709653b6154e8e19ea1ebeb1d1c5fa43fd26230bed1da0d4f1a95da3855e87e0adb47398337915368e47822420bad1d868c78a6545922d1c7f442ea21f5117d28200413661ff325515868e10020da51e1c88f043ed616eb06d9859cc3ee60c0b0fe885d443ea24aa3a59185a02e5471e7904e754a8e100208f3040587f442ea21681316892c8ae9470b8905d282314198a0c490f8987cb49a6148a3853c9c28e124e17270ff58246c3e8e0d3b27a15bc8e19f60d47163087fb43c2670e515f0878cc61c96b238f3c82f3a96470b89062485bd479816323930282d62864717d134e187fdcda470a1d349185b943dca6523a0d48297c1af20911196c5a48ea7861665043785fd4e44561238f098b50cae9a081d0ff682d042d5a1715134c8214c518a0d6d06aa5a88eceda6dc32dc65c88e12225223850e8ed1c2c360a1b049d8281c198e77c32a11c7f542faa68230fe0824f4af296823a81185d6417420b40a811c2874ef861fd50bea85d643e2a4fc3843e83372ef87209f050e55f0e103a67c38ff691f0e2d5a2358bde1c350c1106099d0f8c8e482e7877765043754f0e8b86086eb1e1c2ab48f1943c3840082b043e8216b4b6e1c36b42f6a0c51198894f5417a945c38bfa9e70e1af209113a725a70e16aa0b6f37615c70e17ea7ad4a8e1d50c49d865188a0e1c2fd488aa7fd4af61dd464179d6ec384b79b30a9d870d793e615db0e580208a7055385a9c3fd6161b058d9c69295871e250f8282c141a723799054c5f30e1a1216113e425b30eae866800a661c7e6419b974c3850d824ec198e4f42a261c5e54a08578c3ba2a85d92b1871e5904ec85ae29187176904b482322a18709d1055c8e59416817f438f4d85d6c154e4568a7a1c2364ee0a0cd8aba1c2ba4e68608f505fa87d9cc34a0c6ea5a1d7414f3497343aea187d9cf19a0c6ea1a1d1a949449) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb0405833ac18921f131e1c8268c2cda1fd2b1cdd2a6c7d424c9abecdc2e5cc55a7e0b0b0892884c3825620b2cdc20041712729b0b5887ac41a6e08b7068085d5cad366ec30f268353493526ef3041b55a6e7b720b2b0bd985c2c1896280517fd52a6ed2a67a20b94dd8a6ccd4a0966b14dd1a94a3d25ec304e79e26c99370bed2fe0968c4e14651b2a24dd2dccb461789b8f269bc14ad5269c2a44dc58b4c235709b8f4c8fa843dc217eb040d8786c3fd60c1b048d858ec3f360c7b0fdd82d64863608c906e89f50cb18616d8a18dc29242c12621aae8dd43648d4a73c4a68dc784c1a8a16d322f15946e14363ea126295e46e2f8a0bc5046498324fd5251b32d185846e3c2673a90b088586cb5324ac92fe085dec1b12098917329086c1682206704f88224c8e65621b8bbc94ee2843778c90bf889592b8370bf53bc65b06e874a32c0a60dc238c3e66177d0bfb830743ffe55eb04618330c15861713064b85a5c116e0ab70fc782e7c17be097f0f7f823fcbbd616f7067490facd3861e4d3d7596b8a87d70c7904fa9bc2abbd70c850ba69bf3415d24322aaf5c7ffcd5d61ffd0f8b85cdc171e169f0b6f859fc2dfe177f377597cac19ed6eeb8684833a42fa269c30f269ab8cf5d7408b390999d4ad5d71fff2f95982ac915678ab367583524de560936b675c59bc3ffe6f2b0fbf833fc122e0d1704c78227c11be772b34e1823a43c9a094d06df87ffc18860d790b0885a14770e6d252fb19c48418b60a5b0b2d87fac1836161b0f8d8356c3db60b3b066d8221c15ea716b0fdc8837cd5561f2eb8b5c20043ffe7aab0f979914cc9aa45ab051a999a44ba209ab06d987bcc17161ecb0be5834ac3ed608352a35829942f4a5431046482fc4c0d5546bac358232414e217ad22d6561ae10020929052482fc48756606bb7d582d444f8645c906ba5beae183a0a1d069885ea418a2086d05a0825d4d9421e9504ce85e8415ba4cc2a1d5c7ffc2e8a086505e28e5bc3dde0c530b8294d8a8b571fff0621832fc8f4609ab06d5836cc2f660a8b04c585f2c3c561f6b05e587fd43e62660b04585eaae18862a653555c7fd4b9560d3106e89b82c11920a652a18572ae18a21e510b2882d042db208c90fe295c12f1571fff047b87ddcde5548ab8fff85c7cde561f1eb055c7ffc146e6f2b0f1b57cae2fa26152b795c21bc15d2572abb95c31e4f1a5572b85d79832c2f721fb9063c9ccac2ede712ab995c28743c260d5d05ae8380c12060b03044b87cdc173a0c5d057b95d0c2c221e4d0b429cb12e2571faf284596f2c13620db105d8836041082179704ab8595ce90657433ca585a1418b60a5b0b2d8253417ea1feb060d8586c186e0bfb05c38229c174e09fb04c38269c19f62c0137e585e94422a0d6d29049b14adf971e130bb28209410a616ad3e5085a5416195bcb850e9172c3dd21e67042e87974176e43230b4285844129a2cb9201498a2c191d45cb850e9cb2c11220c9105488299c2ece0d670b42858441a620a9b0b4d87a6c3fd60c1b0b0d87aec3e8e08bb049d9c492e5976df333a9821dac5970865053285acc580208a7065382a9cd4c61feb060d8586c2c761f3b04e3826ec14364b42b065d8d2c18ce0b970f7b8299c14ee0bb70bcb825dc15ea7ae3318556d2e17ea445506bc8fa84833a4162b1a5c239c16ae5e4abea5c784c18b6165b1a6087fac2c360d6d04538e24af29716850b089634ad2971e13054d8266c3fd6091b045382d1caf855e4bb2c585dbc3ece438b0f6b8307c143a438b0f728379411ba1edf0bc0829043f3a165d3c699a70c3c9a63e30b428310c1af2161132459d22c5502161b0b2d87f6c1476093b0f63900a46b0e09890bfe87d6c10120cd9058d83164143216a72e228bf946305438bb04587934143a1685282987ba42f1e3860b2c5c23d43ece176f28c58583c183e718b85e69414aa3170a1d264585ba43dd21f97042e87974f5c657430f2682534191e168506bc858441ab240293145c34ec2c36091b0bad8796c6b0d4c8b8fd79c22ae9171f7b3c45833eac9171e4706a39e22e3fd6161b06ad8596c6b0d708ba8299422e3c9a608b8be895d0a81172c0139d1991a4154d6f0bb58585b8c3cd60d6b1d52836cc10e60d6133c95ac2e3c9a174d282985bdaa617174d2c8a58c2e2efa61532ba187934abe56d0b8fbd833ec3fd6161b0bf587d1c12763ea12bd15a42e139a5b52a485d082c2d7d710b8bad833ec154e5a533c615f82ee752595331695b82e13a20dd105a09e82c1191660b8f4882d44bac57a0b8bd6879c49ec16a0b8b0d85d6c9185720b8fea85f54122a54a0a105c28743c261fff07018340c172617930fbf91f54c0167ff2ac05c7aec13761feb060d82d6cf6c5600b86b29353280170a190bac5ffce155a6ee2aff9c37b416ca09eca7f9c7fac2fd658e4abf9c3444172d67f3ab8e8b004d4457bf38574980d2b7e71e1306a382a9c9cc62c60a9f9c59a42dea6fa2a1f9c259451f97df384008d30c18396df38b08821da9be70a1b1f5089b0aabe75053043b597cef3e6177d0fb75e7ce8646174d0fb75a7ce1b2a6ca13f5285b52a3e70929046893f8c10da7408af79d414c172d6ef3a2799b3cc3e8e08c7066387fac1836161b0f7d87a1c124e1ea70bfd85e1c2eb60aa720d95b3ce6e826b5306bc983cc95720aa6a279c791c1a8e1feb0b0d87d1c114e0b273874583ced2a670e904938349c164e17270ff58306c2c36091b06bd879ec1a767a72a5b9dcae42c360c9b0f4d85d6c1bb6173b06dd85dec19f60d4705e38209c154e0da70bd39c6cc124e0d270b9387fac1836091b0bf5820ec170e1f4704c3834eca8e57a739f509054c762657a33f29931cc17da4fe30b5687ab4168a396ea639c2db41ada4732aa39c784cd0e61f85042282b5ce9d96873a7d98784c13620db105d897ecc1ada57e2afd9dd79410c60c4ca7d9d6eccebca0b6d0464835e47d4270a8add9c784c1126086306b682fb49fc61ead06129b73412661e81050e835e47d423da71ba095e8c82a6) (ReplayFast.packedGroup 6 0x8ab06d9821cc2ce609f30405829cce2ce706706a694feae2cf0a1d0f099c49c2dd21ee904f48797416b2093b069d9e78c2c36091b0f569bf242e4e69bb3e145499e3f42295104d987ecc14e60db30439859cc13560ceb04558f6e486460d4d30339c19e17ee4b7305975819ee24e2cb906fb824ec2c366fd8a7d3c36bc3f5e67a6abd3def0c183967a78ffb9649a8f4f179b0f5d82fec170e7b26a5d3dbc8c2c360b9b042d829ec1bf61ffb06c387e1c70c20d09329385c3c3c266da33191831f486460d4d064790c9c814e733b04298207414461e4704a39d38c3fd60c1b0f318356c3d760d7b0be3822ec134e43633c5387ae43f8a09b90464830c4ff7578a7a693829241bee0945158885a5412e243b8a053c784c11260d6d22938218c3fda1e470ff587aecf64f17c70621825542c9a0a09055485aa44ddd432784539b34c3fd61ead1afe5349e11920a2529545549e3cc658ccb293c2ff4c6454527863185f1418095927b9e19a49e16aa0af528935c49e12725a3aa893d0fec8d4a096f0fb39321c172e6947040082e2414b2774121d291d042c361e9b056d8376c2e760dbb04bd85dec148e0d47041382a9cde4663fb25b99ed1c864623c1066a8235448425c1b05bb8a704ba7647472f6385ccc164a08a506d28f0e4872a1f6b047582bac1b6617b30639826ac1b161fcb0f458350c15b217b71bcc85ce4adca4b050568824d41a6a08c1279983122bd8f0801060e9a4ec9e9a09ab06d5836cc2f66098b05e5832ac97c64b0506609a31c133a58c70f898314c190643c30bdb85cb49bf65b94ac63c5b14d19168c78f098220c1bba43c30b2985cb43e260bed04e98214c11da17b704a28cdba8e8f73db0fdb5ed1e2cfa3db9069582cac2e565c1b06d985ecc10e60b7704d585c2c1b160beb0b45833ac78725d7b26ec5a51eee82161b05539bc8cc7f66847063e8f6e41a560b2b0b959706c1b6617b3043982ddc13560d8b0b45833ac78727447046c8586415b25e5326ec5d11e2c760d3b0ff58246c3e8e172734745a11e10020c1d219188f04b8360b771f1d8265453825d3b0b6a85f943fca099d0b40834f4b30e3c390fb5823ac1b6617b304d587f2c2d5669f306a185a343c6a0cbd0590835d2b30f080105c4948c4d2764f4d28f9826ac18920db30664820ac1556080d38dd831dca50e1f1334649130c3e424cc8a943c784c18a65b950429833b418c64c24a643c2964ee8250d921d291d042c361e9b056d8376c2e760dbb04bd85dec148e0d47041382a9cde464b730be89706cac0e16610bb09381c2cfa3db9069582cac2e5608ab06d985ecc10e6167304d585c2c1b160beb0b45833ac14e63c3914a8820dc3fae5d7b39ed8795a9c0f4323391d8cb22ac0f7a0721918353414dd7a07840082e2418fa167d1edc834ac1656172b0455836cc2f6608730b39827cc2e160d8b040585a2c14e64007055885ac4e4765948a003cab4414de0d4d29fd928ecf236176525ad820bc15b24ac2adfdc2ce415321f4516015cfeea3f608aea9fdd05d4f49963fba5b985dda87f70d0938c55f7eecef61fa127bd957ea9bf70a49385c93f8aabf761fb0fef8313c107e7f7b0f9f997cc2c2209f6a8fdc2964f27561fb860e9dbec153a0bdf24dd9fdec167d76fb860e9abec193a16df24dd9fdec127d6afb84889c5ecd9f642fb2e7d8597a85f749bb3ebd830fab9f70bf52d465b3ee146a58faa67dc2004110249bb040b593ee10020a8124dd82f5ab1f7437b06f38317c2c22177d0f3b85d34cf197f7b8bfa9ce244ce26f22a7bdc343c149e49bb341a59deee6f60d0f0527926ec2e1e17f536d15cdee82f617af31bdc7dbc86f749bb04375f5ee17ea63c2aebdc200416860c83056c87c4c4a4216c50636878843fa609a3054c5c5ee3eca0a5f24dd820fa82f70b552f3d5f9ee9cf60a1caf3dc2874b6a64e7b8b7287b94835232d8b33dc5fdc2ede7c7b0fb28343c83867a950b2f8317c3dea6994be3dc2874df761ee904f4879745972093b069d8586c12361e5b06c4829c452027c29041293aeaff77576d06fb57eee14b24c3ab7ddc7ebc14b251c33d4a831f4e986161b0f4d85d6c1bb6173b06dd833ec148e08272cdd8233c827608250fe29fd0cc1923b870476566ee9376713ab4ddc20cc142549bb85aa9306ae3770801060e85f943fca099d101396cc42d014ebb850e87ba413d20c41165c858ec1a761feb048d85e6c1ab61ebb0f2d85ae49daa358706e882422e97741a91801552ee7abe5cd30b0d822ec12760c1b06ac85a6c11f60d31055c85d92fe77080105c49574c1912177104789bd62ce777fd9399d820741a1a1e470511890e2e6771e130b5687ab4d9a60852be9dc7f2412e15d3b869585cac1b66087304d5833ac78724f4cbc9ddc4ec3d0a1f6eb49dc7dac96520ceab89dd68ec3edd513b960095634c595413b8bb28791411920dd128ed834c410a217d935b18d0e419b15a3ba61d9a82cca354a3b8582826bae4771e4d2f7983534106e4b73395c8586cde454c3b8be89946c2c361e9b0bad82b6c1bb6173b06dd825ec2ef60cfb05238351c104e0aa73a2a9cf6cd00157dbb7809f82c1b1209891c5387f24cc814bdb8f6099882e7b7455b0bd298b6cc3b6162d0b669ab6c2f6e75190f228fa843dc208c9040d9476c18361f9b0f045476e91723564b0edc784cde464d1b04299436c18fa3741276182b1c16360d1b1f5093762d5b71e4d0b669a70c18fa4b5ab16dc784c1b9a6f23268d8214ca1b60c7d1ba09a70c158e0d4d058d92dcc1a363ea1246c5436e3c265d1b0f22858a4d1a216d905f68284c2c66092706dc87fac2c6217eb245152d6e3d32709b046c858ec3fd617eb05dd9cda4c19a177904e8837444a71455b8f0985d942e8a0dc5041287f1410a608c9062982eb419927a5b063e9a70c3c9a6f23224d82fb2f4b7639b0f26858b42d9a69c3342d9966c160a0ce704f782fbc2eae16ef1edc896e42f621e2905288253ad0b70b893ecd9cab42eee0c77067b85bdc7b720b2b0b9585ecc10e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0fbf833fc14fe634f0f1f55d3e3cfe0d7f2d4751d3e2ede0d6f2d4756d3e3ffe089f0f4f85e7cb51d534f8bb798d3ebd1e5d4ea1a7c7a14e71d7d4f86cb9a03aba9f0d7932a75b53e3c260d47055399f0c58c1654f8fff94e3c11220c91054882d241a2e09810fc096e3c3cca096506329013c16620a1d054d85a6c3d36099b0ff58306c2c36091b05fd87d1c2fb608bb049d8281c168e77c3040e87f542faa438f048a82ed41aaa1639043e9002a809f0b310b4d8266c1836091b045d8371c168e081d24008359ab71f0b310f4d8586ceb1d738f84719d23aa71f680105ab96a3a871f0a1d2df98586c140e0cc739055d63e143a093b05038331cef8617d50fea82364162a4fc2a8c7c2664ff51618f8f2282944b70a5c78af47c5fd4d0016e8f850d828ec12760cc7312959a3eafb608c8a347c7accf51f0ae93a7656a3ea91e086eb547c28743ffe16e50f728587c2ebe08df2e47c2ba4ca456c8fb4079323e3d665d36ba47c7accfc6d548fa4479623c175e5b52bc47d014c10bd588f8f3282ebceaed488f8f09824b41a5a0ae90bfa9883cee1e0decb787c2e7c12fe470ebb87c791c560e77c2b387c7cccd2ed470f85749d5daf61f1e130fa4859242d260a2f053c960d415d217f505a79a43cef861f47056387fac16360a9b068d8e792d21f560f0bf58206cdca61feb060d825943c8e0c470ff69183c11d9560f9cf289584b2ed460f850e85fac1a361feb058d8201c158e6794b107c24442fea0d792ff98791c1a8e1feb0b0d85facb2ed440fa7fb879341af2500eb407c5ffc107e0dff36bb5403e15d20d6f0bb7821bc12227e7b3abb53fde15d2080105c496ddc4a06097d069582cac2e561f2b0455836cc2f6608730639859cc13e60a0b04a5821ac3cd61eeb062587f2c1256080b04e5833ac3f160a7315689f3dc11e217710b4083124d5ee0ba5052298ddad5ef1625066282be45d1a1f130b298278af9ef080105c487ffc19121f09046085a043c420a21127c85894198a08c50f898312413920b79188382a8c19c6096d05a99d28c2c86785305ba56dde2ffe083f06ff87cfca6ef09cd3abb58dde3e2608230f918278abaef0b053f9d5b5de15d2637b3abbc2444e8c555778bdc87ee410f2793b0f57565ded0ee0a1cb4bbc28741a660b331e1c87dac11d60ceb06d985ecc10e608cb04d587f2c12561fb30b959eadc1bfe17ff041f9a6dc15d25077063e8f6e43e7e0d790bfa824445502161b050d9a1de12760a0706639508aa0ef43233ddb87cfc1af27dfb1e8983534acc62951291b96d2c3d7d7bb78bfa835e4fbf6091115408586c14360a0733f99498c5502161b050d87fec140e6c632bd39ae8c3d5d69b7847a82ba41af25eb73f5b9efcca7457eb7857a87cfabd6f0af50f9f8ed1c2c360a1b050399fcca7457ab7850e90cdc12ba0d5d0f4285f4415d20d792a5b834fc7b7250b721fd82bdaa96f0bfd0bfa824447e02161b050d824ec140e6f62a85bc2d5452a2574306a685efce66e67370b5f87bd4a46d6737af2a82ab42c36081d050d8fa84ead97337847a82fd4a46e16bea19bc5dbcba6d7d379d7c944daba6f1e85369bc2ba4e46d4d37b49b835943d6616b306598293c93767da2b49bd84dc15d255553efd544de15d272d6b09bc2ba41af24ba6bf1bc2ba41af25183396b538de13620db13c5c85e5acc6f6b2336eb518dee06e0d7904d8836c4f2861796b91bc35e4e5ad523785c4830743ffe0d430441826741b2a69f30b6a825b43c6a4d14bc1bc32c410ce0bd705749c0de3d0a0d793493580de658272d6a01bddd242fd57fd78688823dabfaf0a1b1f1c9575a9faf0c5b0b2d87fac2c3608a7067d9e30ab7af1f5b256482c6c2d4e7454a9ebc586c154e7454a1ebc7ffc3c7e49bb057f5b75efbf608e305b79cb5aabaf0a1d0f0985fac1a3624c70ff582c6c2cc60c63049382b1c19ba5d0104295bb5e2fd60a1b068d8931c3fd6161b058d8249c154e0ac723d45cb5e10020c1d0bfb9bd5c3eca08e5067282b941bce16d706878207c19be50d70fdc858bcad4a174ea86bddd94b8360c5f0b2f87bd4c7296f57a7d387ee410f21ea504d2832943f5e53570b07830bcad4a0d4ea9abd195cb4ae0b5526ab9706ca3f60d2ea6abc28742dd21ee904f482e043e1e0bf706fb9ae5c17ea71c322c6879441a12161b06e892a34173631110f2291df28caf0a35212b9695ee4ae170f0bfa9f532e4af7765046795a94125d425785aa87bd4a92e7397282b82fdc3cae4597242b90c8c1a9a706721a15215e18fa579724d45415e143a71270fcb831043cba6b97068499e5cc92d5797a93398d9acf2f639737918586c3ff60954b5cbc2edc2c22667ab9cbc599cbf760b66b1cbc2874b32e4597389385ba43dd209e90f2e976e4176d459785fb9226c3f6d599786849fa5c3cae7067293383534c6ce4322bf4bc2874e24e71670b74827a43f2e0c41042e879741bee0c7d324b90c8c12aa0d4d0ffd8323c2c3650e73273878c45971549785c79cfeac92f0a1d370b9499cc6ce432306a69c19ce24e71670b7487ba413d20de905c08310410ba1e5d06fb8323ca1ce2cb90b18878c4c9ce161b053d837ec164e55270b4a92f9ca22e0a230b5682514182608390bc68808411755117a2e9835b410c647a732e98304adc2f0a1d0f099bc8c2c360a1b05cd824ec14f60dfb05438361c198e0b27216985ba43dd209e906f482e041882085d0f2e82fdc1bee169525f383034864e55273bf38214c5e060d6d1deb91e9aefcf1e13044990ee4648616ad040e9f4ecbaa94be7b0f39bc8c2c360a1b049d8361c3f0e0cc70593828743c2642d30b7487ba416b20c7d219183534ce760c8eb0f3c2874a4ce6367219183534e0ce712738b385ba43dd209e9042e837dc191e50e706ac858c43c6264e70b0d8361c3f0e50293fec9174ac9cf1e130621832ec178e0a39041c82b4c1b0550e78b1d878ec12760d3b0ff58306c2c36091b06ad82fec170e08a704fd8261c134e0d470b93906cac6cf0c7d1edc834ac2e56) (ReplayFast.packedGroup 6 0x93b059387a1485a5747f8b1f9017c8c5e5f9f39b75e1fe877e6abf068285fdcd0020ae90fb39aefc8cde49bb310f87934f95e1e1324679a03c3d66176f381b5aefe16aa53bf3f0f87dbaa77f08e32fcf9a17a877f08f50fb39dafc1a0a17f7340082ba42fea64af24dd9887c3c9a7caf30df85e7c955d61bfb40787acc9d7e09312bef9cb5a9d7f0d7931675dafe3ffe623f24dd948fc3d1e17f505875aafee57e17f72c5f5cafe10021fff0f8085b9c17ce09170b8b980fc11c649bb2fcf933ecf17f692f0633562fec17e1ed70b0f87b7ca47e603eb05fc7ffcae7e1e4d3d0f95b7ca47e09cd0f1b55cfe3ffe5d3f046b878dc166e0cb73cef926ecadbe534f0f089acbc172d5d3f8f0987ffca47e623f3d0f85e4c3efe0dff057487acce47e0d790f42928fc1a9a17bf39678fa842fd60a1b0ff58586c3c8e175b040e8b3643fd94a3fb97682bdae47f52ef069f548fe11c646deb11fc7fdc3c261fff301f87e14108a0a0f050f8587c113e179f042f9e87c15d21eb30f269d3b2c07f68013bef87d94121e17df3f6f820faefbf176f23ef55f7e3d0a501f1f5051f7e183a5ddf0f4e87f7c3d665d370f26858b4185a5c2d0f3b5777eebbe17f739d79b23aebbf0b552e8f999bc3c9a7a1ebcefc20043ffe0c8105408235c3c6e0cb70f5b9fb7ef43e1eb30f26974da9dbf1eb30f269e0daadbf08e3327d91b7e10020c1d0fff9957c3eca08e5067282b9413ae0a1f05af87d7c15be0ddf05749757c16aa7f5f047a82fd4a616165f0f3b9022c2d0a6394bfafdf57c3c9a174d2144879dcfa96350d20459bea47a82694b0b3282bd43e620b512918835d2fabf0af533f85757e18be17f506bc82444f1ca5222b2afc7ffc9376745f352f87cdc3efe0d3f3f2f9fc7c953e0af6bf2fc5fd48cbe17bf05669242c19ea241523e75197e169a09cd3ba69242ad4bf086f0fff9f17c126e0a7f2fcf9217af8bf6c5f06a4951bad8bf5f9f202f9217ae8bf1fff06eb8237c3dbe0a5f2fcf9cc7ad0bf7f1f2c4f5217e3ffe7f1f29a79627caa3d405f86bf9947c2c7d5f9f8fff83214f73e175f053f835fcf0de163ebdcfc7ffc873e16df0b7f85dfc127e09cd2a4750e7e3ffe759f048787a3ca8de0b0ebacfda004933e16e705f382a5c102e0ae929bb5267e2ede719fb34f922bcb51e1e4d31379103cad3e0a8504e682bbaad3f5a9f043759a7e2c3e091f04e696d3ab53f1fff3485879ba953f0d09394fc784c3ffe4c9f224f82e4c3efe0a2d28175327e3c261fff0f499627c19fd449fb28f87f34a69d589fb04f828b4e63e7b1f218f94d3ac13f1f7704bb991bafe3f4035230f92c7c8e3e591f398f9cd8cb51d471f868882bdaf63f17490533828b4a69d4b1f868887bdae63f1fe706eb85f7c9a3d431f86bf9947afa3f462f042f5747e189e0b552ce75347ed51e0a2d04bb5547e3f9a08f6b28fc7ffc2c6e682f053f5647e3ffe7fd6b48fc79348d9d491f8be698d3cb1ca0a1b29eb9bb5afc3f0a1d0f59830b4cc3e175d30f79b3b2cc3f476f23175187e1a221796bd0fdd07c16aa7c1f0fff9887cc1161e36b10fda004f1a65742be0fc20043ffe1f013dd78245ae83f1fff300f8599c17ce1617048b85c5c102e59cf04cb5407e806e6cecb00fc7ffc97de0cb10fcb8235c3dae0a370f1b82cdc196e0bd70f5b830b4ce5d4bef850e8784c3ffe1ff723379fbbc2eba16c30f6187a4c132616b7067f85ffc17fa1e850f59830b4102661efa9a793fcc124d7eef8fff913bcb0de7aef04a0824dc3e6e46eface7826daf5df1fff39778237c3dbe676eb977df9bca5df1e130fff85e4c3efe0dff0f59830b43d0a0ae906bc952da89df0a1d0f0987ffcdede0d5d05c987cdc3efe0dff061694fcca05d6f6f8fff915bcf6de08df33b7c20fc8edf0c2d35475edbea7e6736f26b78217c86dd736f8fff829fc8c5e0b7ea1b7c7ffc9ade0aff26aa9a03a9adf1fff236795b3c185a08f6a2b7c7ffc12820d49049b826dc185a534f068894fcc2f2d7e6f8fff911bc11be0a7f057f85f348d9d666fb54796a3a8cdf1fff0f1f8297c1a7e163f0beb85cfc8f5d626fa4dd9a004d8de173f37d75b1be143a446f0bae951be1222646f84e694d3a88df70af3c37c2734b51d586f8fff858dc2ebe0a7f0f3f835fc16fe6faf34e1918badf5f7baf052f834fc2c7e170f23d7dcebcb51d7bafaba1831e413ea1f673d715cebe3c9a5daf0f0f926ec1b9a1f9eaed7dd6bc18f269c304375d6bec35e093f040b9c6bc1a120dcd0fb783214fb9971af971c9bcac3edd61af8be89a70a835f6eaf24dd837341b2d6eaf84e68305a9d5f7f4d3357926ecf55d66af86cb87a14a3057aaf860b82444ba9d6aaf8b089aee2955f1e13364787e14108a468f042f5f2be3fce0dd70b0f85d7c2fbe4c8f38bd592bea15e1fe706eb87b7c2fbe48af852f9c2be139a6a8ea857db4bc19620867046b828dc166e0cb705eb82734ce5f534f2bf990cbc3d6e6b2f8bfa82ba48ea6432305a6820da865f1eb30bfa82ba49aa56d2fa1e789054825e0d490f9b85f5ce25e17973497c28b43c22534eb897d1b3c185a6bcf04db504bee45e0d6f3b1785d24b39e0c16bb17de8bc1afe163f2317c30b4b51d7a2f86e696a3cc19e09110b9f5c8bee85e0c17069f85cfc2c7e1f3f2d479af3cde55742fa5e791f3cbf9e702f0f3f835fcd05f1f77051696a3ae05f73632817c35bcb51e534f0f0887bdabf9f1749044b87a5c14ce0a2d0f0898d3a8f9f6bcf20e791d3ab79f091131a75af3e3c9a7acea5e7c365c16fe085f057496dda879f1f332ae7826dc1b2e1f3f04e697b3aab9f69cf06a487cdc2fae59cf861691b3ad39f51cf060b83734bd9d51cf861697b3c839f1749044b91b3abd9f5b4f2ba799c3a9d9f09110be69fd3aad9f0b550f1691b3e1222534ebd67c321417c608cd18c38e40ae59f680106b798b3ee99e0d7f3e67d6a3cb99f49bb05bf87acc9ef174cfb067926ecd19e7d4f0f5985dbccf4d68cf8f099233e3f0a08450bcf9e23ac19f5a8f29a785cfafe9f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe01068e8317dc4821fb904d2832942c5e174f5f50944ecfbf608e32e9b6fa862d0a9d210f3b67a863c2696a10fc2821142f3e091f2029926edc60196a1e1508341412ca1fa5063285a143d0ae2a1712087ee5e5420b3f24dd82ffbe543be2104fb835dc2efa45caf150c230d7c421ef6e150c5dbdc4821fb90f5282694194a8ca10557966ec167d8ca1d250824bdec8208cf289d8238ca6ada4a1a4dd955dc3d665356fc50c20043ffe0881058887e9c2cce16e705f38585c122e1717054bb89042f721fb905b3a4c04102e4cfb28fd67c8610020c1d0fffb64843eca08e5067285f9c13ae0d0f050f82d7c3ebe0adf06ef838041a3a87810bdc87ee410f209a50652858bc2e9e0ae949808317d3a42513b3efd8238cfa6d9d2184b287a143fbe177d0ba690fcc17d20d0b0bd98332cfbe61ed50f7a87e848386165eec90e1f041a0a16650f32825943f4a0c650ffbaf88412820d490f9b87a14136e49bb5d206f8863ffefa210f208224419220b490ba48345c112e1e970f4293abc1b2e17f524dd8305bf4431fff0f4282a152442175f053f879fc1afe488f05bf926ec2c7d9221850e87ffd984216e50f728587c11be1edf0bef9c5ec16aa5c8ee610edf05f042169f0f4f85e7c10be8d8124dd87ee4f61e091efc10c28743c2697c10ffe8380c12060b0306ff837bc3e6649bb069f824442fea3f012c058586c1436cfc1065787ee4881e6abee7e0c36e413a233c505a06df071a820b5521eb65f074f8249bb3ea769f068d9e173f369161f06143a1fff532085ee43f720879063cb97041a8216e90f74827a41bd21e67062b8783c2d1e098f0bc78213c17020c41042e879749a6e17f50b87926ed92820a4ef2e0c28743c261fff75a0835743ffa0e03048182c0c17261793044b87cdc173a0c5d0fbf832bc1b9e6c7905748586c1436093b0f63937cc7d420c7d5160834fc2fea2d431cf282a6c2d361feb060d8356c3d7608bb79608219414ca1eb904ac830e3e583a4c113a1836e43c8a2b01197068b0618860b55366185ff41a9a1eb30bdfa93055e8290c10ff58b50c3fda274306ad82db491c9a4c18bd287f14a186c7410ff582a6c3e76618f061c8232412b20b5b12298306c137590c1d7a087fac1ab61ebb06dc87ae414620dd104ac92394a975af41854d87cec3ef6176573a0828e4a31e0d58f3a0c5fa42fb25c78e3a0c356c3d7608c912298294412b254baf5a0c7ffd46821e170b1b85d7c14fe0d7f05749f33bc6835ccf0b1f68d063ffed541067f8345c126e089f046f87cbd1a820b552cdd635063ffe7f4f0488878fbaa830b57047382875128216e50f728587c2fbe5c8f05aa926ece2f6c9418f599b4db12831e135f20926edc6021eb37f2087e14108a179f3d477f9062ede7d36df20d1b3c2e7e091f7b2082ba411c61eb337ab7d9062e7e092f046782ba4a2767dfad320c7fdc1ade176f05abb6903748346cf0beb76906d00208e771207a9063ffe1e170b1b829fc1afee240d920c5e5c19d2162d231b789062cde17f7060ea9104153a0b9f05efa5104167e49bb05ff87acc3d0a6c1b06e6998db28830b551e819bc3b4883080105c4a1e043e0208810b8887c442dce0be7058b82405a6020c7d5fc08205d80821e85248f70106132e1f332fcf9e2fb7f030b5524dd859f47b7208fd04cb82cac2f661e850b858362c15d20d792dfd9ce5b0f030c1d46c0832741a6e169f0b6fbf60419ee0ce941c0926ec13fe1eb30b1682614e5464fa6c1c0da4bc127dfd81d6c0824fddb020c2d2a477b607460209fed6c0d26ede60209fec6c0c784d95021f8504228235c143e161f6980831f58d02b68124dd8f6e410be0d2b0b95822ac3d0a1eb306d9821cc2ce609f30405829cc55a2295105749014c1af21e4d0bb2975dcda160ceedb40c247cfa3e661f0f9983214e33dc6818b3b833a53502091f051696d3b350349bb042f87acc99d9ca81e94085ebc9376f3010fb774a0610020b897b8082a04156216b10f6b828041a020bd76980ad204172e0a2d2bf994d3b69039881068283214160a1eb70bab87acc185a5fd72c7294d3b31030a596f80836cc1a5625030f5b87acc185a1e8529a79639414366b490b0d85d6cc06ddf018f39827ccd23e59490f84859a415c1f701e38087d9414be661f041f87ccce8bdc701bc378317cb51e7363758087ccd5601eb01e580aac061b9a1f6ee580c238c190a499ef980c7acc1b9a5d36e980c239d8601930185aa91b3bc603085f340768c063e665f9ee180c5f443ffe45ff069982ccc3e663c390fb5823ac19d60db30bd9821cc119609ab0fe5824ac3f66172b4b008250412920d49042b824dc3e6e16b704db82ba502021e4d06169a70c8cdd8101df0096f3c2fadbe0185aa9a70c1af21e85271b83534186e72b90b0d92dccda9d9601fc0082d542fee69c30f269a00415d2ca0149008217c16fe680ee500c784c172617930b8b82cdcd2ed92018fb38784db802ac0104c98364c196e6976ee00c7b5c2c3e175f3d5b6b007e80208d7051b9e0dbe8031e1352009eadc125a0d2d353f690063c261f8504229014bf0031fff54008237c3c7e4ecf057f6a00615d29001048782a3c1b1e5d1f058764006effe16e705f38585c2e2e0a9704cb8205c185a4a62bbffc2874d7fe0d5d059b834fca39e0dfeb5ffd0ffca7fe09cd233754ffebd9e17df333750ffe11ae1ed7051b832dc3d6e0bd7061685fd49aa545ff840087ffc85fe0c8106588235c3dae0a370f1b82cdc196e4aff05eb85fd4d25e6abf05cb832143d6e0c2d21a752bfe16aa49bb34e193b7c3d6d42ff8fff9e5fc128209b106d882ec412920d490fd38215c126e1f370b5b82ba49afe0b5524dd9822c136e1e4d0f5991dfc2f2e0985231b51dfe1a9a0c3725bf87a1496e54b7f850e9b53c2c360d870fc38331c164e1e853569535fe2fae692f0bcb91bbc190a523ebcbfc35bc3c261fff3c3f824b41a5a0a8f0baf829fc1afe0ae93a3f82d549376608b05bf879343d666a7f85f68791c1a8e1feb0b0d85fac3e8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xdcd05276b3863ffeb4e10bf3906bc1a2db4e18fffae38413ae093704e685f5c93760dcd04db6e3862cde1fff40708587c11be1edf0befb89042f720ae9507083734e2f5a0e185aa82444e97580e1f3b09a0042f5eef60efb0c2d549376793af7b0c2ebdeec20b5506e6add83eec309cd04376dd86937617ff2abbb8903cec31fff056f87dfdb6c249bb06e6837fbb6c309cd069f66d86143a1e130fffbe285c2c2095d06ae82d741c060903058182e4c2f2608970f9b82b7c3dfe1f7f6c9082bdc19d29561069f87844e53d9561a4dd8f44c1bfe16110f59835e4947e43fb0fdc832bc1b9e6c790b0d8286c12764df35260a4303c2c31fff53308785c2c6e168f05af85d7c14fe097f06bfba905b24217b90fbb82ba4911e168571a0699863fee1fff4e30825043c92094904eb824dc156e16b76c9085e5c19d2a2610beb9187ca69da261a4dd826dc7a261eb3592085ee49c6d9c618fffa9e8411fe0cff068b8227c3ebe08df6c90823dc11d2d7a105aa90f5c130a161106bc96f5d80c20865053293f5ce2160d8904c48586c529e6e8ee030ddd04bf826f010b0d8362413121e9b210d99a3c155209f125ed9aee3af431fff3fa7878443c7da7a18574a0e843c820891064885f9c2d2e1e9761d083425474249bb06cb835e47a261eb3355768e86d25e0c16e1d0e7c8414cd83a1850e829641af295a10fb285b943dca161f05ef85f7cb91e49bb36476568610020c1d4980a7a8411ca0ce5050f8277c1bbe) (ReplayFast.packedGroup 2 0xbfb8200417121fff6b7082a0419620849043387e5c11ae1ed7051b878dc166e0cb7712085ee43f7208790f2bb7d84a8de0bd6eb70c7ffdc5c20d850f738335c2c1e081f060f85c7c3e3e0a9f04cf8367d25c21e1f24ddbcc043f3d92e185aa951bbc5c31fff4db0ab3841a1e098f04e685c3c9376))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106)) (b22 : f 22 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 52, 65, 79, 84, 90, 110, 113, 123, 131, 145, 155, 169, 180, 193, 206, 213] := by
    by_contra hno
    have : (pos 22 ||| pos 26 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 65 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 131 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h52, h65, h79, h84, h90, h110, h113, h123, h131, h145, h155, h169, h180, h193, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b26 b32 b39 b42 b45 b55 b56 b61 b65 b72 b77 b84 b90 b96 b103 b106

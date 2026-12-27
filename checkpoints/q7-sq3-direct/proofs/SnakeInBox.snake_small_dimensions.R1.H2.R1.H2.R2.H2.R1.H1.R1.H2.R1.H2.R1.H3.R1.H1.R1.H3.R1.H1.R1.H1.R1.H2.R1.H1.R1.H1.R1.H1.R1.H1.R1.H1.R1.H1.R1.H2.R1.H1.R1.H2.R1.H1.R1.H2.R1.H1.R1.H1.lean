import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 1275109379)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 40134925950983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 92919001391241) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221748859011) (leaf 1155085)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120295719893919480815894662))) (.fork (leaf 120295719893927177464438922) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114910844559503) (.fork (leaf 114908697043081) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 99516339658901) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119309428007063) (.fork (leaf 101715094446217) (leaf 119307280490633)))) (.fork (.fork (leaf 119309428007061) (leaf 119309428007049)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 35736342749209) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677)))) (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 125906229469349) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460010125) (leaf 130304812884133)) (.fork (leaf 130303739076749) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 131403384971407)))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (.fork (leaf 131404458745999) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))))) (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322573461) (.fork (leaf 103915996881045) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 65424633159703) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 105015642742935) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 132990990575935767857922200)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 46734412128261)) (.fork (leaf 136616439954784637960077444) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 44535120453701) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 44535388872717)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 61028197556295) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131405532684431)))))) (.fork (.fork (.fork (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353681) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 65426780905495))) (.fork (leaf 135804653084887) (.fork (leaf 122610110881943) (leaf 135804653068439))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509721) (.fork (leaf 142662397308512430324252824) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 139103322218653) (leaf 143871470702081848601379020)) (.fork (leaf 143870437670901272314216604) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (leaf 69825364353055)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 140202699579551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 141302345490641)))) (.fork (.fork (leaf 123709890961617) (leaf 141302345441489)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718396003) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 136905372803241)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))))) (.fork (.fork (.fork (leaf 138004750229731) (leaf 1941613)) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 141303419347177))) (.fork (leaf 132507057856721) (.fork (leaf 141303419347153) (leaf 149916247450678124873580720))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 151125025727869210456785108)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (.fork (leaf 66528306077785) (leaf 113643749955258445950943288))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905641238713)))) (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8523833435) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 70927023825007) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4235779) (.fork (leaf 4268551) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4309253))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4292929)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4342087)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4325717) (.fork (leaf 4342101) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4227429) (leaf 4243813)))))) (.fork (.fork (.fork (.fork (leaf 4276581) (leaf 4309349)) (.fork (leaf 4227433) (.fork (leaf 4309353) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4211071) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4538767)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4456871) (leaf 4424105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4440491)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424121)) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4440517) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424153) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4555247)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13825064971) (leaf 13825564750))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))))) (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 9664421904) (leaf 14698020880)) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 94569274638376) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900)))))) (.fork (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113263120072776) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x4e7642a2815182318b4f26653212f87d26390a47ff139d90a8a054608c62d3c9994c84be1f49929cd43a5387094ca85722535129bc9c8c850c054381510994c85852734938d64f0c3ffc9c3404be028c939700ff2072203ab03c180f9007d803f71160476bc3ff854c6aa59272728c5594e60ffb072703ad81e1e07cd03ee03fd8986c1dba9c340e5703970399c0e6a0e7a070b91604396c3ff81ffe4e1a270f138cc1cae072e073381cd40e70073a439e239e81c2e4a2526742162a53f513640b1509ea1ffc4e1a270f1388c93c2ca25152c88c5594e64ce847fd83c3c0f9a07dc07fb01616676538689c384e1e025f132fa70c43ffc950a3aba1ffe4ceb1e0f0fff260e87fa87ff933e589964a7302ba81fe40e440756078301f200f9207d803f703f781f8c87e9663521098161c4cc02693136089bf485d61080a2efc0ddca3130350035fcf32d37d520268e074350035fe6c1d3300994ccdb8533204f309a1828a826e9223dc3f9485a94314b330008d21024040f2131910de0d7f4360a1a801a8e06aa06cb036780ddc0def2536a37dc09e43b974298018704ad84b7e18ed4cc004832117014be11ce42d4a18a599800d7f4360a1a801a8e0d9606cf01bb81bde4a6d46fb813c812ec096f0284a16f14ad80c3708978bffa6cb9360d1afe86c04360a1b090d4006a206a381a941ade06d403700371c0dd006b1036c01ad89b32ccc0047b820790c52ccc0045f011b9222692c80437879f1191e299e120c845d24794cc026c3211489b16098e4263212b83a8a881e4350010741ace11ba998006c2435281ad82abc11ba99804d8366418d7fa66011b782d4a18a51ffe05622660034fd0d428d46435321a800d440d4706a7035fc1b5c06f4037d01b540df0070503788404c228c098e4263212949a7007be66ac81ed9095c04ac02de212e4174c0bff5219017c5151e8c66024a0a67857d018a1153c0c1e26a191fc9224e8d174346a1a390ca40ca7032a0343c1a5e069c06870cb8015dc062042bca18548b4c16a5998005540228885e042e405b145bd0b9590b7885e994ed05a94314a3ffc998028ab04bb025bc0f6c85bc45bd01710095a0bff45fb2321c18cc05300edf9e7987ff93300143e051103df21ed94cc813cc268b234fd0d4c86a006a7035fc0de2114651574cc026862175842028bbf037728c4c0d400d7f08118987a6600a2a051569013036021b050d440d47035e01b380db04cfa452786ff408a40a8f42462fedc23753300e5ec3ff81ffe0ffb072703ad81e1e07cd03ee03f980ff0a31566742162a66343ffa56143ff80f10ca731cbd0ffe2660132990a8805460809a194494ca8e074382a3fec1c9c0eb6078781e200f9a07ce03ee03f981fec0ff7039e21a801a8e231546b3835fc1a8c4cc6485787b5808e0cc1125520f2f87ff01db989b28a2702c4812fa2c0c3ffc986a1f661ffc4cb4660e8127409382a59072b81cb81cce073598350fff03fc81fe80e440756078301f200fb007ee039d32785266c8937025f4c6a87ff03ffc98bc0fee07f781fe10ff207fa0391039180eac0eae078303c1c0f9007c903ec01f640fdc0fde039d2d3c893c293366532a12f80aea07e96633131a9084c4c7a254a132091ace86a0397d0470663e12a551afe86a006b79d039080a72f06efc23dc98ea85d61080a2efe352531b90d400d3f0e56a1ad90d4a06c2236f0d670238a11c10911305e1ffe0ed74513816262c0c3ffc0a180519028a828b81dae87be618c07b6a53892a14983a4c35261921430150c4a6565350a96454c6cc46072b81cb81cce0735073b039e81c2e0e6e662381cb5899f1366118d30261ffc4a73118aa3fec1c9c0eb6078781e200f9a07ce03ee03fd8986c076e428c93034797d0ca6139c3ff81f74ca730e6d0ffe26110395c0e5c0e5e073381cd00e6a0738039c839d81cee073c473d0385c97d929fa1ffc4a7303c401f381fef2bae1ffc07fe65398e7b839e239e81c2f29fa1afe0dae026322a3d106c04e43b5f0ffe2606a143830dc3dfa95984a3642a302a1a575c3ff81cae072e072f0399c0e680735039b01ce00e720e76073b81cf11cf40e7b032892fb10a180a86028c81458145e4a65552e239990e648572200222eddfd4d2f90946c918c4276028980e62caf01dd0cacf82b902b9c1cdc8b0e054f12b0423180e5f65be223dc973e4bcb441f0ac411a7e86a006b38237d112c0452039921444183c0afa10bc4b178314a11c11ace86b4435aa1ad94bd406a003510351c0d4a0d3f036a01bb81c0e06a9035e01bd40db00dd706fb81b08228c098e653b92eac0b4ccba1424402079151e864a25d705a94314a1588215c8594048b82a3d0c920bff42e205f18314a168a53c52de82abc85a94314a34fd0d428d46435321a800d440d4706a70359c1afe0dae037501be80daa07050378811c5228c04890244013190b4c8a8f43250283814ce8c76425c813940b7885ed17ff4b6f65bca20fa59dc1174120c8d6f435ca1a801a8e0d7f06a30377c228d2a5696ca047046b3a1ad90d4006a5069f81bb80d841146236f06295588234fd0d428d46435221a990d4006a206a381a941a9c06b006b3836b81b9c06ea037d01b900df006b90382837180de208df448322bbc228c0454659f82a3d7f7e049605330169918ec86401b0d0bff8314b09e40a50106b0b4d0468257aa15c81cdc8b0e054f12b0423180e5f5588234fd0d428d46435221a800d440d470352836b81b9c06ea070781b900d72070506e302bbc9636090644930249c94d62a3e11ee4b18450fcaeca58a8449c81aa2afe0c528d174346a1948194e067c069781a700ab8b2e00553022fc1ccccb0202d321601122e10ae46478a8f8314218a50b440b36063b231dc14ac0632653aa185417bc062043050c86a51b2463109d80a260398a39b9161c0bb723b3022fc73343ff894e60ffb072703ad81e1e07cd03ee03f981fce0ff6254632b2523188a26256612b65770642be959e91eb469fa35190d400d4706b381ba80d724002169f047046b3af6bc35ac15c8462a8b0e95810ffe2532a15c80ae82315458712afc1e5e8a2605dbc77d82d4a12f8084c4aa3447b92ab51a7e86a006b3835fc1b5c0471423821220151e88360ed7a1392541472b50d6c86a50361046dd0b5285d6142ea2e18f32d2a682d4c16a5952811a20483235bd0d400d6706bf811c1952a85d6142ea2e183a2c261e3a2c131a1a7e8d4643500351c1ace06b902382124848343ff80edcc273451381620097c09de8af50ffe075bb29cc39641319130e85d605c3285d8396b1369144e04be04ef8e3722c0d134024641588218c2e985ffc1aa01aef044609e0057694cb34e818304a6587ff8c180723436581b3cab1a84f2169a1ffc0fff07fba3fbd0aec39de0b52862947ff03ffc946c8b6f02dc016e4178e0639031d01c900e4c075803ad01e141f2c0fb603f803fdd1ff40fef473ba1944093a10d4437d237e90d400d4e069f8357c94720f2e5f4981db5215e40ee4443a1614650c0a2603f222ede081cc8c00edac6d30fc90fff250b22a387c6a4a2503fd03ab81e0e07c903ec83f780e74c9e15baba84050930049a8abf0ffe024e81270800c8e5703970399c0e6a0738039e239e81c2e0e6e42c48289e26e52318939649e164e81275193ae06512500928291dec0f8621840f1fa503128111d3e49fe0e6d074224ff0e5ea18410b911d0f27fa0f040faf21840794a4f1327ed081d27360b52c9cd42a4015300a9a0e3703a703bdc0f820fae07db83ef8102e0b6702db01e451f4cc9e602c510938229f09be11ee058a23c2b218a137d27664f05134e4e9d274093a8c9d7213d219447d260791939b07715f4987608206010348610389e1ffd27461ffe0f0791190788910105a942dd02dda184d21241df721420b528ffe07ff812f8931c854805bb838dc0e3a074e074f83bdc0f820f8607d703ebc0fb28fba47df03efc102e05b6039b2194493224992421312675932a058a137d108fc587e89064256029381ade86b8435001a881afe0dae06bf0261d151e84e412f726fa24c9824191ade86a003580359c0b1472ca0b1408bf5861058a847f48c71d9f050c028c91604767c10b01ffc48e5247ab246c1cae072c0397039781cce0734039a81ce00e720e76039e239e81cf60e17073732478923ec92b1588125ad0bac114643772377d85ee06a006a38359c0d72058a71df495e0f3f0180992c086a006bf81ba86bc68ddf46a381c164904381c85ef24820b5285b2249821a800ddc0def07039255485ef250e1bec8df746fd21a881a8e0d4e035881ad40d820d5f026322639095c081e420e811c108dc934908a9062942b1018090c02b3881af1a17b434660bf6436021b050c90064903510351c169c8dcf036c10e34597416a51afe06fa04c721710301434fd1a8c86a643500351c1a9c06ea037d01c140de2114602c53bfea369872d82860146488a01cb60b52862947ff1241116ec0c6f031c01ca40eba0ebe03c503e7c0fbc07f503fe01ff9920e8fce63698162876fd228c1dbec6d31f9d43b4642481f840e3c0efa07c381d400fcc07d203a881f880f880efb19181231c3b443ffc0ff207fa039101d581d5c0f06078381f200f9207d803f703f780e74b23024638ed787ff815102026c4760703a1c150d400d4706bf835181bbe48d7075703c1e2a843ff80ca20ffb072703ad81d6e0f0f03c401f340f9c07dc07f303f9c0e78b23003b72289e2bd43ff80b0a4890644e322ed081c071203c423c5c1cbc8651913b0ffe245781ff81c9e0eb703e703ee81fce073c591801db90b130e3e0ca248ac45870fa682160e3750c52c89d4637818e01d7c48a302c40edf828c8109884e21812094b8fff448352126427c3ffc0ff40e46075703c1c0f9207d907ef01ce964600ed742c4933687ff92168911644d31ffc0795a440219449106871d074f83e181f5e487d0e6d4308072fa389e42ec3ff80ffc0fba84ef05a9642ea15200a98054d071b81d381dee07c107d703edc1f7c0fbf040b82d9c0b6c07915f4983b3d849c0fa66137a1ba90d400d6f048331e150a180516051783ddd84ac1eca861007992424c85087ff03ffc081c07120783a1e211e2e0e5e43289212477dd0c203c941f100fc40751077d8c8c00b101da208e486286412a11e80a38051d051f01d281d2e077a03e003e381f3c48385918120dd0b121d9686103c7a6460321303b2a289c876a482e17f091f0d8fc51626145c0f5f457d0c968113e32c6427b22bb94df619d28f7c854902a502a58152e0e3603a683a780ef807c203ea81f580fb40fbb23e2212f86460321319722289c0b1243b507d3a2b988fd48a2e028a81ec51eecc7f242eb1147c0f3a8a4723fea22b8125c2a45444f91e6c3444a915113e0d0f4344a1948194e065e0663040a96440085f650f0628455ba19f10cfc8652032a034d80d32d3de614c342022bc81e755fc247c363ef1145d166e11465557873021c251f44615e860142f4817c88faa056442c9012545a741a010ca40d060433056c831421758177e2aaf055ba8c4c0cf8a4e644330194817ae2247469b2de1a1840790825f116250bac0bbf1557b0bd823931e61101e0444022281118111c088f03a003a581d4e4799425f0c8c06426073e42c48289c876a316e441f11e8423ea13d2193d223dc8b1285d605dfb0bd851703a3d548ab2c64344229bc194c0cb708cb43081d0d05a963aba127809440946038801d081dec078103c101e181e2c05b405b702c388eca07715f4991e0c3b04123411ef0c3a0c3c0a2605db91df01dfc8ae6206a940e8314b1da8208486ea46eba1a801a8e0e0706f382f180c04860142fc017e818ec877445ef013aa3b3c1bf10d4a06ec20852c931dcd0422567f4758428c81098130e8d7f4360a1a801a8e0d6f03570375c110e858a20b146d30ec104726372210a410ac0857023c81c340e300720072381ca08dca84be19180c84c65c48589051391bb10a800a2e028a838b98e5caaaf0d013147c1a7e8d46435321a801a8e0d4e037d01c140de206024300a17a40be41a336bf147161b320da448e3886fa46fb237dd0df886a003510351c0d4a0d3f070381af80e1006c1037645b88301218050bd205f21afc221bdb2d418a50bac114645df8cc7c0ddc8ddf4378a38f90d400d4706a702b980d5806ea06fd8383c0d72070503530221d20300716457d01848153c0c1e0b3621648169c8495059b0241918ec8430064321c510bd20a47027481349443c159a68da46e622c4a1758177e2313483f2aaf8b1343081c4d46d2218401e580ee00f2703ca03c7c1d0e46d4636ca1431638d1b580b14423f2e0f10af42c53b83a13d2289e228412f88cbc893e049f812800942074103bc83bfc0f00078919180c84c1d7e8589051390ed48d4685d608a322efc555e06ee46efa1bc50d400d4706a701ab00d7206a60443a4060085a08660773b1a91145c051503baa3bb90a5a46a60e6a877282748291c984c8c4d194d147c0ee4c68d22c4a28b80a2a077547772291c8cec9a02469fa35190d4c86a006a3835380df407050378818098cfc18060d588d5f6248a1a801a9c0a2e028a81bb81c0e0dfa03baa3bb90c0486014523817a40be41a330773a13a40a5a04d0488884de8443a10b48b128a2e028a81dd51ddc8a4723320307809ea86744677a19480caa0684068b02bb9522c30bc08b20a07433c21948113eca32161c46572327a1d301f1e1789230f0766858b81d540fe223205a10214300a3244491dad04724314318f10b1c075407ef81fd065beb230051390ed41f9e8ae6231f9147c0842c6f60bac4588552131d8a2cd8c84c6460460042eb04519177e2aaf198f81bb91bbe86f143500351c1a9c06ac0375037ec1c1e06b9038281a98110e842d080c021988c3e461d630f0ede83b62289e264418a5575645884483214300a800a2e028a910340860091603090ae051d8ec00743b4a3b19148e0b2f059b02b9809d20a9e063b28a6412ac0c8642f488f584d3d147c8b3a850c02a0028b889a407624763a291c6d2245e44375237591bae86ec435001a881a8e06a5069f81aa80d7c06c1037e0680820302a1f118b1a378314b17150d5886ad43572357d0d4006a206a3835381a7e06e006e381bb81bde0e07035f01b041bf41a020577818053466256c040f268dd083a2dee020f02fd90c9016128b5886fa46fb237dd0d4006a206a3834fc1c0e06be038401b04340410181288016a50c5290f10ed802d39098a8b360258231d90b8b0e3a0c04860142f48307889e0088742168d96910de0ec644ab0114409d209a75a7e89ef98530d1a22c4c112008920759023f116281cfc851902130461408dc8d67435b21a800d4a06ee036104519b0cc289e243c2bea28bc1758228c8bbf155788c4c46f42bab463b457f626c07e487ff810b08af48eae626f8751857d4573a28fa1758177e2aaf1189880dd22243ff81ffe456d43eca3ee989b83e9a1ffc0fff22b223c1d0f108e5e42bb0127489903bee1ffe061e22aeb137c1fdd10de120c9ce01bbf0fff22a7a151020268e074382a1a801a8e0d7f06a30377c871e86512234873a87ff04cd90f884548039e21274462b0ed20fc40e6e424e88c54876a0fc7229421758228c8bbf155781bb91bbe86f143500351c1a9c06ac035c81a98110e9018229710e1146260b37463b0a2e028a83d990f78c5210e6a8f3ea28ba28b80a2a0f6643de3147c1e7c889f060f451d9b322de44d014291c6c86b5ee44978ca1165b4cb120b5286295857b10e4892234201853017a40c02c4e162780c9a427a40887593d30e318704b66c024a81228120e0b2f059b015f815fc06a009e9ad9690da80def0703814b0139c083720c2231d914ce8b8e02d932ef8d01210901a7e86a146a321a990d4006a206a3835381b9c0d56038281bc46ee0dbba6ee4bb8334050ffe226e03fda21bd13481ced10de7d26397e7d26a9721ffc0fff07fba3fbd89a439de1fff11aa093a057689910a562db30a2e028a81cc98630399a1ffe0fee42bb0e76831423ff81ffe448742d702f1c0bc805e6039281d640f0c0f9707db81fc41fec87fc07f7239d909e0065122442c84c0b1243b503f522b9889548540051701456218cd080614c44910210818a5153c43ef1bf2215990ac885d60216816480c02888745a72192034048424059b835192212c48f46a382958e59c1ab169b047ee110e9a024212034fd3b5e86a004e72b909f49879687ff03ffc88b4854402a30404d1c0e870543500351c1afe0d4606ef911d888e487d943288fba87ff03ffc0ffc86510ff50fff2233a19441c8c0eae078381ce988d23e930f2b1a02108091b787ff0393c1d6e0788039e309cd3404102602c483f5d0842340842eb11b787ff03ffc88a007fe07dd03fdc0ff0873c6139a277a1da511307d26079802c4c43784ef816248874443b221ba30180e54075e078b01fd81ff40e7a61da81fb115cc30b242eb32dd83e8443787df4437835cabf7c8dec2a7886c41127221901085a0ac1085acdd0f2c879e440d435621ab51abc8d5f435001a880d4a0d4e069f81bb81c0e06b10376037e8340411461b4d018090bd243d04314217980fd4c3ef057302a780acc8564421681648169c8b3704539166831430f990bc805e603f522b9887d00a9e21f7815990ac8842d02c90221d34048424069fa35190d4c86a006a3835380dd406fa038281bc4169c86014d1982cdced7c1a010d028652065301978196e0421716d05d60210b7e4a1eca1758555e114655d58221d1bbe842d06a381ae4120c84300210b188854f10d88224e40d521e8a20f869f48ae6157f36640210b1c683f881fa10f6ac3181ef7062942cd10ed50b2208ff063708c81488006ea437621a800d4a06b206e3837fc0df80601456f82fb80870061d02310584998fb69187ff03fec1c9c0e4f075b03adc1e1e078803e681f380fb80fe607f383fd80e78c277425f0c8c00edcc32d42c290e1d0a180a2e07b7b0e3d86520fd742cd0b1c0169c8592057d02a7886c40c1e0893966c87ff07e582e20c86848b8a8fa1c221a801a7e431921c30b4e8513c3748443a2458e5ec1ba886ee2d3a0d580d7f06d70221d098c8495041b824193b5e848a02720a8f949424325092840de1ffc0afa03f2a2a7886c4112721b2220f83404b3a9469fad0200b2406a007eba1ba9a1350d08237b0d6a1a2e868d43290329c196c0cbf191001085c5643ff8575640d5048330d4486a40fd745731e8482cd34d987ff01648122c048902ca0245c2cd888874864a1828183c06ad48ea01a80776e3dbe1ffc05d6142eaaeac81aa0b7a219783f5d0b342c7005a728dd80ac406a8035604325110eb50002ca04328573096fc55bc3ff80fca8a2702c4c32887ff432487ff055481faec3204517014541edec3181efd3b830d0110c6d0bac0421681111bd191b294e06ebc1624543c9127468ba1a350ca40ca7065b032fc0842c89e0b52862961832303c0c10e7920f32be9320c140ec87ff0187885c40e570397039781cce0735039b039d80e788e7a070b90b9140ca86ea46eba1bb10d400d470352834fc0ddc06c1037e045180c04b5e3441f0ac400e5a8e6e451381625a144397d7d2709d2166e0b4f4375237591bae86ec435001a881a8e06a5069f835bc1b6e06e006e3837bc0d5206c106f3835780df842a5215610af1118c42735f498289c0ee20e2603cb03a181e3c077003c801e490b120421694d05a947ff10ab50f10881602da02db80ec08bc60300a117458c81412093e210e52b64604a13d416a50a98054e03c8afa4c1d9e845d0b0305a9613890a810a98054e7b7705a9614721288128c071003a001de80f020760582ea261d144e05d6041f03bed0b12340816320efe87ff0e794340434200443a3fec1c9c0eb6078781f340fb80ff607eba1db965d29fed04c7217580fca858951d340ec0ec3062942b1126287ff03cbd84e6414281d90ffe1f498f2f821301249618416a1169e8592212c818a50ac40b370483235bd0d7086a00351036b81b9c06fa037c02cd86ecc0b2e43002190883082a3e0a180a2f20a187b2837521a801ade0906421d01f511f4c8bb7843308f70483908c81f4cc23f428602edc2d0686ec435283578110e843003cf22c39bc2d08e11ace86b543500351c1c0e0dd75bd711f04238a1bb1121e06a506af0887841f03e99144c4218428b028bc146c0f7743d922edc843207d4611205b382d44375d0dd88d4703528379c0df80bc60300a17e81e9e8b0e567f0ae67f5341dc4375237590dd886ed435001a880d4a0d4e0355036180da80dbe070381af00d7c0d8e037e01b68176e0b0e0314b079183ee859c063b221d80ae00f4f4300213a817bc2c930f3d062942b8a21d80bf0087f0265031d90b280a56024622a3d112c04520533a257c0f6489ff04d78e1a03cf418a5584a85290218021f9151e853215c00c7682d422d3d0b240489048b81650165e0a9e20e921a81bc5418a51ace0dae06f301be80e0008df4547a219808aa052c0325031d90e0886a206ab01be08308060143002f6490bac0bc642f4841080fa8887e457d02bfc15cc09c603132f1350c1404a520c70409d0aa841a44687a1a290ca40654068b81a440b8016c6833086520340034780ad085c00208816c515ee868e45772195068741978198e0684087322bb809228af7453b010442b2e130a0cf88cfa4329032980d080681034402bb80ad0841115ef057004e70bf682d4a18a51ffc4142460303038181e06090637818e01cac075d075f01e281f3e07de03fa81ff016cc05b5063381ff91cf6c004432881628153c41630a808f29d20d02d3e11ee165202d422d3d0b240489048b067b8122e0a2620a285ff1215e8d3f435001b341bcc070004fd818980f728bc6060f02edc161c06014b3630354252005700fdb0a2f03dca2edcb66c10b01ffc413042a20404d0ca20e07470723adc0f9c0fe7039e21a801a9c2b2a08f7035d823d45f1a1ffc4125208f214700e9807ce439a21628304018f0428807b083aa83e380e72a32042c50b18d0a18604a1ffc410203970399c0e6a0738073b01cf11cf40e1720022e6e10bad04420ac4b7c6161c410645131035482120e6f4573140e882121bb14f34cf260e6089d605132c939f07b78787ff0162881fa8e971c188eb787ff10011770610af207703fd881e0850c1b47a1458145e0f6f45db965e894b847ac8f3c6080144c61521ffc0ebf03b723b580ecc0ecf076f83b381dbc0765039f01db00ed40e1e073f01cb50e1c06512002215d8737085d61976c0d49fa50628a0578289881908b0e202ea10c0110e86ac46af21a800d4a06ec6f150b0e15d590175120c8d6f435c21ae50d4006a206a381ab00dd406fa037201be00dc4350009a58aeb50838083605778dd98160ca56c0c0105a942c28aeac80d2850c029f015000c48405d603f824191ade86b8435ca1ae90d4006a206a381a940d5806b0036301b340da206fa06fd835581b3e0d4606cb8377c0d8a08875a8004d2c462c081e4265020d82ab008a602de2b7c9173c0bde026b0d9190c22da520c5284302019a221d0d4006ad46af2357d0ddc0e07038501a880d4a0d4e2020836380dd80dfa05a726e6c0b2819f618ed403045131017508600887435629e280d400d9603770381c808301726f0a1d8a0b5286294218014a4110e86ad46af2357d0d4406a506a7036380d9c06fe036c81bb01bf41b9b0547a2d39800e060042ca012241d8e85c110670c7682d0816a50c528b36063b2ddf10a54043005ef0eefc110e85bc46afa52ed6f941ab0110e84306ef906294483235bd0d7286ba46bb2afb80d400d470352835380d8c06ea06f301be81c1e0ddf036283838144c401642d082cd818ecb77c429515e68314a2d39273090c9453d819000c00adf204e702f1909940ec64aac013a859261d8a15f4a7720938049d0e5b076860000e6e88f80539023843ff8462a3ffc0fcb18520b510651099b83e1c1f9ce0921ffc0fff07f701fe10ff207fa0391039180eac0eae078301f200f9207d803ec81fb81fbc073a476ba24dc7fa885440809a381d0e0a86a006a38359c1a8c10af081301fa51f8c8bb70b9ba2b99fe043ffc7f00857202ba83f197f720bb71fe00ff25145e0b0e7f550441141b024191ade86b943500351c1ace0d46395b0a267e9b0d3f46a321a801a8e0dae035c9c8a851301105fd9c18a50a6005050be88c769fd8a2eddfa6c2edc1ffe3fa6428b028bc0f7cbfa90f6d04223a2716cd458702c99310c3ffc7f123f8a4fee2293c08a40d67435a21ad5397406a003510351c1b0c06bc06e7837dc7f2207a15d3302c38a07415880860048c42caa2f787bb404ca73d704227e3905fe02110fc71149e04520e5d02c3857c09cce73d7375742eb028987ef48fff02110fc687ff83f191ffe3f1703f4a2b987e9a3f4e447b8241c7e1e8a2f02290293c39743f5d1fafa1a801a7e06e80857847fc719a92c4435aa4b201a8e4ba21ace3f153fb905620218073a91a7e86a64350035381aee0dce037d01bc409189b9b030022f782cacda3df9f418a10b0a140e433e219f90ca40654068b834d80d3232e0163da31192728060d4b8705620b83a42bd108e0d3f4350a35190d4886a6435001a881a8e06a506a7037380de806fa070781b700dc806f8035c81c141b8c06f10a090241908ba3f1b5f8e229380b2c0aef1dd00b0685871d02824a810e43984bdd2572b3e9405873f0e846fa42bd117e06a456f3a1a95eec43ffdb81c744d145e3ebc454f0fb9d149c0a8f5f820fa647d88869e0c528562047b81148377404301f7a8d401215e8d3f4350035dc0d8c0dce037d3eeb8314a15880d5a8d5f4351035380d780d8e06e7837e809189b9b02caa190030043ffc0f42ba6615c1015790f7c8aa6045f8fb1046ec0d77037d0b19111ee0a4f0229047a9151e90af442381a851a8c86a456f3a1a881a8e06a50283035580dc8070506e302bbc0b0898867a230d6f435ca1a801a8e06ac06a3042bc26924e4a1ffe237543500359c1b9c06fa07078faac0f42ab8203df222fc11be84704229042bd220eb1920c528562052702a3d7d3208df423821148215e884702cb0351924d615e606a381ae40e0a3df4120d0fff045f821d80f7cab3f1ead23761b5d05a94314a3ff81ffe08c602890f8c9151c0a7e02a0815147c6a3e4d07f703fbc0ff087f903fd01c880eac0eae078303c1c0f9007c903ec01f640fdc0fde039d212600934090646b7a1ae10d7286ba46bb21a800d440d470352835380d8c06fa070b0377c0d8a0e0e1f270dd5d0bac0fc644230162473d207e95f29af95418ec8bde1a82060082fc02cf8cfb43ffc0f42887604eb0aea47ab43ffdeef43ff8093a0e570397039781cce0734039a81cd80e700739073b039dc0e788e7a073d8385c7c72aa635eed8e6e9cdc217581cdc88467b750fff038621274723410b008e48ffe07ff8f79d080a04060407010a410ae0478023c8385d0e1a0710038c038dc0e400722472381c901c9c872803948201809e0065102bb0e5e50bac3e124423071e9ef9a16147c1c39450e3d099607ff02be80e3c8a9e1ef623ff80ad2059a12218ced010ec33c9038b22d390b24166c460b818340b629a564667a32980d02069402f60acf85330c76838f21624728a899607ff02a787bd40e3e4573395582cd0910c67922d3e1ffe3dd107f701fe40eac0f0603e401f600fdcf75e0aea0fc643f4a2119cf4c1369138e2ffe0d98279a1ffe3dd444230fc687ff8f6f07e3495b14accf719162e0ea703c003e380fac07f103fb0f71d108c1f8a7b781f8a7b58854803a703bdc0f820fae07db83ef87b600fa645dbbdba8249058182c40e3a471c6089e02a88ce14119e8cb643290f5c19d3c21187d341a801a8e0dd76f150ffe1ec8a14701d2c0779077b01f081f1e0f9703e601f390fa007d1039a2d3b80ca2057603e222118161e34c845db8e3a477cc07b05dad2c6e837a3d6382d4a3ff877f6849e025102518128e04a403a001d080ef4077c03c081e181e1c0788478b03c5c102c05b405b70397969d6065102bb010807ade85851dfe03bed153c3d1005dbb4f8859334109e5b0f2ec1dcc89d61e878f5387ac686a01bc52f5750dd8a79a52b30629437501be80b50860043202b8483648de291bac86ec435101a940d9c06fc0300a18010bac05e915a90b764779af0ca0c52856202f90f4350bd2243215a9017c518cc064002d421ba91bac86a0035101ac80dc00dc706f7837fc0d6206bc036702bbc7a0088f71e8aa26dc17ec859a1e8d01dd9114e0a47044f812980918842d0d27a19b50cdc8cde432903298194e065e0339032dc199e067619100e6ec4bf427e90a2805180231018742c141dd10bf40efe5e880efb843f848c85733bb8837a2f2d037ac18a579fe3cf25e8221a800dd405a8448b81909e53c18a51c0e0c76452b0b1b486dc2cd80bf205f805a7a1dd10dd486ec435001a941b3c0def037e05835e16c18a579d00c764703a38390d400d4e06a7835d8109cee160c52bcd6435001ac00d9a06ea037d016a10c048594063f01758114c04fe16ec81dd9779a0a4757c7378a46eb21bb10dda86a20352835380dfc0708037e01b680c0485d616ec8ef340ee885fa086da1650190cbcc004e70a8f8623818490b10051415c10eef84cb0f20d0be43c9c1e5884d88363236390d4006a206eb378a8314a150014f6052a02948f29d0d400e07063b217e5e5341588b14c18a5166c05f8032304e610d4006aa03700371c6cf421fa0c528bde1e46214a46ecc86ea4350035bc0dc00dc70703841bc120c8aef063b21919cefc18a5789a86a00355036781c0e0c7642fc8f0703ba418a578e48bde1e3981dd178f03c4d435001b241c0e1ca8139f0a7b02948273d6ecc93f40d9304ea78cd05620300237d90df886a20352836381b9e06ec026c2e7ac555416a20c528bde1e2c214a46ecc86ea437621a800d4a0e07037e031d90c0285d6787706295e26a1a801c0e0c76459b0f125169e85d6037629e68300c1b180dd409af42183766859b02d3d0dd48dd6435001a881b1c09af42180737c39b08c370777a162159fc29ec0a521cd8461b821981dde852d025904fe0e57c1dd12b4409cf43bb214f84fd418a517eca56c06438192478460eef428421450342c1dda39f0852d0259033390ca40670043304e08314a2f7818ec85f803248191810fcbc060777af0306a661caf46672194819ac0670780b068c4346a3298194e0671066bbc0582308a178314a265817bc098f063b217e477a21dd20c04b8300c03058671c70ffe1deda11100890044a03a083a5c1d3c075403ac81d681d6e875e075f01cb10ca2057602780e6e10bac042077cb38e9769705881cde8e3a477c03b490e910400044f0e274119ebb2a09813bcc072b81cb81cce0735039c039d81cf404201c5ebbce8275014b40964137a73d439ba56cae2da1ffc3bb4518aaa96454c68576042303fec1d6c0f0f03e681f701fece7a60b5285c105c30a1c5136c8709435286c88587b8398351036580d9c83321ffc3ba44809a19440e0a8eb603e683f981a8e0d4607ff01f95108c0bb702c48d021cdf4ec181df4058877313b83340d05a94314a2e780b78a87102e0831d90c8c18020840ee52462c087e441b050a87ff0eddd0bac3b8d427803fec1d6cee261ffc3b7b196e8ee040f9a07dc07f303fd9a9cc1ab00dd441661a7eb9de1a8d3b7c47cf81f780fea07fc6a7307e473710ffe03ac03ad90ebae6e2769084f003a801f480fcc0f8703f083f1c76d6b89004378ed303d44207965d80d3f435001ab01b5c08875c480ed2c76b40f6643de21450769807a849a5a2978ce7411c9566c3b3454d202339119e9d0b045701408104c08f642612197914eea61a56baadae089c3876119f387634fd0ffe07fd83ad80f9a07dc07f303fd871203b3107ff0ecd01efcb9bd07ff0ec2c098284c044eb013a80950ecbe566c29a417b084c09d8f8eca95b5c3d1d0f5a8f6f45270145192ec32d90cbaa9a415ae819480caa0664069b01a6812dc85cc58f70ffe04b3012d4105c34c003d6ac964119c8f7e44eb816c50cb8b876032a03dbd0cd205140e8a83d1d149cc9761ffc04e8027681309129c3d1e1ffc08461d7a213a009da09d7027803fec1d6c0f0f03e681f701fcc0ff607a3a1eb50b120bb757530ffe1d5721024127c093f0250039fc0ef00eff03c201e141e1e878903c50201c0b5a39b842eb01301199c86694335219480ca80655032c019780ce0067a034a834d80cb80699067f0c8800b1204724314a3ff8119e88ce565eae9d056be045903bf223d9086c0eee4483811300eeaac7b5ae8a44e522680a4e028a0309818ee05f41d5882a3d1b5c86a0070381c294b3c14b014bc04e11dcf39d74201018a1753c8c060603818100c0c062d0317031780eb80ffa1cdc217580b12d44a0c50ba7545e3817900bcc0c5f031803abc0ff80b561cdc2175815f405891d42ad01858b29a451a5c21fa90cb88654043b019a4353c3d5e7506340658b33a7c1d4022b99bf242abd19ec8ca6065f2ddb865b219710ca40654033d019f839b47a120802e9ce15ccb33a176e047243142e7f90a3c0a3e051f8239c08ea05891d16210000aa0e99613acb182747c8652032f019900cf00d171d220e92052ba867e467f219500caa065c034c819a84dc83a4d0467a20980984b46c453b81858311414f014ec06224260a18584b74155820a084aa1a243a42822c830bc5034d1b10cd28654034cba30865b033380cf80d2f02af2e8d00984882617a5a2bec233429d814ee08ce457d8622830681885188c8afb68310a9e020002278742007c55d0f219480cb006590338010d810ec3a1755ae87a6833e0bd2d67a4855e45cb81a3152c42abe119e8466453b022d910ec07a6425904dd857307a113f1c067c433f233f90ca40654032a819640cb8066a0467a11990a780a7603112b2e8260c11c90c50b9ea42c601634163c07f003fa811d818ae062c1cdc2162466aab9ee057d39ed85732a3e87e7a16699abc14a4f3fc1001cf3c2b980b12e0e60b1233fb69f5059d2aa30b3705a7a1ba90d400dc70249058283500351c0dd406b9038282d3d5bd655b61ffc0ffb075b01f340fb80fe607fb0e7110b0a0bb71a6b015406b3633fb19da0cea568808b260329341082c482edc08000ffe0aa90cfec7ebc40987ebc33396442e2ca09e88464428004f19cd18e5e51c3e0711073f81d040e5c849d077d228987356858502c4b9a79cd424ce4734a3afe734c38211d7f08c604230df3dae8c15240a940a96071b01c700e9a07c003ea81cd5093a07d2451302edc7326397a42c4b99082c28e6400b143b3a08e488461baf015791f4e867c467d219f915cc06520653019500cbc0d0603408197064402cfa0467a23d9090804860acb18f01d9d04725ca0a10a008520857023c011e41c2e870d072381ca0093a071e5cb18289872c885891cb222318176e37cf728b18f00e1d058505130e5100e1c884607ff02edc728a89961bc8840981c7c8ae6054f02afd0cf88cfa433f21948194c0654069b01a040d28069919700159927280c4642df05ec9a7987149bd681c5113acde0e0c50b9244603818100c0c062d0317031780e54075c03af039e9093a07e65c95a161465ba0a261c968162876f42318108cd44a724a88c60289021180b1232dd6a2538211dbd38cc072b81cb01cce0738073b01c30144c38eb03982da8c6f2237a81c8a21264126c241a720a8585073722a78721488461c848cdfc6bacb4e567f7058a0e5b35191beb8d08c2520d3ea314c05a842c90e3ec0e5ab8dc0737221186bac8ae6707308c61c6e839b966fe38ed1c77a20f871e08489046fa106840f4ad3c4834aeac23e0241a145e16cd0e65099604eb38e29910232fd194e068d02100d4cdc4841081c1a4e37871ba0e6e59bfb8db82110e6e85870e6e82c48e6e87372b37157f08499049b024191ade86b946bb21a801a8e0d4e037d0377db48428bc238c12740858382d42220112008940e9703aa01d647066851202100e2040e90b8b45a99a345d0d1a86520653832d8197e322002c438ac82c40e241c55433390cd28652032a019780cb808cf4226adda82000e274714cabc20cd304c24260229dc56d6865d54d2019546890869a34fb04a504a7020980e8a88cf45270a69056ba074947472145014bc274909f9053c053b0c8816bd0865e465fa1948194e0cce069781a34098484c1431122dfd5f24e14870c6089f02c40d50464e404f11c3b0233d14de04a809e90628465b219750ca40655068b834d80d3432e00e3d0b1ed188c86324613915d8d47a1298148e0cce4d390ccf9a99a345d0d1a868e43290329c0ca80cb6033a032fc19ce3220027881138119e8c3e025409ee9c1fad4cd1a2e868d43290329c196c0674065f8c89d187c38450227376d8239222b8118e08f64292012a04f7c227c707405880467a3079af4416214d242a78706cb385684727a155e20abf9a8cb78b873f2b1bc70185f9e0c5285a848538b4f9c05a16147050851202c4b7cd82392e08d11dc073e451318f09c1082899c01c11c96f5a36910c1002898318e18f04c2a2239c08ea0f3747afa20f8215e9a8f469fa33390d40065203750197887341440c78418a16ffa380105130e00d7008863058e337c96f7b076503b637798239223b80e7c8a2658e304724463014486f9a88461baf0dfa5088a0446075781d4908cc8ae6065b219710ca40654068b819f8684670726fa2b2ed1b3201e8913acdcaa153c0abf433e233e90cfc86520653019500cbc0681032e0b769164e15920cf8867e4329019500cbc065c68b137bd5be72cbb5b324d74879bc3e1c0ea007e107e3b78883b2adeb41e6e89d61b4881f151f0e858a0c6386080572e883e30a9047243142de210b18058d058f011d818ae062c1bd501da931e0858503f0a2edc6f56b6645bc890af9bc287a09bd1a16243f0c1ba90dd886a0035281bf1b67c3ff86f1e89961b32220f80fc2b75e07e7a2b98547cb42345db0345d0ca406800693817b00aa015921a7eb4fb6f0507a044eb01f85176eb4da6a66d77a169e8b3769ed2c716f090bb7161522759649cddc5bbcc2edd66e435190d4c8d4706a701c140de2da6a0ec489d61bb9876899768d9900ec4876844eb02c38176eb24e6bf618a665dadd760c528562047bb66e868ba1a350ca40ca7065b032fc644011920c52856202d422d3d0c800b2e4837a1a806e74d739aea4d9906d22042002c40db406b783cfa1ffc0fff07f703fbc0ff087f90391039180eac0eae078301f200fb007ee039d2dc9d150e0937024c012681dae890646b7a1ae51aecb6a303500351c1a9c07a146bf81be81a8c0ddf07070289c0c0486014987868cc1eac84e91b9401e551f8c8bb702c4b6928d0135e387ff8db0111ee09071b8eadc80144e3b5e1ffe32300513079587ff8dbb41daeb23003caadbc06cc80fc647ff8dc190df48dfa48ffa43c40d400d4e0517834fc1abe07b648f582edc6cb867b20c02b691021137028cfc07b69b7b228bc6dfa858505dbabd38314a7f7125888d67432401a800dd016821ffe07b65b78a1614176e67e2176e740a108e36cd215f1a3310fd0fff04630db04266cb6d503caa16246dae9a02469fa35190d4cb5ce03500351c1a9c07e9437d01c140de20ae61b4d31a99b320da458dec12f865da36641b4881624176eb0960ddc0e076d350d3f46a321a996b9c06a006a3835380df40705037881805346676be08424cda1ffe36a603caac8c01dae8a27099b21624084236b31b1d2d9900874c71a08481a025b3d834fd1a8c86a643500351c1a9c06fa038281bc46d34c71a097c3698420cb66d86b7a1ae51aec86a006a3835380df40ddf0707018096bca18066c88a52303012da01b46c13f96cde27fa108cb47a6b9c409a1c1c4c3e0a7c054055f5367b0884a10e4092a0492040f21a850d4886a2035281b900df00dc64ad105a942e90d9696ce836785ae7081e824902bbc2c1415691b6e86a006a7884e8857a1a856b9c06a2036e055a828a09e6824aaa949b16b63a82d4a18a556a4863e05c381bd90c228d471bfd32800443aca18086006024300ad96910dcd8ea1ffe13491daf0562040f234fd0d428d4643532d7380d4006a206a3835380d5006ac06ab01c140de208875af2868cc3bea10ca146e84f2142f25230c030a471af72cb11115c35ff5b0c219480a020674651105620483235bd0d728d7643500351c1a9c06a8035601be81bbe0e0e6c3d08f7043701588103c8d3f46a321a990d400d4706a701aa00d5806fa038281bc4110e86024300ad794219495b02c14d78c301411c96c1208f65b07219850ca40655069781a7865c0188208e4865e047b21544164e15f208e48d0f4344a1948194e065e0663023d96440042e650f065e19100154412accb5e0b508b4f4320325b8239210a408540856038a238b91c5e87164523814b59304a6906bd008cf4232a207c0820cb5e0a78322054da0c4682d4a4ff0314c16a5098c898e56f7017102de44edc68b08cb6432ea19480caa0d36034d13b187372cdfda7d4d6e86b8e409a5dfa3c7a1df48770577e8772869fa35190d4c86a006a3835380df4c8a208880741074b83a780ea8075903af011f00e8ab5b50743a27586a72d44e66c2b599037e21a940dd8d09a52f4342642c9018a50ac4352a437d237d90d4006a20377036d81b9e06f205972190018fc075142a902a7815f4338a42e3212b8670c28fb0e9135190893b46699b0a1be91bec86fc435001a880d4a0d3f06b7836180da806ee06c701b381b9e06d902160d599204c8741074b811100890044a03aa01d7808f8047e1aba215000ac40b2e45ef0ce2910ec04ad026504d8843b018a50ac40b2e5a918319817bc17d10547a1d21113e0c1e19390d505aa3cd588204c8562023e0b2e8314a319818ee052a02ca02f786a5684440224011280e820e97074f01d500eb2075e023f03a1d6a760a8f4be881d21113e0c1e19390d50410ec04ca0533a136113fe04a5027889ee833a219d50ca40ca6032f032dd930c21d86a70b3856a6704ca07472136109d404a56a630baf02ed05b1959f813090e929711428a030783a449440483418a50ac43388430121a800c800dce165d062942b1029ec0c842ac1459721a801b9eb38843510df6868ba1a350ca40ca7065b032fda2c4b7656f04d2990c428d2f434d219480caa065e032e8c7bc0f708a2e028a01e613a203dfe5be405fa02de21328aac4221d087004302213067646538cde835006fa857d02a7869cacf9e38f4acb61ade0e0716f5890684eb2cdc87ff03ffc0ff084f00e750ffe03e7213c039a43ff80f1084f01cbd0ffe0386213c0727c11c9153c33b7459382c986732860d1a0f219480cbc0d361a0008f696380b4e8350034fcd014d2f9155c082f192c816c5153e34c5465b219750ca40655069b01a6865c09bba1ffc074c1a5307ce84672c8810cbc86520306b41e822c0a6904674b4cc6972b220432f2194969846815a59420bc083008ce453b0c8812900130608e488cf4467220bc153c055e433e219480cbc08f6424201215941c18a169168c070302018b816ae31f21a4ea1759929418851a5e8699434d219480ca80655032f019e80cfc065d04672d160691830b24573015419e5420bd62cc18a568508520029101c681f1e08fa047f01cd12f9a8dae46d7a1b650d4006a20352834fc1ade06ee06c701bf068dc0f1f45db8d1bd2ab0338a1a042b86977e079c8d0113d2985334689372013010984b46712dd331f685304594eab055008db2155868ae8652032f0345c1a6c05b159700d1610cba8655034d344995cc84728239232d81a5e1d0b15af823d9197e86614653819540d1a069e02d8acb80465844e6196c865c55ae819480ca806640334825b8260432d8199c067c0697815794dc83433465f21985194c0655067b01a7963ecc8803a2008cf4413013010b9a0aaf44b7233dd0caa199a645acb9615f4042c684b059a169d337e19c3342182ec02ed82d8c1001a0bc1ba96148375e196c067c069781579188c882f029e08ce9a0402a799f3ccea5164c34104329022799e9418a10cbc0684069b0c88015dc0632444f33da857307a110cf8867e4329019500cbc065c5bb732e00d02a31190cba86550d350472457307e383d08aa1e14e227e4c0cf88cfe4473019480caa2f380332034d80cd404c0563da9b900b9825ba0c50b3b419d4a2c98113c33d24329019780d080d36191002bb80c6488cf590fa19750c1a065502d8a1a68184eb1ee196c067c06978bd2d119e855e429e02e5d615c2abc2af416a50c5286ea46eb21a800d440d8603770381c1b1c338a42e0818010bf405f80265031d90a5455622cd8860d060bb399868ba1a310d1a865206530329c0cf80d2f067b01a7058fa157a67408652032f01a1064400aee044f0233d647015ea0cf8055e4b36218340b628b97044f2f4b83142ce3c0b628aae02af219f1281286520613834d83194345d64b286520417819f02af416a55be016f20ddc0e07261f1127468ba1a350ca40ca7065b032fd6edc2edc72fc11c90c50856202c602c7808ec0c57039c2cc610ad2059a198f0cc841e4eb35559ab8cd850df486fc435001a941a7e0d6f036e836f81c0e06ec02b08a56881ec16a50c5286024300a2f780bdc05f805f7031d952a016f24886040066a92efc0f410996199a021d80f54ab5d02750ccf90be4333f4329019600cb20cd60338010d8131e09be44dfa12c80a6808b6119d0cce4dc905a943002170417bc1cf243500353c0dd40b4e4d0390c987ff0345d0d189f93432903298199c067c03400349c19ec295d4557a2ad80b5405cd02f60130108242b3e614c331a48ee914682eb02edc1e4eb0a61857acbe0300c3f3d15cc31bd44cb01540661285d605db8449d1e4e8d175857a19480bd206800ac90ffe0fc707a1119f4867e4653019500d020694032e015950ac8841102f62233d0b7c053c188d06295972a166852f405f80d0122d391a8c864039690c7704ffaefb820c82079109caad41a7f0494024a82a3d4f782d3e23bac7ba0f20b2301d9d0e265918070e89ee86288793ac8c03b5418a116bc062d64a50410040f8307813de8674433b233bd0ca40ca7032a819780d080cc6068b0cb2515ec88af15dd0472447b22179943ca9152948ca221ffc32b2060f0caad0ca4065e03390c88008ca8cb74653019d4651089ef4278a2dec654085c80bb906924693219480ca8065e032e0c880232c3ff8196c06740349034bc08ca89ef429e02dec0c408b8f0bb90ffe065b232dd0cb8865d4329032980ca80655033c019d41a4c069a060f027bd16f605dc45c7814110a6a1882196c066d0232a29d84cfc307827b42c9c48741be92160ca0610be092f0226b277928810f582d4a18a50d588d5f4350035399364241924d00495527b0b270467a2439196e8ca60cc50672467321948194e0cb6065fb26183770381c1bf44ffa615e91fb08fa84f48110e89ae02180869c547cc880467c13a421b8911109a5101b052f0a8f832410e88517108e868ba1a350ca40ca7065b032fc6440233a0c508ffe07ff82d7c180c0c070302018180c5c0c5e039401ca80ebc0f1603e803ef80fec0ffa07fda1fe51cf48651024e813c00aec32340fcd0cb74653068885a7a422c2d44c8bc1dbcb23005db87988213138984630289d907c68091a8c86a646a3835380e0aab0a08e4b2200467a2339089808ae11ed1328162e8472844f02bd90d108ca6065b8742c08e4889e0467a2bd9125c1dc81a1f051a18530aa98340468c2176e079858f781ee1145c30a61857a1805084231fe0d010207923ea11fb0443a10e063b4c71a1a8c86a646a3835380e0a06f109878c7590c529d3545ef0192463b411c9125c092f63bb042163d730a60300a17e097d4113863c28cb7432ea32980caa0675034d013d90a70188208e488cf4e85824b80a7808f654da2fd782180869ce9ac28b8548a1ed21ffc0fff18b70c7190e4a0ff643fe03fb91cec87a24328815d809e0085e18c40bbf43cb43ff8637a8ffb473d21fb10f4884f005730c6b185943ff81ffe31a942b902b981c7e07ed03f4a3cfd1cde8fd74278019446358085e18c40bbf179642edc5e58885e629b047258cba2edc224e918c17962345d0d1ab15f43290329c62f00cb6065f810b810bc0411079baeff87ff03ffc630e871903e421f351f3e0e67479ba15d80ca204f0042f0c6205df83c7a097cc57e08e4b177425f0463062beb1780f42219f10cfc8652032a019780cb81d0b0208aeff842f07a08239218a15e58ac2542c682c7808ec062c151f0fcf823921114088c0eaf03ae01d4908cc8ae6065b219710ca40654068b819f8224e7072629a07a4079b81e880f400f3f45730154062a6303542ec82eb9788411c9104c31100f4221764175cbc1e0c50b03342f2017a417ae0bd6186c212941ffc0fff189921ca80ebc0f1607df03fed0ff28e7a43f6219440aec0ae6185921758615e8a2e04ab07b887ff03ffc61e43118438c83a5c0ef407c103e423e580f9a8f9f0733a15d80ca2095607afa28b8615eaaaf121ea47ec110e88f7024a021b9487c154012ac30f7188807a11175c3104039c2f0a8239218a119f4867e4653019500d02065c0e858bce10b180b1e0acb0ffe07ff81758175c2f0a439081d500f020fae03f723f9954b20651615f0a2e155121ed04bc08bae5e150ffe07ff815c815cc0e3f03f681fa50f8c07e8075303f580f8a0fcf0737a3bf80fa80fd743288c375145c09561ecf30af42eb02efc555e2bd648850ffe07ff8c168614e8572057302b181c7e07ed03f4a1f180fd00ea607eb01fb01f9e0e6f477f01f501fae8651185e0c2bd0bac0bbf15578af584626910a0a2a0a2e07bd23d9d5e1829814227022b8104eb09e205b062846038181168fc18090df48df743500351c1a7e06c10d0111b782a8309d837d237dd0d400d47069f81bb80d821a0223af13280cad047243142c23860d2858c058f015950d0086814329032981a2e0cfa02d8a2eb8f42418a11ffc0fff06030301c0c080606039501d781e2c0fbe07fd03fed0ff28e7a568fa19440aec05d6030121be91bee86a006a3834fc0ddc06c10d010475d145c07b845238113809ea8827467721950657c18a15e1a8652068b834d80b62863245d70309cf4743ff80e1885761c9f05a942510251826243ff81ffe0719074b81de80f8207c847cb01f351f3c0f9f0733a1f150aec0651057301540606a85d605d7018090b6286fa46fba345d0d400d470329034fc0ddc06c1032b06808104e91d74227028b87afc2afd5fc633ea08e4862857e40c08d0a3a0a3f03e503e780f8a89a64573019b544fc865202ec82eb9555c18a15fa8301545e70317c602e866d433721948194c065e065badda84d3229b8268c11c90c50855017f68c0290b180b1e03fa0b7f5159e85d95ef12f0f17fa21fb115cc2ff915b5a32d9196e865d4329032980caa0cd6033701a683a3285385faf092e029e029d85fae915e5d8b1126115221948196c066d15b5a29bce95c11c9175c2dfd17eea19480cbc08f644970adad196e8ca606572e02835ca47d51a8e0d463405067c069781579172e22b7453b862283142301c0c0818820c50852517e58269d134c84e905e7013215f68335a0cdc8ca6065b9d0b8239218a15f4688e7023a0becc5f7685e603f522b980aa01d0b57c2056683142bc29180e060502a8020985ed0742e0ca4be9216ac0b5705d70be910ca40d3602a80742d0cb8865d432a019540cfc069a163e055e865b1d0b97b0011c90c50af96428e828fc104c09570825a345d0ca40cb60336af3983142be0d0bcc0c5f03f522b985f188652034002a782b3411c90cbc08f642a802098125c05664467aabac340c11c90c50af7642c602c780fe80fcf56fea2b980bb20ace42d8a4ca8340411c90c50af0a4603818100c0a2f6543290197811ec85500413024b8119e8cb7465301a2057b432d81a5e0620429e02098467c2d5816ae2f4803e283f3c5e700bae02a8020980abc8b9717a5a19480cbc0d360816ab1ed125c069a4467a195432ec32d81a5e13ce119f0472431422b985e6e851d051f82eb83d088cfa433f22098194c06540337019704eb6134a5e6611ca08e48bae16fe87a110cf8867e4413019480ca8065e032e2eff831423c991e4e078c478f03a180f2c07980573021780aa02f1345d7015503f1c1e84554c845710cf88652069b0b1ed184e0632431e2bc097850b7ed17ac05b1468ba19480cacb80a112e297c3a17047244130255c0b628d174346a1948194e0cb6065f8742c119e892e11ed0bb704eb2dd6825f02eec0c0285f21742a1a801aee0d7b06bf813190988883e0252812c15db02ee95773a1050ed7c1c780fa4baee08e4aee204330bb71085288a60a92054a054b03e9d15cc10970ab92ed6451381db05d921cb60e5c84243b5f2ed0421687ddc340407305767872d91372e51873381ce01cec0e7a0737a2b997634b9953404842d3eef0a9e5bf704724314232f80cdc06810268a1540147e056842c608f683b423cf91cdc8efa07e383e1c0ea007e043d426809144e04e90fbba10b45d2a8867174d840c10cbc8cbe433021948194c0654065b019b40ce2066c0e8ca138114de082e119d1a05449701158196c849143290cc79717a10d02060865e465f219810ca40ca6032a032d80cda065a033607465116c0a6f119d0d3f0355036581b3c050a4279220790828043e4d01047ec239c8887436022198085a090f035101b3813fc84a51126889b85c702e65038f01da11e7c8f8703a801f8443d8b8be44522e51429c814d85caa2e4744d3a19b519bc865206538345c0d2005b1454f817651e7418a10c5c0c5e03ae21ec972723b795c5e1e925c8eae2f07632b80509d205d9170ca29c879b81e800f34a24242ec816c50d18868d46530329c0cca0671066b812d8131e13860a92054a054b01f491f4e8ade4573034192136159a0c50ae234603818140fcc87ae454f013a445388ca603440227857b411c95c3088ee047781d410e8c84e9114e289090bb20ca6231b2e0a03f081ea109d2229c465301a140d10068c0577016c50aa2089e03068af69700a17640b628d1743290195808420550044f082796fe887e50f8a8ae644fd0fcf4573228596f9a17640b628d174e902194814de0cb656d71f93437b2b670b5304310919059a05f71cf282d4a1740174c18060c528b4f42d422cd8855c16a51af606cd027e227ed0b8a257a0b3018ca129c04c24667219480cbc1d0b15b68472832e219500cd273de08e4ad2542b48b6ed101e040802228111811dc08ef075781d7008cc8cb6432e219750ca40654032a8345c0cd2067e034d013053a2a05b142e62ca582392b5910a92054a054b016c00f8007d503ed03eec080805ac02af219f119f48cfb433f233f90ca40ca60653819500caa065e0332033580ce00695069b019b80d020679032e01a640cd404c142612b621099804cd04cb81321159e84dc16c6023d9125eb3ee0c50892e053d218f0a06411c91ffc2d7a16b52217c099c08f644970b5d0119c85f4048f022b8123eb5ae08e4862845eb826780c64a6cc4239218a1125c052e0467229e9115c091e0322026fc4b741349159e8a6f029c0233d0af0311a08e4ad2b16a1a24f809400778077f8201c0b5a04c246672333d0cd2866a4329032980ca80655032f019e80cdc065c067f0b51411ecab5f055782af90abc8ac6056384d1842f814944cfc11c90c50ad2f042f0253809848ccf4653019b809a2899f42f201475649c18a10c620fdf5927065c432a019f962cc19f162cc11c90c508a3f05e72c9383142301c0c08094e0261245a0334c18a15a3c8c07030201fb115cc1f8e0c432cf016898b4550cd48655067f0b45915ccb3d20efcb3ce0982893f59eb047242a481528152c07c003ea83e9d0abc8ae6033e233e90cfc86520653019500cbc0d0603408197059f408f6442f824bc0aca8486119f0472449702339123c049015af2b9759e70a9e157f07c503f503f3d5fc411c9101e04080222811181d5e0752423322b98196c865c4329019501a2e0669033f013053a2a0abe42e685b1823923ff859268429042b011e41c2e8710071b83939100c2c9444230b289666c2a9c55f4b29c59728d17434621a350ca40ca60653833380cf80d2f067b01a700982ac7b42e602a780abc9cda157f0502116d05b156560b2b90cf88cfe4329019541a6c066a163da1730260cb295172eb1660d3286540334819f858e4130622e82c9e58b72c7b469b2194963b42f58129e1d15498384d1868ba1a350ca40ca70336834bc0d381139429302f5c2694b1c43874b10058c02c440200015400844094e02af21309199c86694329019500cf40d36034c8a58058feac7e42c5076a963c8b160155e8b97031424f7431143ff80f020fae585d0cce0e8a813050b6285cd58b3058a31e123760dd5058a1cfd05140f750742077b01e081cbc859a05a7a1ba90d400d6f021d090687ff03f9d31e01ce619fc865503352c418497024bc47b416c50aac0a9e0abd0422042f025380abc84c242ab03339199e85b143290329817ac0cff065701a041a3e05c042b00209d0af02b3e1a2e8652066701088e7bc10895cbc9be8586e86a006b782419229a908b08a605a882b101aa00d580d6703750221d23e010ca23ce938408e10fe6439c262943b549bb82d8c3ff81ffe07a143982aefc7a3c11c91ffc0fff15f00afe00f3c0ee6038a81e850e608f4743d283cfd093a04f0032882b98281c867c433f233f90ca40654032a819780cc80d06068b819700cd426e415dfa74405388892e04672233d08ac0490048f020980980896e42e682e582b743ff81ffe09d615cb81fa51cde8fd7424e813c00ca2af4e1ade86b946bb21a801a8e0d4e037d01c001bbe0e0e259905cc0b63085e04a70526c26143ffc57b689d615cb8a98c3f4c3ff81ffe07a14398215d87a3c123411ee2b575297042c07ff03ffc577c079e077301e850e608f4743d283cfd15cc2bbf54e227a11125c067e432a019715b5c31ec6234ae1c3b14275857742bb955cb87d495cb8efe95db8ae5c737c3ff81ffe2b8f15cb81fb40fd28fd755c10ae6052c21da65740087e4246823dd549c154010bc094e02612333d194c0cae0413a225d5b841aa91aac86a0035101ab00dd406b820b32b5f4daf058a30ff0ae615ab1586820c842bd3b5e8d3f424a287e86d70a8f87ff03ffc1d5c8eb7475f03a9956d40e7e42c518a583f401f18483416a50ac443d2566c73e256d21d8a0b528bde0300218090b9c2b76043f22fd91aae8d4e0df309ce04e382a3d09b48daf43510d8e82392ad7456ca08f6449702278467c2b99289c3cfd543c3cda0c0085ce0c05065e465fa1948194e0cce0346a6e48497022bc467432d90cb88652032a0345c0cd29b9255e6ac8a19fc894e032a819a8261416a50c528562224b0ffe1595839dc0e78ab42459b8287c144c0e66472fa297c562093dc27312b2242ce8acf94a7cacd8e57c14c414be073147332acd8395e0e5f54bd10428314233390cd28652032a0345c1a6c06990e7b018c90c2a50060928ac3e1ffc1013432881c150e78876e46a383518857cac2d55f68531024b0297c5636ab13215f0e6f4398a399915cc2af6072fa1094103c858a069fa4fd05a7c109440f442bd1a7e86a0024a939887ff01db40edc872d43b4a2b980c528b37157da14c414cc0a5f076321d9155ec2ab90ec30b37558f0516051b028bc0a32591209d404b2131f958684630aaa455a62ad1428602a1855b22aea1cdf0ca6196f0419024a810e40f529298435001ba855bc0f2645170a71c53b83d9e51f40f7a428a03d9d28d0a7720b3a2ad6421d0e77821d0a6f54cf41a806a7c3ff80ca2aab2555a8b371564213c013be0e6f420c8213d52d0353e09280419558b04f2141f062942b10a53094c41bc4987c18a50ac40dae06e701be8151e8b2e432086028d012aabc1a7e8d4643500351c0dd406fa0382853885a746809203c451a1ffc28ea0e790d170b63052a165d0ae60f422289d550434fd0d4006fa086a1a01828a828b87af411c90cf8867e4329019500cbc065c4d99062845eb02f5c3d08a5c7281314e3169d062947ff0158855128ff7431a039dd0ca205760278151494bc21430150c0544029f0a9590ae42a591531aa9dd53882a5c428a8a9e50aec2a1e1ccd0ffe150f0f7e87ff0a9c454b8851903b7215d8396c3ff854d2857603b721458145e0f7e55320f6f8396a1458145e0e66439921088ac6c3ff854be073c45738e6f87ff015d80ae83f5e1ffc0e5f42bb0f2f87ff03f990aec1ce2166e047243142a70c5452858d02c702c780c580fcf45730a9050a320a2e03b521ed154840a9e044f8307857b489d834443c9d547c29b00ed50ffe042307a110cf8867e467f219480ca80655032c034181a2e0695032e019a84dc8275a021a82b5d0ada85540beb29da15062a84c54368a2e028a8a875543c0e6f54ef0f67893786ea857325e087332a7787af43c991cbe8ae60437097800f1c851414ee878d94e2039bd53bc0f67428a03de951f4a7221ffc29e3425f0a6c05362876943b722b980c50861e14fd03b1d0a2807644a0727a090c540615281f09e714ee21ba91bae86ec43500351c0d4a0db703700371c1c0e070a036901bf0146e8461043709b2128240c77093e23098a07ca7510a320a2e0396a3b1d10dc13ee05a72164947e4a74053a629d4428c81da515cc96de53601d86097c29b013f2876994e28a71c1e4c884614dd03de90a2814681ecf04390f53051514c80f7a85731f6f857327a1821d01ce0533c84be14d8a2118535ea9b307332a690185e04590467214f0530e744225f6197a0a2814680e65072d451798c994d3039990a280732454f0a6a152d01baa169c859251f728fa043d0731832ea771d0caa0c97030a81a6831143ff80e70073c472fa1464145c05150396a1cc91ccca97a05a72164851f884724617811640842298513c58233911ec853c032f24bec311419753b8e8655034d113482a802178089c095602332209d287632de0dd4a9550dd90ffe14748a52c0e788e6f43288167415ce296d537d0289c396ca56d09d0118c42770a59439841a809d8431d90bf091d24df4072d4423296186530cf6854f0227810bc094e27e5042202a8055e824a294f82ac881e82d4a18050c0085c1486506a0035281bb81c0e06fc279b13ff0e0b062942b104ec10d40908a51e428eb4328815d809e01292059b810e80ed28fcf149503c9924d013d2024a02a3d526c2933435001ba852502d3a0ac40528134c291483770475d228c06c04360a1a881a8e0da706fb928e842302a79492c18a51b5c17e82193043903d4a13a851f20f7a452f821b85204088742168a420521e0f67460f059b1164c171134a70dae037502a3d169c852821930562040f234fd0d4006a806d709b24219411c9236c93b702ab023d9089a4eb20c528d5e4943a1a940db206ec4a170a9e060f166c8423072bd199c86694329019500cbc065c3a210a2605138463051d685760931810e83b4c3ff808743f5e1ffc0569057309e941fcc073c545f2151820268e07438221c150d4006a206a38359c1afe0d7e0372035180dc428c842d4a3ff8517e076e53d083cbd50ba8b3705c30261d239aa3021ffc28bf03b729e841e5e91ce026322cdc397e9f920b1472ae1ffc287354510a1d41ffc058a03b729e843ede118c0797a2a7850f80f6f52f003df924dc86a006bf82639098c84ae20470e074382a1a801a8e0d7f06a311ce87ff02cdc50ec289d53d0a87482d4a3ff823180f2f542ea16c8170c058a03b727dbc153c287c07b7aa23514be25e01efd04921440049bc0c528d7f04c3a21b808722004063b220794a888c374fdd0528093722a3d0d4036ba183c166c45938108421889329157f0ffe0513816283b74a0c9166ea1ba0b5285c202e08c8687ff0a0cc50b6853105330297c0f5a8f7e543003cbd0a1c04ea0259098fca07412f850ba85e0502f23131284a4e682d4a18a51ffc283603b729e841e5e8492093721a801afe0dae037502a3d0b4c86420437010e4234486a146a321a990d440d4706a7035f80db806e4038281bc439848c7645cf030dc0b78897b05c30987822e811c124de359e1ffca0be1ffc27e11415a46314f42076e422126fa859b818a51ffc28054633031dc502e281846a3835180d6a06c10e5581db94f420a270797a47384bbe3dfa4f3c18a60b528ffe04930297c1efc8a1f12f001db908e08d67435001b801b8e0dff0577816050b048ba70c3b05a94314a3ff824dc86a006b3835fc3956076e53d083cbd098c84920437010e4103c8d4653f72351c0ba8070512a2230dc63b41a850d4886a2035281b700dc80dc6093e29bf82ad445d0a00421b8087226fe12f70ffe13e101db94f42118c0797a1254092827d74937870082b103139189ea7c113e4a1a800ddc2790436021b050d440d4706e78375d20b416a51afe098e53c8217144f329d0a23450b374f750629463f031fc0b4c8a8f4376a353836d49e900c528c4e4627a9eb118fc061002d3237591bae86a206a381ac40d6a72ca0c52a7a843500381cd01c15881b9c06ea482d06514f010e0646a7035b8e55c11c9108c05124dbd06d806eb82a3d0c84169a0d4a1bf20c5286ee46efa1a801a8e0dae038282a3d18fe31da0b52898e4263217500b8a16f2143c742e0d5886ae46afa1a801a8e0d4e03770381c0e020dfa25990472431429d3d0b18058d058f011d00e708576027804a480ed48a270f42219f119f4867e467f21948194c0654032a819781a0c0d170340819700cd4042113aa247ec1e4e855002b2a1048082204c2453b08cf82aa82b5d082c04150260a29d84674221d10cc042d056ba41502b2c99744d6026f5139f01cb54e8c7a12151e86ce43510daf8239219f10cfc8652032a019780cb804214daf2719433e219f919fc8652032a019541a2e0699033502cdc0b14045d11eba359d0d6a86a006a38381c0db00dd702d329c6c1ccc8a5f138fa13a0231084ee0211073dc398418a54c588a8f461b98878f41273d8f82c16a5281c118c072fa2cdc08ba23d746b3a1ad90d4006a5069f81b801b8e06ee06f781b08228c04c644c729bf80b7885c4040f296f90970041e4ad105a942ea8175093e4194834242cdc0b14045d0238247545a7c15d809e026c2094909b594dc026ed281d060d188d067c467f219480caa0d1703350108808720ec6427506958098484aa0b630472442307a110cf8867e4329019500cbc065c0e8588f6823921d853d08867c433f219480ca8065e032e0108411ec892f022688cf85270a8f8314a31d9186e2474493e217d82ad418a50ac411fb09e90221d092804950547a9a3d0d4006ee08eba1b010d8286a206a38373c1bae4a220a6c0a2602888287c144e118c1345a31dc4cd2862942b1015d824c6076443b0a297c24d011fb09e9031d9110e8a8f42cf09a3d0d4006ee08eba1b010d8286a206a38373c1bae496a0d5011cb4ff682efd273418a10c52a66942bb0498c0ec887614763a297c24d011fb0443a21b8085a13d20547a14a0149c0c7643b12321c0c648d36434ea19480ca8066d033607465094a129843500472d177e91161ccc8e5f4396a117047ae8d67435b21a800d4a0d3f037701b089e2c17a4092805a9528a898ed09d011884277028984c2e073052ee8503d184c26210733298b40e5aa3d746b3a1a801b3c0db703700371c142c8b37093e217540838156a19fc86550211019a8260c98281cbe8a2612ee8985c281e8c261310839994c5823d71300a1cb513ac08464a270d67435aa1a801a8e06aa06cb036781c0e070a036c09880547c1088ac2c18a5142c85094279214a0106e0c76523a217e443dc18a10bd40c7a0326031191a5e86994329019501a2e067e02110695c2d8c9751132c25ea1300a287c144e0e664396a11711ebc18a14bba23d70396a97e518f4064c0fc70c46831423ff83d08867c467d219f90ca40ca6032a034d80d2806990319217b10b7c5a5e1ace86b6435001a940ddc06c208a302639098c84ad3a8b25d60f4721541082c11740e5a84610733297584b948a9f420d062843151ed8839822f5c17ac254052d4a96b04b6825be12e4296b508c225c01ccd25c24b57067c43290345c1a6c1a9d0b6323d70396a7c1d0aa8939e1ace86b543500351c0ddc0df708a30bff8553845d0153c2ade17f40877040f234fd0d400d7f027304c6822e872d850f8399910ee4f124af88bbf08a322fe80ddc8dde46efa1bc50d4006a206a3835381ace0d7b06bf836b81c2c0705035302a3d4b148511050f8289c0e648e664396a117008dc902304fb0987840f21180166e0629441b8261d0960852804fb031d908dc0c964396a3098f474958d0d4006aa03700371c1bde0492024a821ed08380837026321b051a8e0df712b40bff82d4a18a50c8c05d117ed05a952b202fd90ba249f24a1418a60b5286b006b3835fc1b4c0dae037d02639098c8a8f45ffa2e984a9c0e6652a22287c083a25470396a11b913ec11520c529023425d012b8103c8a5752a086a1873327e4c39587a3a103c897b4eab06a1863311329294094dd0d400d3f0377045180c048df746a39e568314a15881b9c06ea037d018010c04914645dd837790d4406f805fb231980b3c496a092a08771291045180c0492990df5062943772377d0d400d4706d701ba80df407050547a2d390c008642346305760278250f84a707a11264e130a24de1bea0c528562093721a81211c47c4547c191893e43ff81ffe0ffb078781f340f9c07dc07f303f9c1fee07f851bb83f5d49f2861e0937a47f927a2927449328a7b030f24f3921c232b82d4a3ff815cc24ce09c488e004870076e42de22e3846de8b7e0fc985b187ff03ffc4834893e122283fec0f9a07ce03ee03f981fce0ff607fb81fe148e2857202ba08c551faea47a124e8926514f6061e02d4a18a50ac4247f4350034fc0d540d6f06c3036581b3c06d403770381c120c85bc45cf01740130e86c04360a1b090d440d47035281af01b1c06f5038401ad8203004ca043f21100106c09af02f8092850a1485300279242b818ec848c427d0c8687ff03df9143e1edc47b1101343280381d0d4091fe0c3c05a947ff091fd0d400d3f06b781bb8120c85bc45c701740130e86c143612351c0d4a06d8035b02a3d149e0488089183dbd0edc8511410305a946bf83798130e85d00bc505a9501b016f10ba0098749378d7f8314a31d920de325a0b52862947ff015882712076e51bb83f5d48b488f711a1816f10ddc8ddf43500351c1b5c0dce037501c1420260494024aa3b682d4a3ff84870232b42de22b98171c05d004c3a35fd0d8286a006a3835bc0d5c09064443a10c01e8e9f9304ab85b1921b890f122148dd837d4451946ee90e21ffe0fde42bb2386921ca3ffc1fde85764757114651bd231d847f023fc11ee242f101b21018314a15880c8217c60aec06510314a1588485286342a29062942b1045190ddc86a0024a012541b5c0dce037523b68392045190de2a38011bba3b1919728ee10ae42329482b0b2e0b4d05a947ff082904202857402bb03fec1e1e07cd03e701f701fcc0ff607fb816f1171c05ce05cf01740130e8d7f436021b050d8486a003510351c0d4a0d3f0355035bc1b0c0e070385036380db00dd7035b0404c479a1018026501eb5479209064220021f9106c23d611efa29180a520f47427489a787ff026bc1e8e84e904d3a14d84196076e42c504708336a33790ca40ca7068b81a400b628550030685c0821688f24203004ca477b062947ff01250092a0a8f464b0291818ec8528032103dbd4026169a1ffc0906442f03d1d0a5226be476a861e475f1288151f21014378a8de823ba0d4e101a231d87ff08e6847468ff74328843510df48df743500351c1a7e06c13ccb05a947ff08ddc4700235202de24518171c0fe646df05a943772377d0de2a37a03500351c1a9c0d7f06f301be80e0a06a604c3a404c0ba005e248130435046a48c761ffc0fe75052219440ddc93f4464105a951bd016f10ba00987480d0d7f8378a35380d4c406246e886a0069f902682d4a35fc130e85d008ee85bc82d4a3ff8463a20a402de245180ba00ffb078781f340f9c07dc07fb03f5d130e93890573035fd0d82876e43500351c144e0d6f035702419110e843010658f4782d4a18a511fc08ff11a1816f10ddc8ddf43500351c1b5c06ea03828404c09288cbe0b52862942e702e780ba0098746bfa1b050d400d47070381c280db00dd7080981250092a0a8f45a723258c43c1255191c1f9046528cae182c311a1ffc11460fcb06ee4378a1a801a9c0d7f03531e658547a2d390c8443260c528b1f02c80b4e8377237790d4006a206bf83558130e883710fd0ffe02bb07e582d4a18a10c528fff02b101294130c211545e7817a4437485fe08a3247ec17f606ee46ef21bc10de28887435001a880d4a0d4e02168135810cc06a806b3835ec0d9a0dae037501bd00daa06e406e301a98103c84b0421925f340be28414020e010e010dc083604378293c3d4208fb04838243c122c0c66063b818f8151e8a6744fda14b013fe05061126889b845440fc643e903e1c0fc207e603b423cf90fc087a8487da417d144e04e905978161415f422b345f308800456e8652069b034f80c648c970c8b066d06978269d0a70188a454886520336834bc134e85380311231190c1a05b14346232980cca0671069721d7868b815450dec3ffc4452229d42c2816a0e54c899914b419940ce204b609c1055405f30522055bc3ffc451e07ec07e781f140fd2a27344c106284573089f8450a22744603818101dbc9f8e051386218239218a10b180b1e03b522b3944ec1a0608e48628428e828fc1e6e876544d3219b9194c0cfa3d09227244c1227021f70aef02c222cbc15f488c60c5085e505e701e891eae84e904dfa4444268c3ffc0fb08fa7487da2b98165e891e1ffe225d112c87e9857303ffc44ac8756487da2cbc15f4890a1ffe224f451383b5d21f68b2f057d21ec90f6a7dbd0e7424fc09400ee743b9213a4260c13460a92054a054b02add211a2b5e08e4a21c4222811180e7c874643a22289c153c04e910dea345d0ca40cb603368119514de269e16ac05ac02d6888710ea48746454f02b99053c11c910ac0857071f21c510e2c8a9e0573013a40acc84d143412195466fc87b043f2a20e4573015504428140902a80ab7831421724184e056e4319259b4683c1da51e7e87a9427482a78440014090210822780abc882742e681728270c195a0c5085cc02e48309c09c086324b36867190f681da51e7e8a9e10dea345d0d1886520653019f019ec0aaf236b0ae643bd0472429c814e80a6c0a2703b12269d0cda8652032c81978198e045a024888f690e727a393f1c1f9302d8a2a7c0c1a8752096c04e045f3861882e0231191a3c8c97032901a5830c43b190ec48a9e0274886f51a2e868c4329032980cf806800332819c4156e8566425b015a8270416c5414a860d34a50ffe07ff83fec1d6c0f0f03e681f380fb80fe607f383fd80ff0a11c03f2a3ff8423c212507eba2b990d341250483416a50c528ffe02b10187842d686a006bb836b81bcc06f410912178917be85f0422002e38173c0c6603208190009580a8f47b7a12504300090649a581ae10d729daf43510351c106c0d9f036a8365c3e4e299e09188896054f0307815f4217202e0016c51a2e868e4329019501a1e0d0e42d90d1e4348a19480ca80684034502bb857b416a51ffc0d3f06b7836780da806e006e381bb80b788b8e05cf02e7c4274844010a983dbd0a22212703b72162815de081e441b0b0687ff01588095805f0440f21bd51bdc88360437821b80d4406a5048321ad01b5e0d7a052787b5c151e876e451387b710a60050a4fbe1f7087ff015882712076e45138849d095805f0440f21bd510dc06a20fc707e4c120c86ad02d8a221d153e7e621ffc20811edf0574021c04a640ac406ac037a08458443c3ff8161c1f960ac41013464f8381d17be86a00de904d60be120534350034fc1ade0d8606cb036780da806dd06df01bb81c0e1013105208409080c7a390c2a04210f410abf843320fd87ff03ffc1fde11460ff105a947ff082850958081e421c021bc10dc20c707fd83c3c0f9a07ce03ee03f981fec0ff707a3a3f5d120c85bc452782e380bbc07e5457302c381ffc20de03b72289d065c49e13dae8452022001ad10d6a86a206a381af00d9c06fe036c01231151e90ae42ca014c00c2209e613f71f8e0fc9816c5153e7e560b52862948a3215d8178e05e8031d01e141f2c0fb603f803fe80fc887ac47eb23d190c009389057301bf121e2076d43528289c0b121f8e0fc981bb0169c8b2f054f082950aa80be6295b1f950b630ffe03f9045187f3c16a51ffc05621032045180b788ffb078781f340f9c07dc07f303f9c1fec0f6f45c701738173c0b9f0279015840fca85110587072f511ee0ffe103b01db941020fd742ba1fa6831422b983f1c1f9302d8a1838188c8c970326018c93f2434da24f084400f6ba1ad10d6a86a206a381af80db02066453d82079096091d9043787350533c7f6c547c2cdc5a7c16a50c528ffe02f4018e40c740ff742bb018011bec8dfa4351035380d7c0d5f0443a735425843ff81ffe06a803560359c1aee0d7b0363036b80dcc06ea06f301be81c1e204047fba3fbd0ca2057621a90ffe07ff87fad11fc08ff047b880cc403c07f848a321bc51a9c06a6234505a94314a46890d428d46435321250092a06a206a3835381c2c070503788404c0b788a8f42e702e780a500c9618ed0ffe100421614400e8a460ff68221d0ae4057607b7a1f951ffc051102c501db9153c089f060f027bd0842067548ac8abf90018801409282a3e202692480e0b05a94314a150814f6086e024a816990c84081e4350a35190d4c86a206a3835381c2c07050378831d90b7885ce05cf0c9682b10135021943ff81ffe1ed207fd83c3c0f9a07ce03ee03f981fce0ff603fc27c990fca8b0e3fb5045208e30529096105a947ff018780bc48b8e02e702e78173e1fc942888287c144e0f6f47bf21db908a408bf08dd0ffe0fdb01db9248c857402c5011c508e0890f02440114809609737441b013691a8c9daf46a3827188c943ff80ac408c60fd2a15c815cc0fd7421c020790d428d4643510351c1b7e06de02b0816682b8c7e383f2605b1454f87e60110e85740fa5a12b0149e1f590f9b87e2c547c3ff808600f4749ca01834fc84345d0ca4067c3d09062848da1698834ca19500cfc7a120c5288874fa5a7db43edc85300fbe0123113ee04f806430142918ec8d9f4351070482d201688215c8b0746a386e58350a35190d440d4706cf842b80a1484f8091911743d091f623db906294437814c8103c8d4646a381c14215c0c764246227dc64341b550dac86a206a381b840dca127c45a302bbc583420d8103c86a146a321a881a8e0d5606b301b280d88087e42312132414bc273e09608529026d27ce5106c081e4350a1a910d4406a506ab035981b3e06cc043f2118909e409c60a111f310547a404d168e05a5038221a880dc82c1e138c04ca46c3a1b110d440d4706cf81b541b2e1edc4279050a82d4a3ff8120c86b8435ca1ae91aec86a206a381a941a9c0d9f036a81b901c2c0d4606cb8377c0d8a0e0e02de2404c0b9c0b9e05cf81f953dac1ed703b72289c3e08207a3d069e82430a94098314a3ff826960836021c013281fae8ae60f718221d3dd89eef453d87b710a60050a463b213e4190c85a402d10b078314a2a3d0a507b960c5284f202582142809b49edc0295031d9166c325a0ac4043242560135009e40a8f428503ff814ce8f7e464387a08f4241628b9bc3ff80b0a05890e56876e8314a3ffc0bc20bbb08a3237791bbe86f04378a1a881a8e06a506a701b900dd206f8035c81b100e0a0dc603530404c2f9a1eb5048322c7c0b200fde42bb0b4e847d87ac50a521cc73cff0fff0f468221d0ae4057502bb03fb80ff207c803f703f19161c0fff0f5003b5d09608452224708c60513820790c52841c041b012c1149e0a8f496407a51191e7a060c528c76463b87a39184c0b16160f14093d09048a040f22a3d3d0a862943248409810de2fda088018020842561a08422afa3a0018a20838083624f9043009b506fa4ee50df7840f22bbc0838161213ce1e6448a322efc0ddc8ddf4378a1a801a8e0d4e06bd835fc1b5c06b9035302a3d34041e6642949cbd8258040904c3c14441ffe1e2f076ba10983c821d4f4f2a82a3d1b5c86d843500351c1a7e06c1236f05a94f2602639098c85c40812a1a801b4c06fa3b690d7f436021b090d4006a20352834fc1b4e06b6052ba1220891c78c1095a05ee04c7235fd0d8086c1435001a881a8e0d8606c7037dc17fe85f902650110026cc77a02d4c16a51ffe1e12441f068091a7e86a64350035381afe0da606d701be80de20a8f4f0a278580b7885f605ffa13540988902303df2771cee4c12b40bdc758214ae890734430fff0ef5277b03be807be4f0407800151e8dae48e906d882fc825bc098c8d7f4350036180d9204c9139f1df20263212e8103c8d3f4350a1a800d440da606ab0295d11ee21fa3b8e04213b9306c043510369c14ae890702109a218256817b8eb7c16a53a9e9dcc0547a14a43bb885f602de21bb90de286a006a7035fc0d4c46de0b529dd004c7235fd0d400d6f037701c28120c85bc424a830d864b4754909aa06a0037d0bff86d721b610d4075563a1668860ca44fb60c508cb6432ea19480caa0d17069b01a68e7cc16a53b5686a006bf836981b5c06fa04c721319151e85c4052ba2ffd11ee05f9041b8207910fc86a143510d5682d4a34fc0d540d9606cf013c83b1c85c4040f2764817fe9d9d0547a764436c4763d0d8086c2435101a941b4e06b6052ba23dc120e04883afb0df746a381b04106e131a1ffe1d3204c722a3d0d8086c2435101a941b4e06b6052ba241c0910081e441b820d8141e75d60c528fff02fc8191810fc8837041b0285808dc07be476ba143422d4842134d1098e46bfa1b010d8286a003510351c1a7e0d8606c7037dc17fe85f902650736426cc221834048d3f46a321a801a8e06c6037d01b1039a013660d4435fa1a8e06c10ea284c6826a82ffd3a8a4f423a801d470d0102639098c9d4843501d4586bd84b082d4a1588e95416a51a7e06ee040f225dc2de416a50ac40d7f436021b050d4006a206a381bb80dea0df73a470a4e025602a3d1b5c86d843500351c1a7e06c10d01098e853b09a7869fa1a990d400d4e037a01be80de205f102de217d85ffc345d0d1a86520653819b419ae085e04d3a269909d21322083a207a13ac094f09850fff03db21440e81411c9108c1d0b047b222b8d02424bc8e6416a51a7e86a64350035380e0006f139891cb1120d0fff0e5387b6833e219f90ca40654068b834d80d321cf60c6509d604a704c2832601889188c8c2e227b05a942b101b741b7c06ee02b0815c50ab016f2215e0a2f0443a4a48252e06ae44832351c08a406b508e30d470d730629453301928120c9626169f0ae6155f0d6f39ab0d6f0385072a8483410c0e5ec363c0db004da4e628a8f85ffa17e4265411c51ace86b543500351c1b0c06d8026522718547c14c8265416f10c32313a160e886e24f706a00ddd0460103d0d6f08d1090686a381ae4a5e41b191b1c86a00351034fc0d6872c21a8e070518ed045408e308b7103d10af08e304ea025904c18aaf0470861705b1822e8470859f8c9682c48ed782990c7687ff86a701dae89370dfda15c80aea07e947e327000351e07a14d49219f119f4867e4329032980ca8065e06830345c1a6c0d1f034c8719434a80f5642201c8988d189068e3c072190a84706238e2852a0314218a50872090646bb235381c1c0c764643818c90c98060c188d1a7f435ca35d91a8e0d4e06ef83838e1cc71bd38801b1a1ffe09b642528130909d40f564e3321a801ade69fe1b5c709e08e489070218014a411ec8fff0e0c07124388c85f202fe0697c0b629a5602aa03d590bf206284314a2198138e056e426d216640d8c86324350031dc828c1bc51a9c06a638431c444e2006fa8e15070e417fe9c3f43501c3a82d4a35ec0d8c09b645c3095f869f9c2182d4a18a10c5285e902f702f780b788c7645c70321c0b628632425482a7c183e17020e0a8d4706a31c2187ff81369138c0a8f4b1a014583df43ffc0950081e4261221bcd2c42afd157c8a9f02aa05b187ff829fc0a88101345ff0381d0e088705438321a800d440d470352858d00d8c0d9f06cb81b140f7c84da42790132909c408bf141f066a432a833f8d494243c30dc11ba36aa88f7048386fb90a8810134703a1c150d400d4706a3042bc23dc47aa33f09bba0dd886f8d0df48dfa4350035381a7e0d5f08579bb282d4a18a51ffe1b7b0300a18010bd205c107e3216f1171c1acc03d0a14a417bc1bc64857a11b41a7e8d4643500351c1af606c606d701bd00d8807050d528a8f8443a1ab10d5a86a00351034fc1b0c06be06c70207910de095f22b106ee4378a49ad0d400d4e042381ab00d4c11eb26931b760dd5237e923fe8d4e02350357c9a4c16a50c528fff0dbd8221d0d5886ad435001a881c0e0d8e038406e580f4293fd42d4a173817ee05bc45c31a3a82d4a18a10c528fff052382758094c1a8f46672333d0ca40ca6069b019b810bc09a742f482f5c0c04863242e70321c1f8c85bc463b264a436b2476a1ffe1a4e421801e8534726a3e0c528fff0857a11b411ae0d3f46a323f190d400d4706bb836b80df40e0f0382864a4151e8649063b231dc36b2048c4af3069390f4285e90d47a32190c145c460b240c1e054f02be8b3643ffc35da9b254857a211c1a7e86a146a321a910d4c8fc6435001a881a8e06a506a701b181b4c06fa06bf0367c0df006b9036201c140d9806f104832404c09e41b2e03d0a6a3d0cd4843a032a81fa519fc0ae62b0d05a947ff84d2c087404ca03f4a6c0135f485ce09790fff02b106a910d4006a8035601b181b4c06fa0443a6a9d1a8e0d4606cb81b401bbe04f20d7086bb90d7086ba46bb21a880d4a0d4e037c01b141c1c081e4437820dc08700432426501fa536009afa1f8d05a94314a4a380c04955805ef13fa82d4a18a51ffe05ce02de22fd92c6815584323019240f7c85400a111aa02f8d1aca0d5221a800df41aa746a3835181b2e06d006ef813c835b885440809a5f191c1c8d4e1aed05a947ff818050c0085c107e3216f10ba00b9e040f210e0106c07e94b1a01ef90a2c142a13ac04a6348905a947ff842bd1a7e86a146a321a910d4c8fc6435001a881a8e06a506a701be81b3e06b9038281b300de209064809813c80c02860042e0816f10ba00b9e021d01248092807e9450b858d03df41ae40e0a6a8a326c31da1ade0e070be32404c146c05162a2104ea24f30c270c651a8d4226024bc119e8cb6432e219480ca80d1703349a8b87ff815c82b0c3f1a13ac04a609851a6d0d3406a2434f816c6095204c2453b829b80c1c0c46434c232980cea044e13df0439120d089f119f05cc0c4504a802270130909808a760537012d0119e8cb6465ba1948194c0672033a813c427a433390cd28652032a01138d0d4345d0d1a86520653832d8197e1017449701138467c16a51ffe0b7a0254816f109848bef02750f5682aa0abe82750259c260c13a80950130a0b80869846530d1f85239a4687ff810b4086007a1452382758094c1308098504a6134f0ae6281704c246672333d0ca40ca6068b8347c0b62860e054f85c0829489b685eb83078b88c16a50c0484c542e204b08314a51fc0bf231da0bc2051a0d00818050c04881e441b813191afe86c2435001a940ddc0e0703811143822701540157e867c433f219480ca8065e032e0405d125c233e0c508a4704eb0129809848cce4667a1948194c0672069b019d409e20632430604f5820c884e820c881e822b024b84674186863b4109040f434fd1a8c86a643500351c1a9c0700038281bc4966467b10b2467c20b5286014300232590b820c360b790fff0b668fc6837d259f8878c3ffc334a86a0069f81ba00ddc0e07085784e240f2a99db46fba37e91a8e0d4e035a8357c88843ffc1f8c99cb09622673408e286b546a381ab80db010260443a4b2009142a3e121e12a4110f062842a00145833748c870587030782db08b26031925c4409500422069b213090ca40a7727330629463b231dc33568fff04878221d161c0c1e0356a5c440d4414af0384057983d0c4599085a0430040f2219810de4c860b52862947ff81ab01ace0d7706bd81b181b5c06f4037d0383c32de088749c4810b40860090f0245021980f2a87a14238a2379148e09d60253014f80a2c11eb48f704c850d428d464353226dc0d440d4706a70526c0d9406c40378825fd099204b104e7a17e417de0c7642de251fd0b8405ed190d04724314218a51ffe083e0213042bd0f2a8fc646a321a991a8e0d4e036201c140de219290c8a02a3d326c052c063b231dc2bcc07a1452382758094c04c246672333d0cd08669432903298194e0654032f019c80cf00d17069b019d40cf20699080ba18c9192e0a7a4247064e809e20c1e09eb06150282230fd096845760b52862942b1031980c9205320300a1801099405c104af817c5086026be0c50862947ff829580a520c7643d0a321c13ac04a60261233390cd28652032a034d80d320632432601830161c311a08e4862847ff815000a2c08d603df22edc2d9c048c4216810c00f428a4704eb0129809848cce4667a526d0ca40ca604db814b40964065e033c034d80cdc1321480ba269d123c0bd7028221854319418a131b818a542f281d641f2e07f10c1006151215e8fc7469fa1a800dd40b4f42d424108165e0592043314ac8314a1758318e84820290014840e9807cc047d06080319e84260ab08f1f89eca12f831920a8f46d725f2836c41458146c55b20c5298be458f81d540b509812428c81e51176e1f8a0c5298aa0c1006151084c10af469fa35190d400d47037501be80d720b4f42d4243500c02985f4324023dc85745f9d13ce177245db87518ba706298c27061fd089004490225012000902075a0205011f80e928516046fa359d0d6a86a006a381aa81b3c0e07036c0375c1bee0b4f42d4262180c5285094547a32380c8431da0c52864a052f031d910fc864002b806008314a608030b2186d4290014840f7485160547a36b90db086a006a3834fc0d6a10af02382117840f46151084c10af469fa35190d400d47037501be80d720b4f42d424350304609064bfda12580a800516051b16448314a2c7c1ef685a8428b181289c485a10c28c2458bfe45fed0a2c0a362a3909ff0c1a215240a940a96074f01f080fac0fb60c1006089107c10af43e9234fd0d4006ea037d02d3d0b5090420597816481f4e8ae6085290278be705f9c304007b507b701ec0304484260857a34fd1a8c86a006a381ba8169e85a84b80223dcb39c4e242d0853020c528562051786048169e85a842c80604111f406350be6a36bd0d440dcf165d06ea4b9e0dd78314a5fed2ca40a4f05a7a16a1122c05940bfe242bd1a7e8d4643500351c1b5c06fa038282a3d21a8064a18ed119023e1150105a7a16a12fec10af2e0f0629469fa35190d400d4706d701be80d720705086a024190b3c0496063b21908547c18a5089004490225012000902075a03a4228bc11be8d67435a21ad50d4006a206a38381c0d9c0dd705a7a16a12db286294321031f84fdc279cbe2c18a50a400521151f06a006a3834fc0d6a5cde2524241a0c52861e0bd922c7c0eaa08fb02d421ba91bac8dd7435001a881a8e0d3f035881ad4215e081e422a110d8bc7224f8127e074103bc83bfc0f0a07890bd384e242d085c420c50883e0213042bd0ee08efa469fa3519098086a006a3833390cd286ea032901950169e85a8469b01a642e0088f708572321c161c52c22ea417720bc421f301e3e842627b317784b29016a10b241684421301e601d0c0f2703c923078161c0a9e0b36245d020844fce2a020b4f42d425dcd084c5c0227125c4208900449024001d680814047c023f03a1d0a32042608c2811c51ace86b4435aa1ad90d4006a206a381a940d5406ee07038369c0db006c208a304a38261e0a8f42632139043f412f82de2174503a8974686b3a1ad50d400d4707038375c1bee10aa169f07c42e2106294b9b214800a42074c0b2202a3d1b5c86d843500351c1a7e06b50857847ac238418a52e2084440224011240ea8075a03af03078161c16d842c902c980b5086ea46eb2375d0dd886a003510351c0d4a06ee070381c280e1006b5037e0237d0a7c05400b88852bc0e8a95e6063b22cd8b4b45a7831445c382a022d3e2e1815010b5117000868043502e0a8540094904a5c48345c04120c9297429f1644849394958314a1588107c08470857a34fd1a8c86a006a3837380d720b2e448321908092c589611ee047c047d05948169e85a8448b816502d0096e20314a5b5d21a0064a086a10e88314a42bd1a7e8d4643500351c0df40705086a02cd863b43078b65c5a101cae0735039c039dc1cf416b7459b05b290b240c1e058702a78b42c18a10c5285a84375237590dd886a0035101a940ddc0e07038401bf018ec8c770af301cc1183c0b0e2d3f0b4f4375237590dd886a0035101a940ddc0e07038501c200df806284314a3078161c0a9e0b42a1648164c1696063b257980e6094af4667219a50ca40654069b01a640c648c97188d05a943142321c0c648d36434e21948194e0d2f034681885184c0c2e064b216c50bec0b7a0b7915202cd9165205a7a16a10b2859ca1cdc96522cf906a0069f90af85a7a16a10b280fce0b39242bd0fc80d4646a382cd885744340219290d40350035bc845c329869bc18a12cc0139406232325c0c648d36434e21948194e0d0f034314b68697a52e834c43ff81ff60f0f03e681f701fcc073c47bf21f950844058a0b2421ba91bae86ec43500351c0d4a0d3f035a83578215e44421ffc0b0e0821058d07ebc3ff81ffe156c441f011b42c6607ce03fc21cf1215e8d3f46a321a801a8e06ea035c96088573158d8314a3ffc0ac41627463381fe91cf690af469fa1a801b9c06ea2a4304192c4b10b00dd50fff0abc242bd1a7e86a146a321a990d4006a206a3835380d8c06ea037d035581afc06ca035c81c140de210d40b0601e551e3e58220bac180a1ffe160703db21ec02ada2d3e1ffe15df07f701c880eac0f0603e401f240fdc07be47e322419176e048d023923ffc10cc134b07ab213a80964052d0260a33390ca4065e066b019c011ec84dd44c7a265810be4c860b528bde0643218010c0485c202e705bc8314a2d3d0b508b2f02c90574d0bac06014301219200c80156118ed15cc0ae823e5cab6c57390ef255b620cc87182b9507d2482114a282d4a18a52ada851c029101f4011fc07c4482101f1915cc0866043f821f9136e15aa4ac78273d17de0bf702de2136816f4079c44eb0129809848cce4329034181a2e10490b6305a94300a180917de05e902de255600f388a4704eb0129809848cce4667a1948194c0cd603370132026843339199e865206530345c0d0205b1454f856882d4a17404bd456150c98060c062321a650ca8067e02a80abf83142503d0c2a0c2e0319234d90d3886520653819f00d1a0abf454f85b187ff81cd00e748e5f4399239b9176e1299037502d3d29960b37120d062947ff854710f928635039a23c7d0f6087ba42c505581176e1f120f88955d2aa908be103d083609f7016a1253086a0219305a942f701809170c136210cc155042cd010e09f7c1f1915cc1460069f854a0110e842d040f221bc2a7a8f4e42c9012c80b508dd746a3851010d6a089611bd086f07a7213a80964052d0254015400844097f46672333d0cd486520653019540ce00681067f013810aca856a0abb05620356a35790d4406a506e781bb0165c16a2183c0a9e09f1811442be418a51ffc0fff02b1054411fee863407f7a43511bec86fc4834925e87ff03ffc2a1407f8439e252fca32416a50c528fff0a7822d980b6a063603fd253f873dc1ba90d400d6f28c5058a0a31235bd0d7086a0035101ba81bcc06fa037c02f180c02934b08210bf687ff853001cae0e67039c01ce91c2e0e5f473321cc91cdc8bb729c30927120d0640165d10790c0514ce02c50532c120c848d059b82d3d0dd48dd743500351c1a7e06b5046f22258103c88770398a12c8a43c11a808ba090646b7a1a800dd405a84821016481cde8ae6054f02c38183c52d6297c52560924442a08ba08be2213045d120d0d4e1bf50652065301a100d100aee0af304510211015f1157e91590d1113940c6509d60253132e8897056e8314217900bcc07ea454f02b980ac8909c0adb0d16432a8cef82a481528152c0fa7458702b98214a2ade199c8ccf43290329819ac066e21d30fff0a332161428c8079543df21ed928a20fff07e3251cc120c926f28f7108d0add04724254051010844042e0260223d92650333a0b528601430122fbc89dc3ffc0d580d670443a23790872042d044b146987ff835bd0d4006ac06b38221d11bc842d044b04d2c28ca3d5a183c0a9e27d7146428b504b22881058a0a3085170483435bd0d4006b006b38115046f4125410dc4fbe1ffe0fee03fc81f200fdc079543df21ed928a08bb71f8d0fff0a1d024191ade86a003560359c110e9392046f210b4112c134b07ab212c81f8c84a802a801088098093f0104f0ca6195d0fff07e3216a50c528fff093721a800d5806fa0443a4e4810cc043a024a821b80872042d03f4a4c8515cc081e4350a35190d4c86a206a3835380db806e4038281bc428240b0746130503d18ee0c764323030d824fa18020b52927b09f6055a8a048154008442afe192e18ca107e0555157d0628433e219f90ca40654069b01a640c648c970c45055025210d471bbf0601430122f780bdc0c7642fb05bc86672194819ac067022af06a00dd512901e4d0827426124bb065742d3d25321baa0cbc23da0ba4180608e493b709f184f9011ec844504478af6859393db8687a1a210ca40ca6069b01a609d8c325c8f441a8069fc307808a015f20c528520029081f441e3e85190547a36b923f21b621bee9099098d053c0c451146261f0d6f435ca1a801a8e0d7f06a30377c228c473a103c8d3f4350a1a990d4006a206a7035fc1aac06f1043da451812de131a0cbc86614329019541a5e069e09ca1139869f835bc103c843c120d13a34697a1a610ca40ca6068b832b80b6284aa104f0628489a04e500c649302034e2209d194e04aa034685b186978c4686d7037380dd4128a151f064c060b8c46899ba2a780b140fff03fd01f240e74938803caa146493c42edc144c4e0e0ca4067009c110b01acf0fff02b101fe80f92073a4443a10b426ba07b6451784a48120c91ff08d6047901ade86b8435ca35d90d4006a206a3835380d500dae036a81b900dd206f806a301b881c1c1013021924d2c103c8a4e020e12ce84f384d510a2c12920483235bd0d4006b006b3923c87ff81ef91ffe132d09a583d5909d404b2021104c1821c821bc884c3ffc11ee08fa097e21430145e05190992a221d0860042d0991a4cdd0b14079545db933587ff81628783416281ffe3f1a1ffe0a9e02c501e8513ac04a60996810882614333d194c0cae260b06521a2f067c4329065e83352195467f43ffc0b141cea1ffe058a0f6d0fff03d0a3d590f7c8a4704eb012980a5a04b204bfa3339199e86520653019c00cdc04e0484e89a782d4a18a50c04860145f7017e089e44c184cfc269d25da333e22221376084404a802288827832b232b90ca40ca6069b01a6089cc1628973c1948697c16a50c52914603012180517dc05bc42f68171018ec898e4703a1a806bfc329833743298667c4518098c91ce234906d8151f0fff03fd01ce9110e91ff08d6047a923c8090f0245046a50d40046e420e021bc0da806e006e381ba01bde0e07035aa404c1a8e06d80547a4b20964c44e80c0491430c0312c624f90629432505a082d4a4aac314c16a50c529105094b8241925480887494f846b0091411a94238247a90838086f035aa1a801a8e06d406e3837bc1c0e06d80583a2a3d191e0c764533a18700b788bf602f68600835724a691a8e08be035a84708443a47ad121e0d3f48d28471835621a801a7e207a1ade86a006b3811c1106c442211ee045d25090ae605538ab782d4a18a50c0492810c03062942b1049885a7415880d5a925e1abd0562093721a8092c4190418ec8a5742fb017b82de42bbc2c2416a5173e156a12cc13061ffc0fff0923223dc24c60fef03fc221b824da86a0069f91a288e5a45190de2881e46a706a68703a1c150d400d4708f911cb8249126183210b2e8924849650d4048ea0d4406a506e781bb0165c2d3a0ac406a8035601ac01ace0dae0443a11b910dc049402192207908a88d4645270351c8c941ae51a8e0d46234511ff091404790246e923b435001ac01ace11ea08d081150237435bc1c0e101302c511e787ff03ffc1fde07f848fa8241923d486a008fd8475d110e86c2448781a940d6c11ba0b528ffe07ff847b82026121207f781fe123d68d3f435321a801a9c0d7f037884518131c84c64301218050b880ba60b7912080483248150d5c8d5e46a381a940d6a06ec02c511f086b7a1a800d580887441b016282210115448f71013837d246150d400d3f23d706ac435721a801a8e06ee036091d7835ca46f51a8e0ddf228d0642169d0471424485a88382a351c1a8c0836103d06ac06b3917583260632823821ad51a8e455a0ddc8ddf43500351c0d580d67035c91768378a35380d4c409a0b84321a08bc04ba0a151146081284c688980dd7835621ab90d400d47069f81b04098c84ba103d0897119f0562035401ab01afe0dae0443a1319131c849408122351908648d47026a119286b7a1ae50d400d4706bf835182048131a22e804210abd0d36434e21948194e0d1e0346816c517ac1702110e84380884a243c103c846e469fa1a806b3c12e0533c14c4547c21b840f415880d5006ac06b3835fc110e846e448782419086486b942560351c130e8d462049070508098a8f8443a1ad51a8e1aba0d1816c61ffc118844ef013c0797c3ff80e7889df1cbf0df746a381ad408dc8448021601be91bee8dfa43500351c1a9c0d6f035a8357c120c910b08dd0628433e219f90ca40654068b834d80d321139462b114185d705b1859306328310a195034cc221d0d5886ad435001a881ade06bc0246090686530698830705b182b422add0d028ca619f504ca135f098f09bb06ae06eb9059848324161121e0dd7489804718375242c048342d3d1bae86ec46a381a940d6a0d5e221905a945dd82efc2de416a5224418a60c980622462321858182c16c618ec85ed0b7911150b530628489a018c9180e06040c430c97030a0622835101be05fb4351c35ac17b463b434191a0e86520653019f00d180ab745d7017642d8c18f8170e17c6222c207a223805bc42e8817d80c4a863e18ed05a94314a2e1c0bda062543230c76841b046e85df02ee82de411b009102a3e213019b6110e890f040f220d846f411c5121e221e106c0906440f21ae51a8e351a0ddc8ddf43500351c0d580d67035c8221d08e2890f120d06ee46efa1a801a8e06ea08570b4e821809068300218050b8217c60df48dfa4350035381ade0d5f048322458443c13204cfc18a520a443262066103608200418920ca1092084a8431109e010d7219704e9137f0d6f06f78241908722fda08e48f9603f808f682d4a18a5179e05e80c010dfa4834a3538122c0d5f110f10c002c50b4f82b101ab01b9c0887448b0b2e823923ff80f9a0fe611ed0472485e023d90e3242ee0e42058a059b82cd80b5090ae46a383518215e109a4845a1be90d4035be108e207a0c5286b90382903882ca0c7682d4218090c02864003240c76833e233e90ca40ca6068301a0415ac856442f9106a8683219483404162884b4351c360c19483384423456b4423c2d4411c90ef4078111ed047243e083eb847b44208845c30787afc34190ca419f20c528b37059b024190b280916063b2221d2038381e0d7086b946bb21a881a8e0d4e037c035181c1c41e20c8031da0b528629459b031d90c80060243002173820302fda0c528d6f0703824190b3c31da0bd218020df486a006b781254483411c91d2e075411ed0472473381ce047b41bb91bbe86a006a381ab00d72088745a7a16a1092a0916120d0a9f02aa105083500381c63b411c9209608f647ef81fd02d8c1f281f3c16c60b528b8e02aa016f10adc85c102f9060082c5016685a7c11c9162e0f8e11ed062945a7215c50bf0043a063b21650483411c91f3e07f511ed0472428e03e3c47b411c90fc20f8711ed047243e283f3c47b411c90f8007d511ed0ae60abb0438103d0d3f041b881e82d4a12e812ec081e42de21a991a9c1bc60d401ab21b5c86a0069f821bc40f411c91ffe07c803f708f68314a3ff81ffe100807f781fe10ff407c907ef01934193c31da0c528ffe03270327c0ca207fe03e703f9c1fee31da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16010 20105 == neg 1 ||| neg 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16010 20105 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩, ⟨(m.upC 0 0 [1, 32] (by decide)), ⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩, ⟨(m.upC 0 0 [4, 16] (by decide)), ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [6, 0, 12] (by decide)), ⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 14, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [2, 14, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨(m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.upC 7 1 [6, 3, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), ⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [15, 12, 10] (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 5, 53] (by decide)), ⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 6] (by decide)), ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 9, 57] (by decide)), ⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩, ⟨(m.upC 26 0 [18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 58] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [38, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩, ⟨(m.upC 42 1 [43, 46, 58] (by decide)), ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [46, 58, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [46, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩, ⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 34] (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 54] (by decide)), ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), ⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 42] (by decide)), ⟨(m.upC 58 1 [62, 50, 42] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 56] (by decide)), ⟨(m.upC 60 1 [62, 44] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩, ⟨(m.upC 60 1 [52, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.conC 1 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 1 0 0 (by decide)), ⟨(m.bitC 1 0 1 (by decide)), (m.bitC 1 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 6 0 0 (by decide)), (m.bitC 10 0 0 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 13 0 2 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩, ⟨(m.bitC 18 0 4 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 2 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩, ⟨(m.bitC 25 0 2 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 25 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 34 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩, ⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩, ⟨(m.bitC 41 0 3 (by decide)), ⟨(m.bitC 41 0 4 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩, ⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 2 (by decide)), (m.bitC 49 0 3 (by decide))⟩, ⟨(m.bitC 51 0 0 (by decide)), ⟨(m.bitC 51 0 3 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 58 0 0 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩, ⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 3 (by decide))⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩, ⟨(m.bitC 12 1 3 (by decide)), ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 13 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 21 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 1 2 (by decide)), (m.bitC 27 1 0 (by decide))⟩, ⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩, ⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩, ⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩, ⟨(m.bitC 43 1 0 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 53 1 2 (by decide)), ⟨(m.bitC 53 1 3 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 1 1 (by decide)), (m.bitC 54 1 4 (by decide))⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 57 1 2 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 2 (by decide))⟩, ⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩, ⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 3 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 0 11 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩, ⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩, ⟨(m.pairC 8 0 22 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩, ⟨(m.pairC 8 0 28 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩, ⟨(m.pairC 11 0 21 0 (by decide)), ⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩, ⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩, ⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 52 1 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩, ⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩, ⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 1 (by decide)), ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩, ⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107)) (b1 : f 1 = true) (b2 : f 2 = true) (b8 : f 8 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b49 : f 49 = true) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b106 : f 106 = false) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 5, 16, 65, 77, 85, 99, 121, 131, 132, 143, 155, 193, 200, 212, 215] := by
    by_contra hno
    have : (neg 1 ||| neg 2 ||| pos 8 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 49 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : assign p 2 = true := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b49 : assign p 49 = true := by
    rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : assign p 106 = false := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b2 b8 b32 b38 b42 b49 b60 b65 b66 b71 b77 b96 b100 b106 b107

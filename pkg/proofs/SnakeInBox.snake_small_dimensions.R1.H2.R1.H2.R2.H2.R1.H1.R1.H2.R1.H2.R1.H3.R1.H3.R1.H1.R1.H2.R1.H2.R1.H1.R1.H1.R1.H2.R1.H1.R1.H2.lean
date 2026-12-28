import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 8247209713667)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898505))) (.fork (leaf 44532435656713) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 97316511015049)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240))) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 119309428007049) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955)))) (.fork (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585063))) (.fork (leaf 61026049777679) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 134702322573461) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135802505322675))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 136617030250594996665729156) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 118211393151111) (.fork (leaf 127007486173319) (leaf 127008023044231)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 48933703852103)) (.fork (leaf 48933703852101) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644899552838074382) (leaf 131405666967751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858267791) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076869)) (.fork (leaf 48933972254741) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611))))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 134704470319253)) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804653068499))) (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 122609976533143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426865737))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218709) (leaf 123709890928797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717661)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186958) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374))) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 140202699579551)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 141302345474257) (leaf 141302345441489))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 135805190037703) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)))) (.fork (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 110016824868412175078228012))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16846315739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4325665) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4276551)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))) (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424121) (leaf 4473273)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4440517) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 9663807499) (.fork (leaf 1204235) (leaf 1138707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1597451))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1138803)) (.fork (leaf 16643981323) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10939990040) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))))) (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1597475) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 12080341044))) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 116561923440716) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9729fb4c55d45ed31f9b0bf9875aa4ed30c9d0fb44eda63bb21d2319b4c772c46d317f30fcd4f5a63c4e2d699920878a26ad31e290ebd823ec17b6093b0f138339c18ba3669844e830ca4cd317490b0a8314c2ef608470a9387d9c7c521e29062e85da4153a1f551fd4c32cc18652fa98f2185cca6f5317490629856ec2f760bdb0b1d875ec16ce1d270f14830cc153a0c5c98d4c55d42bb2176b050585f2a6d5317490b0a8314c505216bf04af898a4187608470a9387d9c7c520c5d040e826a43eaa37298f39830ca4e5317490b0a8314c153a1769061987d5416ce252985ed85e1a72530c3b0a934a4a62c2a15f90497484a6153a0c329f14c549c3ece2e01052e498a63cba1f2704b387cf444530b930f7e87e4a58530b49050a82e5418d21d889414c58542de616be9014c275c163a1d8d062e4df2617aa3c3093e4c200414620c31060887e442ca2204904a7887224b930a1504298c30473221d2290e4c952476923f490bdb8ea424d931df30495821e2559316b90b3e832e245930b1b0bf982b6a599337090b0a4d3262c2a1755170085e7461930b671064c2f6c3c4d3f498b2e8214c3de63d4918484ed262cba08530f258c4447a9309f30ec182e0c6d0125498b2e823dc3aba08dd04008b1242b021ef30af9827cc3be6086b0b35828d478612c49840082d046a221e7504a58e5041169204984008597465121e01048082d046a221e750f258252c2a961d4b04f9877cc2fe60a0b05cd859ac16361edb1860822d411ba3f909944cd024461217b71d844b2263cba0bbd063e87e4a711316e5043c4a22661823f909844c597417ba08b51ca08746a6e130909040a87da2761308011a0082d22661317f305f948c2616920a150429824dc3d9e0bcf0fe48792c3a9609f305058242c17361edb18608574c16e61d230aa182a4268130b4904648f7c4129e0801050a856043de609f304e582e6c3a461e230f4a898c27be308010b2e8214c3b06094f0ac08fbc43aba30909f78c20042cba08530ac087bcc2be6309104f9877cc11ba165305a582a6c2cd629b09878c2d24142a165d04298322c1516168b04c5827cc3be617f3050587bcc3c961fcb0f15829ac3ed60ceb0f0d8546c11b6174b0b158586c2d361dcb040d8316c618223511da88777411a608f70eae823742ca62fd10fe487ba47d620915058a8548c3b7231b10aec4a6c648623c3098d8c20042f4226409f58c20043ffe2c310ac0879841a2238b10bea879d42a3a08b5067a8d50271630a1514988fcc42f4a1d429f98ce8c44e621e749b98c339c186527318fff857b43e521fb11a988548c138608b49a98c28543ffe177304564a4c6142a1d230f118325413863a311e18498c6177215d89d18c20043ffe1f410af687ca2786308b50f3a4b0c63f2217a11528490c6142a0a4d06268750c2e2217a50f944bf4610020b49050a87d2415ca0c511ae8828042f4235509ae8c2004142a15810f308cb4413861e230a91829e43d2a0bd9051c8776265a30801050a822d43cea0b4104608776413b21e950b8a8748c2a461d430adc8940276a308010b2e882847f212351840082a0410ae3f909aa8c200416920a15042987f2415ca0c511f48856047f2208d31528c91443a46165904ec87ee414720bd89228c28543d2a28518b2c8576260a30bdb0eed829027f23165d04298ce441706299112608574a67230a150b2e8214c3c4615230ec18e64616e615d294c8c597410a60b8310084fa461002165d050c858643f713a91840082d24142a35110ac087e442f420c3112d087ba43f913091850a8597410a61ef305f98302c13e617f3050582e6c15b61f1b1a084d44616921e6118d0896843f913111850a8597410a61e4b0aa58752c13e617f3050582e6c16361edb1a08cc3042ba60b7312608548c40230ac305ee4ff861002165d04b5855ac3ad6176b04f9877cc2fe60a0b0f798792c2a3608db068585a6c2d161f9b0be58c3045d4216010f00824043cc231a112d08b68454c235610e918548c2d7a2b6097b0c2d242b3e0a7f0fe44ed86193a1e2895b0c28543bb209d90b4a82ee4186135618400828543d2a1d9518b0c28c43a821dd89f30c2c7418b92e618ba4858543bd20be90f144a98616920a150b2e8214c50c21fc9063f8254c6f412861850a8597410a6099f0aa98de8617ba0ac30f118548c3b2a0a3105888750a5b430b491c108214a4b430a15057483144186131a1850a87ba41a220a309750c2004142a165d1ae08e2843d021d77047b88b0417ba0b7316e04e2861002165d1a908828618320a190fb0827626e430a7b0f3d82f6c18760b670a938f4865c020c5c9690c758c3e793521840082d24142a165d04298c0842b021f910bd0830c415d21ee90eca8748c2a461583056182f7470430cd3056987f226043080105a4828542cba0a110b088765c10ae083105ee876545b830ac30a914d7061692165d0429855743aba175d126088b0455820bc90be48574a5583080117a08560245830b490429857243b9215d29260c285416e61e430e914c306142a1d730f618548a5e830a150fc885e843fa20c310f74876543a46094305484d5061386165105fa4e5063be6166a94a0c55243a920b091f20c33c414812e418f3087f543ae926418f308560274831df30bcd4a90617b208789920c2f6c3af5224185ee856043e360a0b06054910613e6155b04c94a10615520a5c9820c290440830b090aa44fe063ece2e0111c04de061802083b0f3d829041a12154891c0c2eec2ef615271ac0c22c43e621749062e8297416d21ea90f144ba0617b61dda9b40c2e6c3c452681850a8209416061dd89940c2854174a16c505ca4b2061802083b0f3d855243a920d091040c23c414813f01850a823e43f713701850a85b943d8616789580c28542a861fa50f9c4f4062ef61f311a80c23443c512501850a833e42a7129018ab682a7c14fe097f1700c585460020c529300c3004107609070f83829043ff208f10b424d0062b021fc905f985fcc2a953001847982bcc1865) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x344499dac96d413e63db58ac58556c7f0a159292dac214c14d608db18c28574c2b261e430ead82d6c2eb61df30bf98202c3b16161b04ed87e6c16d634851622882d6142a1fff0eb8877b4174a17329d9acccd468ca3784999ac214c3d86299111648574a6a6b1e2b0a8d8a64414f1293584f98a952626b09f305cd484d62ab61f5b04f98282c3c96164b1fea4a8d610020b490f4082ac42d6215c90ee4875dc11ee22a4981ace6e460f23fd59edc831225fab08010fa082d04189221e905184cf562cba1ebd055e8b7562b263de90e914975610020b49050a8214c5d3236190eba821a42c22096b0ab5875ac16d609f30ef985fcc101615ab068585a2c2f561f9b052585d6c146215230e9183124132615290f59855041522093905ca87c94108a17b904f24b95613260afd0aad827cc19352a5584e58576264ab0a4b112ac202c17961dd8962ac77643b9617cb0bf98282c3f36176b104a4fe561876082697cac5d4414813795841d829024f2b09f304e54ee563fe20c1295cac2004142a0b390e9c85504112a0c4892cac20042cba17350e9082f741092151b1b4ac27cc3f1526958ba087762752b167105388598a652b155b05ad85d6c13e617f30405829ac512b1f9b05b58825612ea3485045a4bc5613961dd89b8ac788410f127158b2e82f7453220cfd043c48c56142a16e50f618588c1736085b04f98202c3c961fab1edc82e526c2b08530fe5830ac13e6080b05cd85b6c6eb12c15850a8214c12661fa5140ac564c17b2155b04f987f2a5fcb1e290faa894a43af53be58bd18574a57cb1d290fe44cf9610a61e4b0ea5827cc14160b9b0aad87b6c2c4615930f61824cc2ba536e5861d820ea4dcb34e50ba44eb963b7215d89572cb8043ea932e58bb58282c2f961dd89672c304c132534e58ebd85bec3c5228e5864e823443ed120e5859c831927ecb0a150e8a833a47b72094b0ef987c2c125609511f804b5961a16174b0b1587ca43a72089098b2c2d24142a0ae50f0a87f24165217329d32c2b0c68ca155b04f9878ac3cb20c789a32c597410a609930ac9823f413c60c790f15824ac13e61df31e928336c797123a5842987bcc17e609f30bf98556c7a4a0adb155c486962cba08530b91823dc2b2621d90aad8ca9613e61ef29152ce1e43f113ca58b2e8dc943afa09930aad87d6c13e60a0b0f258592c764937259cdc8c1e4764b3db904244ac9618d20b949992c560417e21fc89e92c59741736155b0b118e4963afa09929492c597410a622250b11875f4118609931d12c574c2ab6322584f98236a444b085305cd87e6c13e617f3046d82d6c2ba609e304c94ff1610d20a7897e2c214c3de60bf304f985fcc1736155b056d8588c6b8b09930f598574a738b0b49050a8792c14d63db90fe4831a4172a17ab0bf9875ac6cf122c5840082d24142a165d042982f742a360b1b0f8d827cc2fe60a0b0fc5876ac10d6096b052d8556c2a960c0b0ac98f6e443b2084906248c9e43f920c6905f882e542b0209330f02859c42cc52c4585ea8d116116a09749222c28542dca1ec31bc24c1162cba3f5904294fe163f4608630eb84de162cba0a790f15824ac13e61df305cd8556c3a3616231cc2c564c530b0cbd05ee4c6162cba0853065e8768c2ba62685850a85b943d861623053c82e6c13e61e2a9a42c270c191a15229c42c20041692165d1edc8876410920c491ffc827cc14d6151b046d82f744c0a1d5b05ad85d6c3be617f304058276c2f560b6b14bc498161002165d04298564c197a1ebd0ed18574c3d8616230fcd85fcc3ad62c389ffcc200416920a15042987aac3b56096b05cd8296c2ab625390ac987d2415ca0bf105ca856043c0a09330b3887d0418ca16630eba825d412860c8d045a8588c2cd61ec30ef98336c2ba52f798b2e8214c3c96154b0ea5827cc2fe60a0b05cd8556c16361edb186c4a5e66e721fc905f8856043e8236798eba825d4191a08b4953cc58e417b13279840087ec418e21581051a8748412e93879965c82b0c60f308530fc58312c2c9609f30bf98282c11b61f9b0fad8eae27b730b49050a85ba419d21fc89cdcc214c3c961d4b04f98282c1736155b0f6d8eae62c462ab984c98564c13c63cb98b198574a5973165d0fc58afa42cba164b1dac8282c197a1f5b0ac94dce616920a150429874a416520b950b728574c3b462fa8929cc20042cba1f8b0ed5821ac12d6155b0ac98e0e42fe61e6b058d82f743d7a2c398eba825d4191a2d989c1cc200416920a1504298552c15b61fc90b74831243a521fb1063882e542b0216e50e908574c12ea1da3051a48766100208610ab0856026db3165d042987bcc17e60c0b04f985fcc14160b9b0aad82b6c3e3630d98ac982f747eb30cbd0ed18dd662c461ec30ae94ed662cba08530fc58312c2c9609f30bf98282c2a3608db0fcd87d6c17ba16230ac987b0c74b31da30ae94a96616920a150b2e87e2c2ab608490ac985ba43f461fc905ee8552c5f3317f3058d4de66189617f30bd54ee6613e617f30a8d8236c3f36288896ccc7484116935998f2e829f4663139998b8182c0c127d319984008768414c21580974cc285413d2168d0bb0821243aea229985258202c16d52c998aef82dfc14ae0bff04178217c2bfe1ef7049f828dc5832086e9d8cc2f743f461592998cc79f415652319910c828527a3309f30f79856026a331f990bcc82d9272330a0b04c54a4663b6a0a2c988cc200417e61dcb170cca1442b0136198b4685d844bd22ee90eba4c86615f20a14910cc23e42df21756960cc5a34483134198b8189066622230911d488c0661916098b04f98282c2a3608db062d8a22257d30bdd19f4c27cc2a3523e98b118f7a646d20b5a96f4c2e8c2b2535e985ea82f724bd30a1504f485d842d1a0c3090f4cdba418953ee999748272a5dd31d6b1b74c5fcc2d1526e991748756a75d309f30aad4aba62ab632e984f9832aa45d31df30bf54f3a62fe62ce98ee58576269d31d27052e493a6154215489c74c30ec3cf528e98f2e87bf42dfa) (ReplayFast.packedGroup 6 0x9c314c88235419aa09750f464c38e113a0c5c9071c5d242c2a0c530ef282f9476c71e290619823ec12760ce69eb1c2f6c16cd2d6384008597414321619050b87c047eca3db904e189b241295266384008597468c609010f8085d7415ba3d3c9a31c597410a62b2316518c68c4a460b830bc1855743eba1623160182e6c3f3609f30bf98312c10920c490fd88f5f26347080105a4858443c221d970b0082c0460ba3d3d056188fa468c92ca3840082d242cba08530ec18948c2c221e110b0082c0460ba3a651e9e4ac8e1002165d06808220416ba0cdd1bee4948e1002387904248312473861fb1182e8b00c158623a50ac0854843a421621172a8278c5b863fc304f9878ac77860c789fe1c214c2ab615930b1988972778708530fe58236c17b23dc38aa18574a5b8716230fcd85fcc623139c384008285410a62c8319218dd0c547a23150ae98f9f43b46283d0aa085d044efa1fcb0a8d82f6453221f390b118bd0e7482162a9ba1c20041692165d160a8cf94524a2fc51b0a87f2466da0bd90bf88560418721f4113d68ccd417ba1623189a8546a6487085314268de0c3a661639153c87f2c13e61eab0aad831943c0a15929bc1c2d24142a165d04298a8f47e0609f30f2587f2c3c56151b0aed87f2417b20bdd14c882b9410d20a690aa1859e42ba608fd0bd94b20e77fa2303151e8fc0c13e63d7d0f218d00a7e070a150429876ac2ab60b950ac985b947971230384008597410a61d331a01827cc14b6155b0ac987814197a1663199a859c4580623a51a328f00e2c4215809601ce1f471b9340385a48597410a61e4b046d8f5f43f9215d304ae821a448893bfd840082d242cba24fd19f287f2417e208690bf889a1455fa09f30f798f5f42b02095d0fa08b9b255fb08530aad8f4941326159304998a6b249fb0a1504298a8f4462a15d31f3e8768c7afa277d84f9876ac7a4a0b9505728be327afb0b49050a8792c3c56151b0fe48a64415ca3fc49f3ec28542b26155b0ead82d6c13e61df30bf98792c13b617ab18b282e5270fb08010b2e8214c3e02088110de8760c17060b530b1182e6c3f3609f30bf98796c18960b5b04248ee54132521bd84008597417ba38790a8d8746c109209f30ef9854843fe216210aad824ac12b637011672482f610a615930aad8756c13e61df3046d8276c2e6615d29e9ec253c6fb92d3d9c9e858526a7b32550624494f664aa08489c9ec2c1c2e0e0bdb0fed875ec16ce1f8717308ab92747b0ab306194a8f616920a15046d87b6c13e60a0b0ed58752c42b9283d842982e8c126617a311ae875c26fbb080105a48597410a624dd0b40858443c221d97066482f7470f224450a8d82c6c189209f30bf98562c2ab60adb0ac98574c174617a30eb8493763cbe38dd84008597410a615810f798db6413e61d8305c182e6c2c45335d85cc8776246bb0b49050a8562c3b1609f30ef98792c1756215d8fe482b9417292e5d850a8214c16660ba50f26875c264bb3ae505ca489763f160a5b0624831c410e216629c2ec20047e921580982ec597412ba155d0eae82d742eba2a350e9f8b2e46db20849062489fb44e3a080105a482c043fe2336d0e948a2742b26155b0ead82d6c13e61df30bf98236c13b617ab1b9c4a2762cba1da3065e892b4462a29ad04c949c7610020b490ac08c5346d5a16110f08833242ba224451d0e8218c3f4631850eb88236c13e6158a9d0ec214c3ffe15930aad82d6c13e617f30a8d8236c3dd61f9b1fc88574c3c86216c9bf6c5fe43e8927ed840082d242cba08530fff87af4157a33d50ac98556c3ab60b5b04f9877cc2fe608db0ec58586c13b6168b0bd587bac3f3637390b118270c3d8615d319b685604142216110be887a3417aa20b499b6c200416020bf117c64b5b63bb6083b05ed830ec3c4e1f671e90485b62c4609c30f464b9b610020b490b2e8214c59720849062487ec42e822f8d043485fc44f5a0cbd0f218a1345f5b159312228e8924f5b3aad0ed1892b4132629ad0f618588c3f3625ad8bf98e6b63b961dd894d6c214c2ba60c13066d8bab63be6095a9b56ca7343a7e34ac9d56c20042b262f2d0fad85d0414162ff49a56cacb413ad24ad8aad82d6c13e617f3046d87e6c60892f2d8ac9876f43ab61df3044d4acb610020b49050a8214c13d2222d0b9287c94172a1dab0bd5827cc2fe61ef306258772c2b0226950624488b610020b49165c8db6410920c490ac0855043f622f8d043485f441916168b04c5827cc2fe60a0b046d82d6c18b630450ac94a73610020b49050a828442c221e1105e485f2417ce09e90be88322c2d1609f30bf98236c16b631850ac94833614160c5a9fa6c26343bbd2f4d8fff87efc131a17de9da6ce46418b52b4d8fff87efc171a17de9ea6c7ffc3b1a158d041f495363ffe089705c68565a629b0b491bfa89934179217c915ba499364f1a224d0400880342b01224d840085d047f1a0a6b162a491363ff209849c26cfe541259284d8b2e832f4128628149fc6c27cc5e292f8d85a48bde43f91278d840082d24142a200d0ac08a6343d9209c906748b2e41891298d994a8597410a615930ed1832f4137a310d0b4688c343f160c4b04f985fcc11b61f9b0b1187b0c5e1a1d3f0ae94bc36169208530b9287c94194a0ac919fa48c36142a0c490fc487454112a16e90e9f8f832621b1d751086cbda43a453e0d85a48214c541a0ca517bc8e212541b08531a06827cc738a1f5319fa4d0362c16090b051583304572a0c909006c7bcc6f6a15f297fac592c189137f586468d2145ed21d7495fac2ed4125933f58400859743de6170b0f15829ac3cb6158117ba8264c2b260cbd04de8a3d47eea1f890425877cc3c160d0b0b15833043a720c90947ac7ee410f209c304a84fdd6188a0c1297bac2d6c2eb617f304058a25256eb080105a4828546db22f79165c8e2142c221e110b0082c041992244519da831243a2a378504e18fed4630a15930aad85d6c13e6080b053582dac68893fb5846d8336c6f6b09f30ef9825ac2cd6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ddb041d8b5b417b60c3b0b3387d9c5ee63e28915dca4ec10013cbb949a832aa597708010b2e825642ab215810f798302c13e60a0b04e587c6c55d6259a959dc58545a760b570f7c85d5a5a77161504fc857e4145d393b84fc87aba527731190aec8d36c2fe609cb0a95827cc3de61d2b06558796c2b021df90b10859146e021679056185f8a407708010ac0857cc3be61f0b04958a3d257b70cab0555827cc3be609cb0e8d8abac2bb139db8400828543fe217f10ac08ec243de616e91a8d4eb6e3de60bf304f985fcc3f16154b1d924d36e2bb227950e95832ac3bf20a44906dc78a42e3a24b297adc5a243c89375b8b0a820dc13f21fae95adc58542fae09f905d74f56e10021d1b0b8d87c6c3be6080b050582aac2e560c0b194d4d96e48360800932dc200416920a150b0a8597418320a190b0c878643e0215570b6c827e41396098f04f987d942e161e2b065587ee451ea086905224d66e7dd2164492cdcd06c3bb1399b84008285414b21f650aec8272c13e61ef30e95832ac653715810efc87fc414892c9b84008f46c623215d90bf98272c2a9609f31edc87bcc10921ff10ac04ac6e2b0209590aec48c6e135a0a5c9e8dc7e2c67d227ea9a8dc27cc18e235d29c8dc27cc2e2238ca988dc54a41521211b8590856027c371e5d05368297418ba2f73150dc7c0c11061f3c910dc2d8c3e793c1b8f36823c43a91341b864c82f7248371ef314998560250371e4b0aa5827cc2fe609cb05f98b7aa4fd71f8b0525827cc10161ef305e58b7ae2bb235eb8400859743cb2285105ee890cc2b013eeb868987cf25dd7094d0ea6878cc17d93aeb84a182f7255d7165d05018a62a45d708010b2e87e8412c215811c2e8302c140609031fb5c282c5ed71f1b05ee4ddae14161f1a93b5c214c2a360b1b04f985fcc17360adb18608f70c4b91396b94288776462d708990ac0485ae2cba08530ec182e0c1245266b8b3885f545de52a6b85e589bcc1091226b8fc58cfa450552c6b85f682d3268d7080105a4828542cba09e91955827cc1916158b0fc5825ac173625e90518875d42aea092105a08ec2410d20a5105c4821243ae21e9505ea8548c16fa30889955c2d242cba1ef30f258546c11b61fc91ff9894ac2d16098b15e585fcc14161d6b062d875d42aea15231695c2af416fa0bdc9295c2004169225e9051885e4410d2158105a0855043aea229905c44c8ae2faa15809115ced247e921e231da68ea424857241914e58a0ae2cba1e03060182f727f9717910fe44bf2e10ee169704d7890642bad2bcb86458262c13e60a0b046d8316c5d1525cb84f98792a73970a5106184a72e2a360b1b0f8d827cc2fe60a0b06458552c18163a909965c549c4b1522cb861985c743f392ccb8ee58dba4146124cb998482b6a71970c8b05184a32e626a1e4a9865c2f6c3c4e258a9fa5c79742fba0c3d05b18f52c17261e131b458b92a7a970c010b338799c17b61fdb0eed85c1c148216f110c54b92e18021e5d062987e4c5912087d17c5829042de21585058387c1c17b60c3b05b387b9c74792f8b86298776c10760bdb061d82b9c3ece3a3c9ec5c7fb4133a358b8fc6830b24b170b1d0fce4e62e7ac61e4694c5c240c17b9318b85208862e3f3215849f45c2fc410912e8b9ff98748a6d171e5d06298207418660b670fb382f6c18760b070b3387c9c3e7a0b6316854822e16ce0c329f85c79b414da160e9b85c7d9c1866152718714ac2e17e615809985c78ac11b637010ae94b42e180217490f2e8314c103a0aa90ac287e6410fa0a410ec9820ec3c260c3b0fb3830ca78170c010f2e82464163216849c05c5d243c520b690ec882cc27fe70a150429875cc732127f3846d82b6c13e617f304e58c46411321dd89af9c2f6c118e090c9cf9c2fc42b0129f385c987514130921f38ba48d5a418a52ef38eba88a64189126f384058292a75e70b350ac04abce3c521f510f9848bce69a617ba9e79cfe042eea0c3b0aa3493ce474a38dc9c79c25843f4238dd11d2856027ee7171d06194bdce18a61f930bc987ccc56e70c7306194cdce3e521fc891b9c752471d23f8096b9c30042e921ddb0ebd8a5ce148216910f14485ce2ea21f309f39c33642f6a09a09b39c5d242ef609fb13b4878a264e70c010ba485854116215bb0edd85eec17b61fdb0b1d8776c3af616fb05b382bec188e1d2705208b80453661e290ef28782451c929b38ba48585418a60b711959826a4103a1f5505f2830ca656716150629856a410ba1d651b34492ce103a0c329c59c2d24142a1ee9057487f227e67171f0eef8275c2d1a3a909d99c29ec17b608869999c5d243bb6083b05ed830ec2b763d009c99cdc842a91293384008597410a61e2b0a8d82f74532217831b8a829e26467165d04298760c170616229a19c33d42fe924338f4c87762706717f30ee54a0ce1002084906248ee5449a52fd38ba4820ec5ada0c3b064e85dec7c523dd38ff6878a25ba73f690e914d74e3f160c4892e9c7eb43c6a177494e9c7ab4196a092d0be387f1c17b61fdb0f1385d9c7a4132d385208776c17b60b3b0bf04d34e2c761d269269cea542b0138d3858e87ab4196a384d1fc04fd4e10020b49050a8597410a6266304f487454112a16e906748b58c782616810508858443c221d970b0082c0470f23f931a2982574197a1e4317d64d14e10a6353504f98556c2b2616331d9a4fe4e4d0a31931a9a827cc199609cb051582e6c2ab617390b118564c666a17a319ae4c64e2cba085304ae8de141386211304f982e2c3c5608db0fdc8574c630a1593105e8756c16b61df30bf98762c2c3609db0f7587e6c3a462513052c828225a270a5d1864830ca4a271f89188985934416931138fff8884a4227165d0fff85bac1736155b0e918564c3d7a221398a687a327827165d1edc8792c2a961d4b04f985fcc1416096b0b7582e6c2ab60b1b0f6d8264c2b2635e30aae8c1126bc7165d04298eb8c3b0616330ae98278c3cbe0bdc9b71c31744dc71f1d0f144eb8e1002165d0fff8588c3a46) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f305058556c16561edb0ac98264c17f226cf8bd18bada759f2e670f8e8b5b2659f23811b728c7da799f1f4106244b33e3f621f290f2083122719f165d04298552c3a9617f3050582c6c3db63b4f9d2c82f72569f080105a4859741326155b0ead87d6c13e61df3050587bcc3c96151b064d822ac2c960d0504828218c10e20a7105ee87f242b0208c305f882bf41442084897c7c59742b26099304318278c17b9338f850a833942bc6244114db4d63e10020b490ed18790c2b262f2d105e8756c13da0b290ef9884d418d621d904a0820d2591f08630ef182f72491f081d05594e23e2bc609929447c2d243c960cab112387f225e1f161506298211c3ece33770faa4cc3e120e0a870bfc85d125a1f0c33040a87d524a1f2d690bc34e43e10a61e4b0ea5827cc14160b9b0aad87b6c6b8a15229507cb5dc10a5320f8429874cc12662dd49607c214c2b660bb304c98f7a42a45300f9c0b83172401f08530f158236c63ad37f7846d8574a4fef08db1dfbcc4d42a452bf78e918bd0c3a7123f785a48556c426a09f304388c1ea73ef09f30645830c263ef0c010f988ab9c16a20a409b7bc318c3ce222369d7bc2e54132615b304f248bde12e60c329e7bc285410a62ca70f6c8272c2b9609f30ef9878ac11b6162b10eb8574c3f4a378699bbc5594186523778bf287b446ce52d7785cd8556c3a4616330ac94a5de3ece317792598f8a242ef17490b0a8776c10760bdb061d85e1c7c52227784d487d5278ef085304e58772c179609f30bf98202c11b61f9b0bad8548c3a46159304c987acc797123b78bc38211c17b60c3b0eed879ec516d29b78429832ac11b61645175bc578c2ba536b78ba48585418a609a90eb288b2a456f0c3b0bbd4f2de142a17b10bb88763c2f8a3236945bc30042a921d4905b88e8da5e6f0c010629856b45cce0a4105b88752465ce0a7b1b908207417b6171d10454c4de2e920bbb0bbd8abca5c6f17a31aeb8b0dc2b253a37858482902546f1df30ae54c8de18c622378ac985c14586f1d5b1a1bc77cc115524378bf9874cc506f17ab05ca4c0de180217490f98822c416a21f5114b94ef5e18021f31045882a842b820a4096ebc24243c5135d7850a85f142f460ba506824c75e2ba621d7850a87b0c71112ed78bdd8d34c14b926d7857a82c3275af0c010ec687cc4116217510b488290269af22f3062e4935e180215490ea485824410120d78bb48b55a7eaf0a15042985f143b4a159304c982e542f4615b30ae94b55e2e9216150629855a4102a1549053d879ec17b60c3b05b38549c54af0c330bf687e7244af0825050a4f15e10a616d30f698765c3aee32330edf87e6c632e17f30f3085f54772f1d6b0eba4ae5e113e2fca99cbc75f417b9239784008556c16b6175b04f985fcc1016331698cbc200417361f9b062d827cc2fe60a0b0f798792c3ad6098b1a8b4b25e2ba622c905ee4925e10fa1f3c9c4bc214c17361f9b04f985fcc11b60b5b16f48574a762f1e2106184ac5e71660c30998bc7bcc3c96168b05b58d45e2b0231b11c598a45e2aea092106184845e2ab63b9905ad4b85e3a5a2fca9b0bc5d242c2a2669061d879ec2a921d690ab4831743eaa38178593824ec148d30178412828543b8a0cee97f3c24242a9137e79df387cf24fcf1d69062e4ef9e3cba177504fe823d247cf3ce706004f79e2eb6159296f3c7b0c14f135e78ba48776c10760bdb061d829ec3c4e177b0ea48aeec14b93ae78b3e82d0a55cf1e9104584cb9e3a9238e91f144f39e2b820bc1065c4d39e2c2a0c530ebd82dec17b61fdb0bc38789c170e1f55062e879cc182933678ba48776c10760bdb061d856ec2ef608b104c8878a242cf16590f2c8e19a5ccf17490629820ec5ada0c3b0b8e85dec3ece3e291259878a248cf38f304004e19e1002165d0ac08c4643de615f3060585fcc13e61df3050587e6c15b609cb0aad8256c3e36268105ee85af4608a16230b4987b0c18253aa78eb08318449e622a784008758470f52ca78b0a8555c2bf2168e9c53c264c2ab609f30e95832ac3bf216449b93c28542cba08530b9187c8c17fe0c1f0bb982c0c104a1f65052c85a4c55d2207a9f13caf6c14892e2785a48285410a61725042f85dcc17292227840082e842cc215809a13cddac55d52427853d879ec2af60bdb061d824ec2e4e0b670a938759c7c352bc78400828542e06377b1863828c4186217111663827cc139615d904ac856044f0e15f30bf8823943be60aab0f224b31e10020b490f798792c518f3fcb0ac04c31e10020c8b0b45827cc2fe61ef30ee58ac6a568f165d157587764579615230aec8951e2d7a39478bbe82f72528f1e470aa38751c17b60c3b0b1d85c9c16ce15270ab38f86a448f0a150bf882394148934478b81879d2488f1e4b0aa5827cc2fe609cb058d8abac3bb137878aa1874e24f0f08010ac08ec2472361ef291c3c75442a5217d096c3c2004169231a10a94856043fe21d8890c3caf6c710e09f304e58576410462aeb0e8d82c6c3be617f30495820ac548138878fe5878ac3a561e5b05ec877e410f21645056187b0c2fc53307856d8ffca460f0c8b0f45827cc101608db0fd58ffcc1729310785a48d01c14293e0785a48285412160c8b0ed585f44172a172905484f01e2be61df30f654d01e2e52152905ca8de643b1130078ae18790c2c453ffb8494878a25ff7165d0f7982fcc181609f30bf98282c13960b9b056d87c6c3bb23ff318fdc2f742d7a1d229f7dc20042cba08530f6e8760c17061e2305cd87e6c18b609f30bf98282c3de61dcb04c58fdee62c2158097bdc2e0c3c45377b844c82c4459961dd895bdc79743c7621bb049d8220c3e0608a70f9e4e5ee2e061dde94bdc330c3d19317b8400828542cba15dd042b823dc183e375b0ac087d9414b215f3103d877cc1555387b86308560250f73cbb103d4c1ee3c961fc8903dc597410a61f230651859124f7708590b424eeee4cb633ba95ddc2aa43c5133bb850a8597410a61f65052c88aec2bb21f2306518d66a4377) (ReplayFast.packedGroup 6 0x1615044a9f384930208b7051285cdaf9c30bf91edc83414b6414ce18ec2971842ab20a150b2e82f74117a0af9040082d24142a085313408256414b208e105b08568412c215810508878442c2e1f1706648545c112e0be712a694984f4c20a5306729b984172a5e61048b83194100a0b250b4387a1c17b60c3b0eed82eec63ed5e6184a182ce2dcc30a15044a856243d121f050efc87912f4c308530ae98790c2c4616f50ae1549863cba08530af192e842ba55c61840082d24142a165d0f2e8214c156216b10f58854dc136e1f890bc4856843a2a09e90f228595c2ab208e10af182f743b6e15d3045e82e3497431ead0f2188e045e5a0c3b0eea8551c3e4e37e6a6d0cc8642f6e49a0aad0c7e2c2c9609f3050592e043eb6388ea4d0c200497826ea1191990e043f360c2112d65ba86100273212d909fc84a5423db90aa58911c2fe60c2104b08ac2aa54308012e50830842a42253cae50c2004d14209f304e589a0412c224670ac08f01c2eb168a1840087bcc2d9615810bac8258468c57f2184008597411fa23a50eac8264c2b02175b04b088952b6431615058b828943a2d73218400859743cba0c630bd18218caa0226810ad08308412c208e105b0950842afa177d111288e942a46158104468585c3e2e0be70b4b8225c3f5a2381061d8551c3e4e1f3d0b1a832d42ee96221850a82e542f6615a50b0e8245c7bfe0c5caa10c200416920a150b2e8214c17ba1d1b058d87c6c3be617f3050587b2c15b60c0b0bac8574c2b0233350b72858443c223784a5e0c256414b2155921c0937042f4608633f80946029b83080105a482854f6821d15044a827a42dd20ce93d60827cc1396268104b08ec2414221e110b0b87c5c2a2e5cc105f35eb063a560cab25c0877e42bc609930f2285d6c3d122254ae60c5d2418a609cb051589a042a7215a104708245c112e254d0f568cb3c2b7617bb05ed858ec3af60b670e9395d0618ba0a5d23a0c7c7441b57b41840082d24142a165d04299b10414221e110b00833248282099306228578c3f0a4b8104f987e2c3b56178905ca8f6d412662c96a0a0c28542cba08530aad8756c16b609f30ef985fcc2a364b810b15826ac2f560bdd052983394172a0cbd10725b1061002484104c98556c2eb609f3040587bcc17967980a420c2004142a085306228578c3f0a4b8104f987e2c3b56084905ca825841266158112658574a9703165d04298546c11b63b4ea1c0c20043b2e323305cd87e6c13e617f30f798772cf303158104b089a02d30315e31c67526061002448105a45460610020b49050a8597410a62dff0ae9833942bc609930aad8756c16b609f30ef985fcc3c96151b0b1585a6c2f560bdd149290204172a58812240c2ac43d620904ac40c200416923db90508878442a721d42a040c96fc14297f01842987cac115609f30ef98546c11b61d5b1d6f5ec0610020b49050a97004130216b10f58875dcf4020af928809c80448be550184298272c179609f304058546c11b6175b1d6f544065c6e2c6f0f6c8272c3b9609f30bf9832ac2a361f9b1f5782512f40315930bad8202c1796245eb900cb1bc3db2338f04e58c89445815c0184008285410a6377f0b408765c6dfe0af90f6c8272c3b960bcb04f985fcc1016151b046d87e6c2eb6159304c98fabc5d6d23ff8afa8570a7bff22f319674b7fe2cba08db056d827cc2fe6155b058d8564c591e09929b7fc285410a62c6f057c87b6413960bcb04f98202c3a56151b046d85d6c17f22f8f171b8574a6eff0a1511bf82be43db23369191948dfe16920a150b2e8214c573e2c5f1cdf82d7415f21ed904e58572c3b960bcb04f9877cc2fe6080b0f25874ac11b6169b0bd587e6c2eb63db905fc8264c7eae2e370fe48574c3dca1eb305ca8588c4b7f15a50ea14e6fe10a634bf1edc8792c2a961d4b19e7827cc2fe60a0b171b8556c16361edb1d6f4d2fe10020b49050a8214c3ffe33df0ac98556c3ab60b5b0fad827cc3be617f3050587bcc3c961f4b0e958236c11561eeb0fcd8592c17f22e370682888dc2ba61f150f0a8769414e21fc90ac082fc41092319910ec820843cd21db30f0e87a342a4533df842985e8c10c62adf05fc874ac1656172b04f985fcc1016155b056d85c6c75bf2f8f0ae94ab7e16920a150b2e8214c62be09930aad87d6c13e60a0b0f258546c11b615db0b2582f742ba608c315a7878543b4a1e050bd987f2414d2178898afc59744cbe09e305ee8e97c2a35265f9a2f8214a74bf09f304e58917a64bf1e29112fc317441921d7a962fce17c48bd345f9d378574a48bf3c6f050a4e17e10a609cb05e5827cc101608db0bad8564c4d9e099295cfcaabc58de1e5f050a8c07c2b26155b0ead82d6c3eb609f30ef985fcc14161ef30f25832ac2a3608db144785d2c3dd61f9b0b258f6e45e3e1e1504328a6da5e3f165d04298f47c3bc615e305ee8d63c2ba53d1f8400828542cba08530fff8e29c128a1515067287fc42ba615811ac787ec44cde0bdd0624854cc633221d90b118a5ec3a45301f84008285410a63cef04c98e29c2ab61d5b0fad878543a2a0ce504f9877cc14161ef306558236c511e174b0b25825142ba61ff10f19899bc2b013cef85a4828542cba08530ef18578c719e3db91d378574c12661e330ed182f742a361d1b04f9877cc3f160b4b04e582aac448e1fc913378f56c2a2a1ed89337cb33c10013a6f850a8236c13e609cb1e37c2be43db12c6f850a8597410a6242f057c87b6413961dcb05e5827cc2fe6080b0a8d8236c3f36175b0ac98264c7d5e15d314d7c7acc13c629850b114fabe2cba08530b198768c672e16229557c28542cba08530efc874ac1656172b04f985fcc10161dab05cd8556c2a960adb0b8d8564c13263db917178574c2bc61eb304f1890bc17ba0cbd057c8588a5c5f0a150b2e8214c126616330ed18c0bc485e0bdd057c8f492485f16150f77828943cdd302f850a82e1415f20b9497e7c2ab43d5a0bde93e7c314c16ce09e7117b4cf3e10a61e4b0aa58752c13e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f305cd8cc1c3a4562c98ec69b14418b97cc98f799762417e56cc99153855d29993080116e98c4342e6a322aa264c200416920a150b2e8214c3ffe17730e918b74c621a0b9b0bcd87e6c13e61df30bf987bcc2e160b8b0f2587d2c3f961e2b0f0d8546c3cb61d8b0ba5858ac2c36165b05ad9092417ba15bd0f5e87f5467aa0a930ac085a54122a1715061285f142b8a1d210590824842ae267f10609857b4f72209b30bec9dfc284930801050a859742e6a1f7d0ac08264ccf220b410fa0823042d2a09150b8a830942b8a1f3905ec96422bf13165d0f2182af4197a1d753c04926228f130a53150785714b4116b89850a8214c2ba677510f5985f142cc60a92aec4c27cc2fe60b9b056d97a22ab131df30bf98596c16b60a9333c89bfc29313096b0eb5827cc2fe608db0fcd97a267fe61522b744c7634d8a24450bb44c79042b015689850a85dccd51223a5115356a26444a5dd0b544c597410a6530927848294c99127c8985ee9dd4477ee151aa644c20042cba33d53784832f42b26155b0bad9aec413e6080b053582dac2cea0a21045a5bc265f8a22a6a784c597410a615d31507827cc2a364b8105ee8564c7bd224c0a984c597411b60adb04f985fcc1736155b058d8e6143a4565098bf68962a8a1323811c7485522b2130b490b2e8214c3ffe095d0e9a87df44e2a0c090549855442cc61e33052987ca4123a57f0ad04c597410a6740905ee8746c16361df30bf98256c15b60c132ff85d0262cba1e43065e8a6b4152578098429825ac16d609f304058236c2eb615d30f5982a4abfe33cb905495bfc62c661662a7f8c7f14142977f196b295fc63cd21fc8b3f8c214c14a60c12bdf8c30042c2a1e5d0ea4829ec2cf61e7b05ed87f6c18761ddb0b93854ec130e0847052087cf43eaa35190be0527c63d660c12b8f8c28543f8a0a15041282a3afde3165d0eba8b4ac2ae94ef18400859743aea1575172082d0417ba0a3105be8262c419a1522b178c200416920a150b2e8214c13d2176137d88c65c3a46152338b890dc413e61ef30ad58546c11b632ab0ac087d24e6e20abd12ca82f742aea08c30eb58574c13ca2436b9b8c20046c321621174c50dc610020b49064587e2c12d67c710618828c4189215750b34824842a523b08b8b8c5974ace21d750aba82af416fa687104f9821ac1469567184b5875ac16d609f30bf98202c3de632ab0b458292c5b0e0a30be38c2d24142a090b064587e2c3b560a31062482e541272311ab438c20042cba1ef30a8d8560417ba1ff1055e8ba62df632fd50eba825ac3ad609f30bf98caac2d1631a0b5d8c556c16b609f30bf98546c11b61f9b2ed8d2ac42a456db18600875ec2ef60bdb061d829ec10762940acd8c30042a921f69053d82b4460a161b18600879743f860a410f9e85fe43d067ab1060a8336411897ab1846c826843af217fca558c597410a616c306618574c49820bdcae58c556417b96cb18ba499cc43c521d7b047d82f6c12761e27067382974c1620c5ca858cd7cc3c4d60b1ba188314a81631d250b5f5fcc62d420d0caf98c7974e6620c52a798c5d242cce633116b459cc61802083b0f3d855243a9216091f205ccc6154616a305c958cc62e9209670eb3830ec127615270abd831743ad21548a298c2e4c2f2617bd0b715a4c650821d48a498c2bd4121971318ba4858543cba153d0e9e877fc3e1e16f30f3688e041876083b0f3d855243a923bd72418856ec2f760bdb0b1d875ec3a4e27e70f145d0c62fda0acd0619831cc1725783184b4878a2b06317b50ee18343290631749045497e42a0630c010f988ab9c5f297fd185ed856ec77ad6fd18ba488dcc2a920ca91deb8314c2f7637a90b1d832cc69d173d18578831b446e563d18b0a824bc14ca156eaee8ddd442a456dd1850a85dcc712e1d22aae8cc05c142965d18f138ba0499a179d18b7182e4ab3a30b67067382f6c127615bb0f13823ec6b017ed18b2e8580c10060bdca768d5b842c6d76d185b387d9c19ce0bdb061d824ec2b76083b047d8c0daa5a31f190ea158b4610022135042488fdc14e239f2a668c789c3a4e0bdb0b1d875ec2f763036ac68c789c14b968d18bc68553291a3089d05e182c32a1a316150eb28923a81a30b490a9c87c1412e215290f885dd462cba085321a88574c11b60adb04f985fcc2ab60b1b19cb8264a86a3165d04298230c3d660bdd2dc88264aaaa322a70b4c877628aa30a990ac05e5463f960bd910075a546142a08530f158236c2ba61ec30b72829e2bca30b49050a8f6e4172a1f65057282fe43f92087105825a94614ba0c5d3928c5fb46cd1525184298546c11b63adebe28c564c586e0b04b628c749cb0a2163b0ba885eec3e614451858e82ab418b958518f138749c17b6163b0bdd87cc4116208d116b957e4615522ed7045853e4613c615d2bbc8c5c9c17b616a6b3c8c28542f8a0992bdc8ccc2c10a55b919d748546ad7230c0111b98fe04187637810ec08570464e55d918ba482d9c3ece0ce705ed830ec127615bb041d823ec3e623ad71a805464616920853045282fe2fd2317a30f8257a4616920a1505d48ac92ed23165d0b258c1e414161d7d0fad8264ad523165d042987b8c3d66709104f9821ac17d60a1b05cd8296c2c460cbd0b318238491220c3504a6522463ffe0becb848c30042cba1e5d0a8d82f7411c208bd0fd1876dc5f9e087705c68fe04759e0c3b0aa387c9c3e7a1eb512e982904111238d2b688c597410a61f8b06258592c13e617f305058546c3f361f5b14d78264ac2237b010f2f828549b4215930aad8756c16b6175b0fad827cc3be617f304058282c3de61e4b0b65878ac3a560cab0a8d8266c11b615db0b15822ac135617ab0fcd82f2c2c967fe1057c8c8caffc3080105a48285410a64ce12d7095b8417f232193b70858443c2216170f8b82c04b6420d051b7b8d75c3c2a16970ae989a0411c20b610ad08225c17ce0b8d0fd68b79c2cba15170bac85df411fa6220bb70dfc84a54156e1840082d24156216b10bc456b86142a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa330bf9830cc3b960be50fa287d542ff216653d5c878a417ae1e9d04688b322adf3165d0429963e417ba151b0e8d827cc3be60b9b04ad8548c3d664cf8ae7cc2074131a3e28a67cc304c89f260d8aa7cc832418b964f996409574289f30a150ae29ed62b1f3165d0429855f43afa1f7d047e8548c1736179b0fcd8316c13e61df30bf98282c3de61e4b05658772c3ad6098b3cbc982e4b752717905f18778c2ba6093f05199d364ccf1797985a485f24b7526a19044b5c5e6c1725ba9263c824fc2c3e4e790b84855229cf31e7b061d9cb64ccf30a37233cce2ccf4f30801050a93364444e1dc505188276418621d41166385c4417314c7984298278c2ba60a33395c976e4f5724079303c9cb64171a4738b03cc5c2411ad40798b0a8314c2a920a7b0f3d82f6c18761e07044382d9c108e72d906198235c17ca1f450faa822142ff15db98b0a8314c3a920a7b0f3d82f6c18761dfb044385f1c16ce72d906199eae411ae0be50b8485c74d5720cc513e782b642af24b18bd5cc2854104a4cd8b55cc5c74136a092cb95cc585418a609ef0b848552414f61e7b05ed830ec2f8e0b670a93830cc2e3a0be5062e824b43fea27ceb05cc2c74943262c917a6918e43bad4f3986499a4e4bc724b39306c51ce6906237a9061d820ec77ad4b398abe908e4f47247d8b19cc5974c1b21d7d0fbe92624d9914d398b0a8314c108e15270fb387d546e521f9cb49cc5dec18764e392c8c544e610021d610eba823043bb15e398ea49e8e49c73157d306c5d8e6172656398678823c42dc5463998d8855d2f4731e5d053d855ec17b6093b0b938759ce23142398f2e8776c3c760bdb049d8599c114e7118b21cc597410a60bdd0a8d8746c13e61df305cd8256c2a461eb30ff157f662cba0c0b3e648282c3afa2f6ab3ecc75248fb35bd90aa45ef663c126cd8adecc30042e920b093e6c5cf662af66dd9049d87c0c3ace1792aeecc32cc14396dd98f2e829ec2af60bdb049d85c9c3ace1f3d044185e4a93b3165d046d82b6c13e617f305cd82c6c672e1522a76cc79743bb61e3b05ed824ec2cce08a7150d85e4a95b30be3306c5cb66171a3f80a96cc259cb2321f030bc95f36614820909366cc2dc43c514cd9911385762e9b31749062982e3446e659d12284920c4186609090b8e8c97ac1b3165d042982f74eeb2151b0f598efdaeeb3165d05ee85f8c5d5a1d1abdacc778c3a7e6b18b5acd4d642e914b59842887e442b8553598eed820ec17b60c3b053d85dec9ab31d490aa487dc45bad6559840082854168208c10ea1856942a717159840082d242c2a165d042982b143aaa1d250b1282494db320bdd0a8d8746c3e3609f30ef98282c13960a9b05cd87c2c2cd60aeb0acd8256c18161d230a9187acc2fc66b19150782db43eda1e9704e4875bc3bde6399050082a643db22681052c8889c454e1e510ae187cd42be9639984008560412b252d10f6c5b6661002165d04298314c3ffe1d7d047e8548c17361f9b04f985fcc3de61fcb0f158236c3b960b5b3b8c830bc16fe0a570bbf877fc2ffe16ff06778587c17c61ed90aec8574c15321f19111388a9c146615ad0ac082f64146e093f041082e34b3a20c790619821bc2e3a65d1062e5dc6610a61de304f18564c3bde3be506375ac66f7d20852a58cc5d242c2a0c530bbd827ec108e15270fb3830cc3fca171d166487d546d6e1e28ac8cc79743e4e0967388cc7cf42f2617bd05c9504663cba0cb5058e85dd43eea0c5d0fde8789c8c331f3d05ed85c9ab43316b505205a866131a4a19858e96062e43309f5045a548662ec60af105c9875243ace093b0abd5306616261709049685524883317c705ed829eab033225f0ba482c7472660b0904848bcdc3c517fe9858e98b22bfd30a150bb0827a4171177e9850a82714148967e99c9487e728fd31fc50b1b5efa6f3520a533dd45afa62cba085335b49e6a42d660a5316079eea4117a33d523b48264c2b261eb30af18568c197a1fa304318548c116e310d043b85cdc2f36085b0556877cc101609ab046587eac81d2165735488285418a61fff0fe1858dc2bd22c8105ca830ec134a0c650ed387d9c3dce0839061985d0c2fda0ab2a074c314c2ec216371640830eceed315270fb399424186547698aad85d6cd7626ba8b5b4c597410a6095d2d448294c14666e690b19854cc2b261d5b05ad85d6c3be617f30405831ac2fd61f9b05b5855342a460a3505be859d2dcd316150b2e8314c3a466dd10fcd821dc2fe60b5b04c98564c3dc61f7d0ef185e8c5ba608b70b9b82ab48f5217610b1b85c2459021549061d829ec3ece1de705ed830cc2f8e171d05f2824b472661ff504b951ea6dd121656bdd4df2242cb95ba9864b9a6a2d75309f30405829ac16d608b50b3a50ea6142a7da98b2e82f742a3609f305cd8548c104a2a0f3ba85e6a6a6124f08acd4c2b6c2ba569a98f9f906a2935308011c598c65c16820a30a0d4c28542d7e177326e49eca4f5520adb0bf982fcc454d7aa9a5549b2a2b5530a150be295a229553165d0429932a43afa08c30ae9858ccee516ca9ba54932a6f99222a6ba54c597410a67f293c54512a6d8a20a5cbc54c597417ba151b04f98556cc79150a98429858cc2a660b4cbf94c790c197a15d30f599dca61526155b04f987bcc454d7b29850a85974bf124a292614914a417ba151b04f982e6c14b6155b0a919ae24104a2a0ea294c597410a67e2924c48548c2aea179b0fcd87df4ab117e298b2e8214c16fa1d7d0461855d42ba60b6b0b198202c2eb60a92a514c236c15b609f30bf9825ac17360b1b3614dfbc42a454c298b2e8214c8052157504b582dac931209f304058546c2eb676c905ee500a61002165d23e485cd416fa49893e648c8ac3ae947c98b2e82f742a3609f305cd8556c2a4663c9aee4828548f120852aee4c2854104a7750a6e4c5974f5921d2305cd87e6c13e617f30f258546c3ad622a70eba9bb2489924cc91af45bb2671664ef118cb5db2611861d7d0ae982e8c15257ac98f7982fcc13e6) (ReplayFast.packedGroup 6 0x60b58400821d4643272d50e918c83cfd2250a90460830d28e6b0801050a859742d7e66353b1a85f14afaa4535251a8235415aa155f3a9ac318c2b2626e90ea6514d62cba08530fff85c8c114616530bdf8564c3ab61df30bf58586c17da154cbb1ac23bc3cde4a34b31ac20042cba0c190f0c8f2dc3a9d4a35a1ea94754142a4a1904c69e0d4152a17c5053785cdc3ade096f0e8b9a6a2f06b0a152bea980d4c7aa70358bdb940d6b7523f4cb01ac2d2410a6172504528227c14de0c633e2855f56169208530eb685db43d7e1d6f06318564c4dd2154cb1eac5be413ad43d5860085854111a7b551af387d54148258d5102051756650215d2bceac797455921fd904bc82bd41a1951d58ec6920c2c3ab0c830f27832d43ee95ed59b0b9b552ddab0c530ebd823ec17b6093b0f138339c18ba0a5d044e8fea2e5ab5a89358c54b5618a60a7b06138789c2cce1d490fce9f954172554d586008cb2c1876083b1d1b5635618a60a7b0f3d8dc8417b60c3b0f3982d9c62ed5f558ba48752415520a5d0f1382f6c3af667d8bdaac5d24108e0a47061d824ec3cf60b27349850d562e920ca904d48cb9adaab17490629878a44cd24f310ebd830ec17260bdb0f3d8309c3c4e1d49052e9f9563e660acd050e5b9562e924255061d934e415521fed0ea4859ec2af61fdb049d8219c3ace79d0a12ac79ec18ce09670ea49fb94172574558ba485854c0aa0c3b0f3d855242ad21d690faa8e05c3f3960558ba485854108e15270faa85da43f3977958ba4858544e525595061d879ecce6215490ab487d543f0e0a470fed824ec144e0b27050e87e72ab2b161506298211c3ece2d0eaccac5d24b2327a39061d8752415524d38a0cac3004ee2a1748af4ac30042e9216150f2e8214c18a61fff0f719c56493b26e25049e874f43f060a43041982e5c14fe1fdd05e9823fc81ca081f227c92b643bfe15d30f3685bcc97ca5be53c8a85994a43263153b8ac242416121e290ebd85dec17b60c3b053d820ec78360a40b18ac5d242a920a7b05ed875ec2d8e17c70f1487e343e3a162cbc8ac5d243ede7fe5061d85dec2a4e7c150f14824242a920a7b0b3d855ec17b61fdb049d85f1c10ce1d6705c985b8c3e3a162d210ac7d343f397c1585a4828542c2a092904b285cbc2a861d2305cd8216c13e6080b0f2587eac3f9208e528725ff961802083b0f3d8319c12ce1d490aa482e4cac723a36adf2c5854bdca1f54a5f2c30042e9217870fc38211c17b61fdb061d8776c3af608670f3d8259c3a92154905c9958e4148216090f1485dc4fdcb1f710b7157b962eca60d90b2e875f411fa152305cd8216c13e6080b0f25874ac19561fab287287dbc3bf2521934728552414f60bdb0b6385f1c3f1a6b84b472c28543be21ec5052254396650238b330b2503962e9216150b2e876142b5a4065064985bccc8721d7d047e8548c173609f30f25878acecca0c3b0bbd8211cfcca1f550bb2877942bca1e290bd7824a42cf22f610628985963fae1d8d38985f9962c2a1795313285c24b4c976658f3d8319c12ce37813b1c87522b4cb1549053d82f6c3c0e08871bf6589962e9216151640859941876177b0f14878242a920a7b0abd82f6c127608870eb387d14190a0b92a032c58543bfe44a52dd4828fcf34a17950ba4858542e121549053d879ec17b60c3b0ebd8781c110e15270fa285fe42cca1e290f8e8263418b979a58ba4858542cba43a90ebe823f42a460b9b0b84827cc2a921e4b0f15829ec3cf60bdb061d875ec108e1f550bb2877942bca1e290bd7824a42cf22f61062887f5c171a2380a252c28542c2a165d0429831543caa43a90ebe823f413c615230ae987e6c2e1217f30aa48772c16b60a7b0b3d82f6c3fb61e0704438201c2e0e1f450bfc984942e5e154304129b7442b260bbf0ad182bc42b0a17190f6c58496142a0ab90b8c820943db16e258b0a87ffcc88a0c550f2a9e914e04a156d046787efc520216f305b387d9c19ce0b7f05ed830ec127644f9053d823ec3bde15ad3412c7524dd8a1548b812c5d242c2a0c530fff97f64a78a0ced0576821fcb30a16f30bbf913e417de17090aa4910642c5953c58600858543cba1fff28e285464163216cf0b798b804185e1767227c87f6c2f1e0c870ba254716928a4ec520e2d75145c017ec5926b85dc43c516ec5b4a285d229d8b0a150fff9cd142dfe44f90bf79f6a418021e5d04298314c2afa09e30ae985c2414661549053d859ec17b61fdb0eed8781c110e16c70be385c9c16ce17070fa2833143e7a0c330bfc87ecc2c5a092d0fc687a8419c60af118c55cd162c2a0c53067987dccfa8b0c332ea2c2d9c3ece0ce705ed830ec12760a7b041d823eccfb16945bdec8de02928b1fff30a2856b48b0961458b2e90ea43afa1f7d24c4856b43ffe159705d69b324107d7a458b0a8797418a61fff04d182bfc2de617ff227c8287c2b5a4c458b848552476661f44b222c797418a61fff2ac285cf43d461fd304bf82bfcdb0a4b852f9885ffc89f20a1f0b848552414f60bdb0be39ae16163a162ca5c2c599c3ace0bdb049d8776c3af6157b33ec5b6162cda1e6d2dd4878faab0b49850ad69e6128b0b17ad0b7f5e6163ffe173eacc2c7ffc2b5a087ea4c2c5d2418a61fff2982855b411da0ced04cb8333c10fe17d32fec87e743c4e09270a9382f6c3fb60c3b0eed8219c3cf609670ea485524c90a170905f75921610020c01050a859743cba44f90bbf96464a5b20b930abe85f743fbe0bdd2b1c8546c14821ec504f987f041396096b289c85602a60b0c010f2e8214c3ffe64050a8c82c642c2e08cf0b6797f64980a178f227c92b642ba60a333f0298ce43c9d7e058b2e983643afa08fd0a9182e6c2f361f9b062d9d36413e61df30bf98282c3aae1e4b05658772c13164678a602c5c242a923b330462590162e9216150b2e8214c18a61fff279c95be42b2e1fbf0b7f97f6489f217ef0b848552414f61e7b05ed830ec3af616fb0f038221c16ce084721d4875f411fa09e30a918574c3f36))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5551115382f742bb21dd90eac91542973b087539ec8f5342e9216150629822c4606e16a90b4887d54d51a0a73258683052b33b16150bb8859943a920a7b0b3d879ec2af60bdb0fed830ec12761e070b6385f1c2e4e0b670b838211c3ace7a0d0faa58a76111a509d3cc25f2762cba6b2d266c8889c3ab21dd90b4c82f72893b0c010bc382f6c3bb60a410fe09acb2a13b43552ac6582762e92531d06548752414f61e7b05ed830ec16ce15271b5b9e612b63b1fbd0fc95ac768a621e5ca58ec2ebc445617d6a98ed8cb4865a1615232697514c7da0b0911db87d54f30a7e1d05b8875243cf60c3b0a939987418a676ed350e5f87618a67fad2576830cc103a7aecab0ec32d41859661d84c68bcda8c3b08530ae98ccd44fed6a1d850a8585418a657ed0ee987f94ff5a0b710ea4879ec187679852c6a934e4111a1fed3436941b488da746d2b76823e43b1a2c9936369f1b45c2e1ddeabf6c314c18664aed05b8875243cf60c3b0a9397334f30963ed8b0a8314c2a920a7b0f3d82f6c187616c70be38211c2a4e1f553cc293bb4e85a0c530ee9879cc9a72162d0ff687e329ddb0c533b76c29cce85956ed84d785abc3a5a086ebd76c30041612082d316652bb618020c5320b68552414f6167b0f3d825ec17b61fdb061d858ec3bb61d3b0f038221c3b0e17c7055382d9c2c8e1dc70b738549c134e0a410619973343ffe16ff0f2e87ffc92da5ccd041f874b42b7e1f71060e965b43e7a1fb532b6555b62bca1ff8b2b6d86c411c615350ae6565b66b321f630ae6525b6136a092d058e9e612c2db16350f9e505b6180217490584829043bb60bdb053d8789c3a920aa912c59e612d4db17d7336687fbae4db165d042985c8c3e461692be36c557c3a5a0a5eb636c753c3a5a164eba36c2dfc3d7e1d2d0bef511b617fe17bf0e96858fad0db085f044f874b43a3d506d8aff830fc3a5a1dbebfd6c314c14e60c010b0a8314cbb5a1549053d879ec17b60c3b0eed85f1c108e0a410faa879cc57e95dad860085d243ffe0b0905208776cd6b20bdb3b56829ec3c4e1fcd0ea482aa43f3a16ff0adf874b4196a083ebb56c30042c2a0c53225682f6c14f617870aa487d5416121e73052085f6c14766b590fed858ec3f8e09c71ac5512b618021ddb0b6385f1c14821f8d0584878b2c15b1e5d0629829cc3ce67a390bc9827f41259572d8f2e85524a69a4619053d56cb63be61f0ab596c2004444e1581054c87762c65b440d2196de6141802161524168760416e21d49053d879ec2af60bdb061d824ec2d760b47046382d9c108e15270eb387d54b1aa4c2d3316c58543cba0c532bc68284c3ce616730ff285e4c13fa0af50ec69b0b613a21f0ca616c314ce85b5ccd0619550b63cc62c890559510b63cba0d130bc9857f41189482d8ba48585418a6558d2a269c7343ba6578d050992f94dcaa1f550bb882f943fca1d49053d859ec3cf60bdb0fed830ec17f61e070afd8201c2e0e15a7269c87f643ff21ea93ffa89eeae39b564d29a68314cad9a3781061d87d9c1866081d196555b36e19a6cccb366ce2ccf4f2222704ac8fbead59b098d0edb52b36160a7c4d0f2254b3644521e5cb166c29043f3a20c90eed57336103a258ab666c300412260b09372a82904103a30cb0eed56336142a1ec50ee2831bae19b0c530bb88752414f6167b05ed87f6c3c0e0b670b8387fe41866156304c256d361002165d0b4c82a644481534d86008585418a61549053d879ec17b60c3b0eed874ec3b0e0b6704238549c14820c330faa820743f3a17b50606826847ce608d9060a559363cba1f3d2326c5c9c3e4e08a705ed830ec12760a7b0bbd878eccfb17c4d997487caab89b165d0f6e830fc78ae17d6aa26c79742fba578d3d468798c103a5e8d164482acc5f160ae70b7382f6c3fb61d7b0b3d99f62af1b17490b0a8314c3ba659950539831cc3eaa08470523830ec12761e7b05938752415521f9caac6c5854f6aa35e70faa96354bea9698d8520893a43a61718d842982fccf99217f30b61966a2bd1b0c010b338759c17b6093b0eed855ec60817a8d86009a23418a56a8d8f2e8314c991a1f032f86829cc17fa0c331cc587dd2991b0c010f2e8314c3e7a08832f86829ccd11b0c3305b387d9c17b60c3b053d820ec60815f0d86009cf642f264ed90aa48559c148216a10b1d8751c3ee94b0d8f2e9cf647dd61e63044187e4afa1b0a150b0a8314c3ffe16b305f287f9414e617ef0ed79cf642d8a3091041f88a9c14b215d904e58772c13e617f30a8d8236c3f363f90bd06c797418a6540d0ab182d8c2ec60c330f9e87e343ce60a730bc99d03613fa0c2caa06c261453e61ff8a206c585493ea1d490f3d830ec108e1f5504a791fd4f3097ff58f2e8314c3f8616b9065c822cc75cd67f58f3c87f628feb0a152c6a8223415f21e5f065f85c7c3a7e7034a1fadb0a43a457df584c6830fabbeb161506298207418661fe50f57597d62f460863396a5e7d62b260993043197a5293eb0b490ba4828542cba1fff0bd882dc42ee21f71045491cd43efe0cff0acb825dc159e169f0faf87efc2dfe0b6f0adf85f1418c615930aad8756c16b609f30ef985fcc3de61e4b0fe5874ac19561f6b0675827ac2a3608db0685858ac11560c6b0bf58586c2d3617ab0f7587e6c3f9242b504469e6d417ba157d190c929d4d2ea0ba50ad28750c5249697585a4828542cba1fff058297a4417f208e50ef182e542a8a38b30bd487ea419fa177d1a1987a3294eb08010600828542c2a1e5d0fff85a3417ae08b10add876ec177617bb05ed87f6c1876163b0eed82fec168e08c70b938201c3cf637810623829043e7a15490bf787d543f8217510ef885a8411ca1de30ac085514f3aa0b590e9785f642b4a099920685e6d664320a1530da82e943ffe0bed3468586d610020c01050a87ffc3e0a0b050ecc8566417f215810e97823943f820b9505208e2cc66ce0bd6a15ac7ffce96a321919ea8930458d574b5850a859743ffe0bdd305a820fc15f21d230a9196aa4fc51) (ReplayFast.packedGroup 6 0xbdb0fed824ec3c0e17070eb387fe43f2652cd124b87a128b477b230ea45e68e10020b490404821a4c97971a3bf5185852a34738b32e3e5868e15427f30a0d1c763413ad7ea3849787be43d5d6ea38ba48314ccd461e28ab51c314ccd471d7b0bbd823ec17b60c3b049d8789c4c520ce72151d228c18657ca38b2e82e6c3f3609f30bf987bcc2a361dcb115382f742ab215d8a451c314c3e66258aa851c7634943160a38ec68fe0471d217490ec698b2466666fd1064e8d39c3c517b23bf6285d22b6471d8d2ec85ac8e2e9267310fb8878a2a6470801266c8889c762e1758ae91c58542bca5fbd0faa8552471d20846a291d170c18761e7b04b39d70a92471d8d35c85c48e18320a190f6c5848e131a4118a091c27a43b117e23862997514d6b25e030619879ec2fda67e8a311c285419ca1e44ad11ddda418a56a238ba48314c2ef615270fb3878a449661f9cae11c5c843ed16c238ba48e4cc7c521f1d040e878a288470a150b1b9c08c80461e9538615c08e142a0b890b4a87e2280471f8b06258292c13e617f304058546c3f360b6b21fa5ef0e17b6088706625af0e3cba638331e1985b411e963c386008ef9cc7061e350fba856d4148175c38ea487dc4d96165c3b1c187e4a8b871749062985dec2a4e1f671f14831742fda1fed2da15fb0e9e865ec38ba48909c528e47430ea4855241876177b0a938f8a418ba0aa90eb4878a2c58708f50fba87ad4136a6cc38f9e824d4148174c3862991d0c1876177b0a9387d9c7c524741062e5c30e142a1d953fa18ffca81870b132c8c5fd0e11b6369527685bd0e3a4a4a18a7a1c30042dc215e1052059d0e187647438f938259ccf055b439094878a2d6870c9904a1876f2e6877fd10ebd54d0ec7061f74b1a1c7cf4126a5a18bea1c25642b015d43842985b4c3da61d970ebb8c8cc51963db8bca1c300456f6694385709710a928708010f7985b2c11b615811ff9859c41892353d04258312c14963d1b0ef985fcc101617eb0b4d87e6c179615d93e21c59c4d8855c4384f082902d88708010b2e82804486608c1044c85d642efa162328548750ae08708010f38831246a7a1f8b054c8f462df070a990b4c9de0e2b0257838eac82f72cf071e5d31c194b643f261f75047a82ff43cfa1f3cb1c1ca86c3cb94383850a87d9414b277e8b6c1c20043f4209610ac05560e3e7a1e6306195160e142a09e918cc82122d3070b030aef5260e16060a36b8c1c5d242c2a2669061d879ec2a926a83048485d24ddaa1e28b341da864e506088d250c56a0e2d1a1ddeb541c7d546c2e250eb941d0a0c2d7d52838428830c2c50720d70ba450a0e142a17732a0185d24c9066db10f145520e79d21f9ab241c585418a66731061d82aec13f615870a9387d9c3bce266929de85e548c9a6b59048487c74bc061f690fce829ec2cf6097b0bf682f6c3fb6163b061985f1c194e09a7370182d9415e21d8d050682b44101a159104b9828b42e26174d3df85780e52820c00b701c79743f8659b1050682b44101a0cf113e7828b42e261f4d0ba687cf4f7e23519045c85a0c12f94c0384b98283459915403bebe832fc44ae094f050a82be4e3fa6003250c5400e117a1f3cb001c2004180217490b2e927f417b60a7b0ea4855242f6209090584878a42ef60c3b041d8290411e245fd046a82b5414be155f0f37874b4ea6945fdb4fe8777cb3fb1d2d0a9f5a7f6afaa5034a4fed3bf42e9171fd8ba49a1b4a9fa66fd0aa4829ec17b64efd8ebd85bec81fa1e28b37ec30042e9209090584878a43af6177b05ed830ec14f6083b0ea4829042f6208f1301a553f6180226691d67830ec3cf61d490aa485ec416122081301a503f63cba09090f8e85524c62a0a7b05ed85b1c2f8e0a670fc6828b417fa080d0b0a87da459927bbcbebec200416920a150f4082604156209b10ae4877243aee08f70f0085c04119216c90edb821dc3a5a0825050a82be4d7d1567d8ba482e34e5b223732284830ec10761e7b1deb9bf442b76361716b4571f610024cd91113825647ef5547d84f985fcc13960bf3058d9f272d0fb153f0631855bae0fb0c53050e88b2ac0fb0a150f628587aff7b17730b5f57ef62e9216150f04857945fc957bd9a1b8572acf7b08530b699a9b2f77b1de5044956ef62fca0c9d0faa90ef43f3953bdbbca85fb4e8a943bdaeec8314afb7b1749050a8214c10520929304e875cc16e61773064a87a542b2a629d2eee924f43dee085f05ff857fc105e0a570aef82dfc2ba608db056d827cc2fe609cb05f982c6cbe7a093f245e879ec1876084704c69e2f2c97b0c313b44820c2f17b161521aa963543ea948bd8ea485dc419de098d24189f274146d5f3d8b0a97514476e453d0faa9797419de17710ea4829ec2cf60bdb0fed8781c2e0e22a70eec857642e3235eb0b42955b410dd453d8ba4832a4135216a93dee524f6a13a464d0ba48797418a65d4511db970f416e217710554832a4a89a1f3d04899b9543ba654d52b96548f63e460ca3047792b34183d5c3d8b0a8314c3a920a7b0f3d855ec17b60c3b049d85aec168e08c70be38549c3ace36b70faa91f74103a0c33305682c24cc5947ddae66934e2f7bb1d490b3d879ec3fb60c3b057d8549c6d6e15a8beeecc6c473955ddd860085d242c2a1e5d0fff87dfc19fe159704bb82b3c2d3e1f5f0fdf85bfc7fe608db056d827cc2fe609cb0f9582fcc1636599d05b79f1742f620b710554832a411524e5d0faa97974daba7b5d0aa4829ec2cf6157b3e8682f6c3fb6093b3d468776c2dce1d672a16829043e7a1fc10abe94b34b69a7d5cbdaec7ffcf93a0bd72eae856ec17b61ddb0ebd96f62fabb15a30f82575767a9a08b0b6aec30043ffe1727045382f6c127615bb053d878ec2a920a41055087f043a626b2d05eb579761002579d0b2e5397618021fff0bc38211c188e449d05ed830ec2c760bd70eed879ec2f76698cbe2ec20042cba1fff0ea4829ec3cf6157b05ed830ec12761ddb0ebd8761c2e4e0bbb04238759cf93a0bd725ce820fcaf3b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x750b86189542e169225a10fc89442c55d6281b2485ce17463421fc8a885c200416920b1b0f8d85fcc1416154b060587f2463421580a305c546c16361f1b04f985fcc14161f8b0aa58302c9e657c0b8518830c42e220b1116635d02e2a8e4742aa05c5d24528e74c2a205c797418a616c70be385c9c16ce1f8d0f9e9378c2c5a1e631fb95bfce18a61f930bc98258c56e567f38ba48314c2e3a1f1d0619878a412c650d0a9f9c2004189208492b998588473ee1e4aa6f9c30ec2e7678f2aaf9c200455d641530a8d87c6c186209f3050587e2c18163c030ec45fbcef5e61614af79c28542b4a16050ea187764546e169aa379c32d416e97af384929168ab5e71749041d8b5b418760c9d0bbd9d9ccb9f21e28ae79c5d249e86083b16b6830ec113a0c9d2b395e3ce180208110ec087f8291e71e4b1c87827cc541d60f3850a830943e5a25d4afb9c2d9c19ce0bdb049d8789c11f636e2a3b9c763489517b7394a39e1cab6e70b8d3631959f296e76a1929695cdce11c2170310868d11a86e70c530a9387d9c54ad6d73b4a1830029ae70b490f258252c13e61df3064587e2c3e160c313ad982122a2e70cb5058e83174fce71e2705ed82d1c118e4930bb39cdc2c18a556738bbd9ef8acce70c3b0f9398e0cb7c55a73841d8b5b41876089d2939da58c4cd162738bf4909ce56f67ec2be39c789c2a4e0bdb061d875ec3cf640b2b239ca51cf2867873a3a1961ce187668738bbd97cca90e757b30eec5c1cedb066fb30aec581ce3c4a1d250b779618c181d6fb3a9d9877629f670a993ea15dece3bc26a18abd9c20042cba0a312e3e9f274a6461d4104ae82e62a76708010424831242a4217410ac05b6ce100271230b2e5d6ce10d21d50aad9c2d243ab621350ef9874a413560c64a4d9c2854104a3c76a8d9c33c43a9161b38e929428a836732a505cd5faceab265eb38eed820ec17b60c3b0f1385dec9fc546b3a8189eace3e6208d119b35aace14f608fb20595cace1002165d0f798546cba657cb38b2e825ac3ad60b6b04f985fcc1016151b0fcd85d6c17ba39250a915c2ce142a16f90bb09108a81670c6d36a95fcce7ac615baaf99c549c9fc56f33858e828b29e670849062495cce10020b490438829c466495b338bf68258c2b994b3384248200416920c490638899ac66495d3385ee85cd42b014d33a09987832ea6717490b0a8314c154a16a5056b8317c3eaa0b1d04d687634601d413390648231afc6709210ac0578cec46638b30f258552c13e617f304b582e6c163643f4b519c28542ee662533c299ac62c46754d30618508ce1692165d042994f4ca3a609f30fc5876ac10d60b9b0e918548c198616c305ee82c6c3e3617f305058552c15b60c0b1edc8574c43b20c490424874ccbd2232790fe454f4efba663d3b8c68790cf5917dd390ec9674abba7096b0eb59262413e617f30a8d8236c3f364ab0ace9c20043aea15750fea8ebcaa3a7165d06758546ca6a60bdcaf69d894c2cba7853260982f72ada70c01041d82f1c14821ef10ae65ab4efb7a6682a569c74d4448172d38e9a82f72a5a77dbd214158b4e2c2a171d0ff28584c12e56cd38b2e82f7416fa6d92aa69c322c2d16098b15e5827cc2fe60a0b0a8d875ac18b66c28a069c28542cba0853061291d4c17ba1d7d046190e4a8ea7165d042982574197a15c30f5985a4aa6a70cc30e9a877d286a74d530b0a5f54e2c2a1d5520e25b54ed6461d48a6a9c7494bd857553ad918b802aaa709f3046d8ffca8aa70943064c8afdab2a70c3b041d9564a92a70a6d3ca18a51cce862380a0a9c322c2d16098b04f985fcc1416151b0ee58316c568d7a53860087d9ceda20c3b04f082b846f2962538b2e9d14c3a46310d0fcd856f44b5974538b2e82af42d7a32e50eba5e14e2cba705305be85df4635170538b2e8548c93121f9b0aba85fcc19fa2ce8a7c9c597410a6177d0461875f42bb209cb05e5827cc101608db0bad90e4e2ba67d938b1985a4abb270cd105bc5b64e146a1e74a6c9ceb3c943255938600833843dc20a40bcc9c28543e3215a50eec95ef41a0951938400857643bb2095918b557a4e2cba0b9b37898afa2ed2716150f128549418dd4693a966857f4b527176319875aa4e2cba0bdd37898748c2a4615432e495f24e2a465c9385a4828542cba085305ee8230c2efa15d904e58772c13e617f3046d85eac2ba617250f9282e52de27080105cd87e6c13e617f30f798772c2bb21dd90eac8c5aae62708010b2e8546c3a361f1b04f9877cc141609cb054d82e6c15d6159b0605857643bb21d230a9185df4dc261581044c8750adc2708010f1082c842cb223feb309c772c48663118bd09c58542bf209f90a97856bca42760133109c250c19323b68be09c748c2a46094314c85304e1002151b0f8d827cc141609cb04b58302c2bb270138aba944e4423560138b2e8a64417ba15230f2c9520a9fc717490ec695f8e18ba089d064e9ef8ed2c61e28adf1c2c7418ba1e270a9382f6c18760b6704b39778e2f266de38fc99378e3cba0c530b098244cab0545e38f2e8314c3ac609630f9e8284c186551e38f2e87c9c12ce17930fc98244c5a414ee385cd87e6c13e617f30a8d8772cbcb95ae385a4828542a360b1b04f985fcc3b56154b1edc88572d9c71fed0ad45338e2dae0b8d0b2f5538e2e92161506298759413522d12b471c285415f208e10a919f3249ec540e3850a826547b7228cb0a9153d8e3f366a633e5155d8e2c2a0c530ff6829743c4e092705ed87f6c16ce16e706198759412c6542d13145358e2a361f1b04f98282c191609cb06059468ad2c7297706295258e142a09cb0ee582f2c13e617f30405874ac195617ab05259188c172a1d890502877e2d4c7383328315298e3c96154b04f985fcc13960bf3058d9618ad8c7483111b95318e832a6314ba31c5dfc838a0a8eb231c241c3e0e1ff90f425618e2cba6d832431c5764b962506384008576448667d42bfd1c58543cca6fa38f2e8314c8c9a5d4520ca830cc2a921563053d859ec2af6) (ReplayFast.packedGroup 6 0x1dd90ef5831941732178d053182f545cb960bb840082d24142a413b06248212418e239db3c9d9250c2b023b0904f98302c18d209cb0ed582e6c14160b950eec87c6c3c721fa5064c9724c2c45793b840082d242a420bf10aec87f244b9609caa09dc20042cba1f8b0525827cc10161ef30a8d82f2c2b021dd90aec83264af05723b864682cd42ae9623b840085ce43a821d38ae1dc28543e7e154f055f9ff6c15f21615344d85afc2de67ddb0ebd82f6c3c4e403b84d68f982ffb7080105a4828543b2a3ff3046d82b6c3db609f30bf98282c3f160bf30ea583124aa360848beedc30049eb616bf2bad876042c823219306d82b04eab6173104d682d242e920cd1046882c743d5e1e29062e8c4647a3609290f1385fcc17b6154b0bd585b1c2f8e3db90fe487e34189208490f38877c473b65e910ab79da4c5232440b0af7826947e9636a8b06ddd56c2e921f31045885a446a014f5b850a82be4d135575b860085afca2b60c3b041d87b1c104e0a410fc6830049ab60ca10f90826b4de654d5b90b99d56e2b7617bb05ed858ec16ce1d2734adc5d2418a609ad2ba05456e15760bbb04238549c84b608392b2d826b47f01565b86009696c65a5465b85208ba0416755a5b860085d242e4217310ec887aa44635425b860082854125e7d9b04ca833a42dd23db90f258252c2a9609f30ef985fcc13960beb054d82e6c3d960b1b235999e6cd7360a40b3cdc776c17b60b3b0bf09ae6e94c62447140d857643f827c431d845f66e142a0af9314d8776c14760bdb0b1d82cec3f760b0706839eacc180217490b0a85f843f821721382185cc42ade63d104c8854943eaa1e2904f8956543bca1563122658a6e18021615052087f04e086156f0a92940c42e42173104c8826b44cd1689b840082d24963615930aad87d6c426a09f30505859c418e21ef30f258592c2b021fc91edc8fa2a9637080105a482e8c3f467751116288e94606a39b91e529546e2ce20c7119925146e10a67a1b23058564c5f1e17a30ae99494415b61edb04f985fcc14161f8b05f98752c9e65461bb2fa8564af4370a150aad87d6c47ee09f30505833a43de6164b31685706e98360c52b60dc7fb476c14c1ba3b99c944c591541bb7f582852c83722273b755106ecfd65b72bc0dc59743de60c0b04f98282c13961f1b0eec857642d325cb0b7f5c56943e321f04bbf5cf6e4e0e557ebbab592eaacfd716150eaa8b80446e615493fe882d9ae7d71749062985dec2a4e2e610476833b417394deb8f6b979743ead55eb8b06876443b821774bcf5c314c2a923933053d879ec2e3a0bdb061d830cc3af66c22b775c3004c5861e5cbb75c576412b26b2cb375c59743de60c0b04f98282c13960b9b0f8d8c7ec3bb142eb9175975aaf9d71dab0bd5827cc2fe61ef306258772ce0e544eba2a99a3ac3f424f6ab475c59748aa64f6b36c1825841816203b0505879645ed54f6b8fff9804cbd261d1b058d8548c3be617f304e18246c11d61d1d067a9cc4afad738b32c45575ae4ed6796ab6b5c592ce0e54d6b85b092eaaead730191da495b2caa162b16bcb5c9fcc7fe65212b4b5c564c17461fa3396a545ae13e61ef318cc505aec3460c00bf35c2c74ac395e6b8a8d8236c95614e6bafd58889cc5961ef30af982fcc181609f30ef985fcc14160a9b05cd8556c2b360adb0f8d8ffcc55d615230e9192ac4d19616bf050a8214c104a47532fec9f64c3a855faba9d59eeac16064bab0ae78767c3dfe4caabdd5c30bc18be17ff265552eae142a177336d554eae142a170f054785dcc16066dab84129aa2cd85638b30518830c4a8967eab05cd87e6c13e617f30f798772cc5557eab8b2e8548c3a464f9317fd98aac13960bcb04f98202c2a36099b0bad91d4c17b962ab840089a04f5725cab8ea0878842b014cab850a8585486560b3f0b5f87cfc2ee60b0304129b0acd51638b32a259ca2ccf9671a30af78589496e62e0105b387d9c19ce0bdb061d824ec14f608fb341250cae142a16150f2e8314c130608430521820cc3bfe17af0bb982c0c104a6a8b36158e2cc1862544b394582e44cf96172f040f87be42c4a15e50fbc8301c140e160705ed87f6c18760a7b05bd9a092d8571e4b0aa58752c13e617f305058272c17360bf3058d87b6cc055502b8ec18bdeac0573ff30a918748c2cba244712a393362ef970ac5327c981f2cf97165d2b859358c13961dcb05e5827cc2fe6080b04cd87e6c2eb615230e9191d4c9f260bdcb2e5d0714943145cb8f9f85afce5967acb1c5995b2c16920c3112d087e443f92510b18d09fb4470b956cb91138302c684e3f48bd65c322c603209f30a8d9fb42e597154b26658ed22c5970a150aff85dcc42d678cb05cd5332e5f327ed0ba65c58542de60b3f2ea55132ed1961d22bc65c27cc3de62226b465ddd2c10a548cb980c9832c186150cba6c595d2ac1970b4912d087e44a2162aeb1da49242aee974d8b1ee155d2e10a60c8b15e5827cc2a8637f6b5a5c79743e4e0967296c98e0c1a26221b0fc95752e2e92161525258555417d217e90ef48283c3c6e0c0f0f878323c2bee0c170f14875ec2ef608fb05ed830ec127616670f9394b6419ce638336f15292e3f6e724b854b9892aa4971fdb06635892e12be0abf0f8f8783c2c2a1d2504c69762aa89708010b2e9ca2cd516750b0518830c4c3160a5104289442c55d66b8b066192ac417ba2ffb0fcd856042fe61dcb12195ae2e100215233e6487e6c2b0217f30ea08e6b2bb17154f045f909ca9b17165d0a918748c11863aeaa2c5c2b6c3db617f3050582fcc3a967d0aa8c5c749484e5618b846d8336c15b609f30ef985fcc199609cb0f6582fcc16362aeb24395aa2e1916555320a95ca2eb1163ff3046d82b6c3db609f30bf98282c19160bf30ea59122e14627d0b06185622e82a60a3106189022c55d6621335495022e16361f1b0bf98282c2a960c0b3e8555c2eb8fa15d92385c55645ff57b0b846d82b6c13e617f304e582fcc16362aeb3e4e5f42e10020b490b8882c44518d))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9550eaa9d25c2d7e1773057c9409cb52e6c513d539489cffd15a978ad094a5cab2616492f5954a5e18021e0f2ca38fd4cf54e6e472f599819ae92f0801050a858543a4a1e250a928783c2bde156f047082be494c6781b2ea38f6e42b02460b0ff88a9acb0c54717850a8585415f245e705aa87e5413f21eaf360b9a85c9a2e1e6d250c5345e10020a150f0787f1411c25d4730538f46cec4e3ff3140d93a1c7b724bbb0424900ecd64e1df10f138560417b6793b049489b92d42f0a150b5f85dcc104a3aa71fa98783ca44e4a18b60bc28542b4248170b5f85dcc104a3f530f079489cfd6548178649826b4142a5eb32ac98783c3f8a5d473b1389facc14e281b27438ffcc7b724bbb04249ac9c2a7e573322e18eeec2ade0c3b0af785d8c12ce52cd20615179e2c2a7ba70ad09f99c192616f33f739564c3cda5a72bf73c200418020a150f0787f14f48e5d4704d6821348b860c3b17e982f1c12ce456732b38789c3a4e0bdb0b1d875ec168e08c70bdd82bd4e6ce1eaf3b1389fac50364e871edc85ec4c90e0849359382b04138215810b9896cccf27608d10494887cae6cf0c010ba48334491a217312bb182b043c520a4106509789acacf6a5106295159e2e920b67067382f6c12761e27047d83174d8360a5cbf33c200418020a150b5f85dcc104a502732338b8043ece0c3b041d9564c3c1e5d471fa9856043d5e1fc106688290415827446b233c3004af4e1e0f2ca39b91cf54e3f532d399819e3f821d270f57829042c760cd1056091b1aaf4f0a892ac99489cb4e57ba7850a9b69c2d7e08252d918b804d8a27aa729139ab4c3c1d6da7850a858542de679a70f0787f149d4d79a78ba4879b4fb7a450911b98fe04e3060c3b0ab4820ece6861e28a753c783c11c209ad3d2391a9eb3a25c1abd53df51c40515aa7850a9564c104a0c2eb953c58543a4a0948b153c2e4c3eb25a92be53c7974a3c61613316985bf4b23154a78f2e85c742c260c2d0bc9827f4b23148a78fb8856a2e14f0a0b06618bdaac14f08db056d827cc2fe609cb04b582c6cbbf63118b393d564ccfb147278aba9674ce5a55b278b0996462d64f0b490f79857cc13e61df30ac58272c2f1615d90eec8a14414b21e59050496d343e921d70b493c20042cba0c8d2ee99591ca7a64ad30aba5789e11a20c9d04865389e2b5a160ebb13c20042a361f1b04f98282c13960c0b170c5289e3dee1e6d0b1b5489e2b5a1e0eb113c20042ab6175b2a13827cc10165ffb0ac05509e2cba155b0bad827cc1016151b05e59691c17b95027afe385974181623a51fb557f1e2cba1ef30605827cc14160b9b0aad87c6c132615931f57832f45f8953c784008597411320c9911205771e2c2a09f91e7b8263aeb8f0a150bb99750c64660b9b0bcd87e6c13e61df30bf987bcc3cb6165b062582d6c43b2099314198564acd8f41b30f1151b1e2f761730bd63c2e6412ba1758b563c200416920a150bb99c9b4434a155b0fad884d413e60a0b0f798792c2c963db9042482ab4aa3617beb863c26b4868e1ddeb063dfa1c9e8d40c78b0a827e4cb0e24670b5753d1e10020c01052087f042b021ef30af988e9475b609f30ef98e76cea8d43478e9f9f51e11c25946aea3c2004140216412e435d51e13961ecb2f235951e3c960bcb0b259dfaab28f0a150f2f85afc2f6e1773344d82ab42a7d7e478fad8ec62bc8f17590aec5b91e100215810b209ffeaac8f0c8d2ee99c8ea8c8f32d306005e91eb876153ead23c75642bb16a47860082854127e17733f439961c17be2fd306689a3ec148174478b0a82d545c027f330b985e11e163a403b065a934ca908f0c7b041382c74fcd60a2d27c382c4c11a20c88a7c3c2c74a162403aabc3dae1c142967878f258312c3b9677eaadc3c320c3ee96b878eca8ffcc11b60adb04f985fcc3f1609cb05f99c1ca9b0f0cb504865d61e14da5342aac3c320c16e965879fa985aba8b0f6d732d915e61e18021e5d0bb39e94c3fb615190e8c8281cbb257e878b38884d4950e5686a743cf46c50363fd4ab43c59742b261fa305d182f74eea23034a543c546c163609f30bf987e2c2a963fd4ae43c21d4c10e3ff3046d9cfec15b564878aa782afc12be0b3f054b822fc2d7e54fb0a9f5821e10020b490b0a8214cb40e09f90afc824bc3d5e57fb29835ec1e3cba0c530fe185bf4e6f65918a983c22647a3627f30eec8911c139615cb0be58f6e413e61df305058d4f410921e2b0535858ac2ed61fb10aa087d04560209750fe48574c116a08690f2c8dc02b40f7ffb060087c7c3f6e154f055f8257c167e0a97045f8b80416ce1767047396c8c17b61fdb0b1d82c7416760cc70fa39adec2fc17ffb845f9dfeabff7151b05e582dacbbf577fb854b967eaaff70c8d2ebd9038cbba615750f7a827d4846573fb84f985fcc1396096b058d977ee1002165d1219877642bb20bdd0460833f412e959fb8fdb830042e920c53217d823b419da16ed066785d7c10ba1e270e9382f6c2c761ddb046385eec148217510f9883284121942fb8f8f9b3eaf9f70a71054c8d4f2d9f7154f055f8257ca1f554fb8600821b45fa60a410ba89a3ee163a445105da9f9caa1f70c01373d854fcdd120b1d222882ab43c4e2fd305ed82904168e08c735bdc5d4419424930b9bdc21cc2f85537b849685c3410e61dfd0be1575ee10020c8d20119774c799e1d74b2bdc585418a616f3047982bcc185e17ff2ec8830cac2f708950b748f6e4b5c6281ab73dc2004142a165d303d85ba47b721e4b0aa5827cc2fe609cb04b582fac14360bf30af582c6cb0f615810aec87564164241bb05ee561ee10a61fff0b3885f542f1a2eeab03dc200497760a010b38831243f160a4b04f98202c3de6151b24a182f2cb0c54bbb8400982ecfd761f8b04258292c13e61df3040587bcc2a360acb05e582dac2b021dd90aec9797416420b9920ddc2f5412e97ebb840082d24142a0c490424879c418e239db3c9d9250c2b023b0904f987fcc18d2158b06658272c3d561dab05f58202c172a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80105a483124109261af04f987bccefd615cb0ee5877cc2fe61d8b0b45966bc3f921d710434855042fa159af840082d242a521fb11e0185f42c35f080105a48322c2b1609cb3bf5877642bb215f30ba0854843be61d710f8587d24470d52af840082d248c165e2f2857831241092087105389e4ec2b023b090f79821a418d209f31f03542be3f160a4b04f98202c3de60bcb3e4e53cbec5e24023259955cbe10020b49064587e2c14620c310624821242a5215410b10821a476115d2f85cd8316c13e60a0b04c59f02aca5f0a8d0b288c0641861592f8600879742daa1ed50bba8597ac25f5a832097c23d4ce9e1f74af17c7c643bb2353d12238272c14e209f3209d87bcc9e656a2fbc9d85602945f15d1221b8553c845d622f8fff87a32845f17b7060087974beee61cf0b6a87b5413aa15d50bc082104107a163d26718597ccf9e1fc33439830ec2a8e1ea705ba9211c190567cf8ba4858543bc217751e798791c128e15470ea3825542bf20bdb0fed830ec2c761d7b065d82eec2a4e3e2904bd831743a920aa91c055873e2c2a758f0562825548a9e0b8d37fb9cb64b3a20c3b041d8551c959d6acfa43185972959f0c010ba48314c8ee662c9064e822741866081d0f14875ec17b608bb0add822c43e6250312af55c33e2c2a15ef0b128783a819f08010b2e9a95c153216993bc185762ae9f5e572c3159d3e18024b4f0f2e5ed3e14ba5b4f862e85fb47ee54b4f855a98d0ae69f15d90eec825642ab25b4cbea7c30043cba758731c182ad42d6a6cc3047a5153e142a16150e8f830fc2fbe6e4f0bb985654127e1d252bc38583adc9f7fe9050a85684909e16af047c85854b89e093f1fa98583c2c4a09ef052c9795c2bb15c4f8b0a874943c4a15250b07827bc12de7057052c829c45935484f850a8585413720af933c7874943c4a15250b07827bca0ae096eb3c7c20042c2a093f28139f63c2c1e16250492827bcc4ae096ebec7da1cc1876083b0ec69583aeb1f0a15357b82be4aa1e498f0bef8ad34c8e5498fab479da3c3bbd518f8a8d82c6c13e617f30fc58272c2a9677eabb47c2e34f285568fa9479ea3ca61e1d1ebd47dca3ca61e578728518583ae51f530f061f54a3e2c2a08533ff4827e42bf2448f0f69830fc64667757217b5123ed11e088d2a058777ad11f0b49042991c3c2e4a1f25065287b242aa61f530e8f82abc2c5e44eb217b51c3eb61e50a3358756c3ea61e16aeb587d4c3c3c5e42eb0b0754c3e171a7b72b187c2e6c3f3609f30bf98546c3b962deaba87d884cbd25550f850a9a03c3a3e0c3f0bef824fc2ee650270ec69603cdb0640c72d7b9961c901e7fe92b07c200418020cd13a0782f7c8ace65670e93858ec2f7617310560829043f826a470ac05d03e180260c7056082c7469ae1730ac07d364c2c1d680f85c697fda901f1615041d830eca4e626690ff2885dabfef63f737fbd7accdae54ff784fc9ffa2efef16eb3dfb87baacfef0b9b0fcd9efde13e617f30f798546c3b9653f7b6c18b7aac7ef0c010f2e97accd0e60c3b0aa387b1c104e1f27377590464163a0cb50f7e8ef9c2dfa0c5d04969f9ac3c4e1f8d05ed878d4168e08c7052082bd482d55af792338fd4ad5ef0a150fe2820943d8a1dc5367b50bde171a42733ca19fddad9ef78f70547824fc19de161f0ef09df5af1ef1d8d387b9e50cfd66160eb87bdfddc84e609ef3beb825bafeef7b730b0757dde142a16150b2e8214c2e461f2304518328c19a60ad30f6f858fc171a7c773d9b8568415f24d370afc8dd6c3e5e49770fe282094111e427305ff525dea2ee4353369b545de142a0bff1b9385dcc1526155b0ead827cc3be61ef304559b60c111e58730f3d8b2043a9208ef0bd89506af8ef0a150b0a82b1412aa0af93f5b85684b3a23f81061d820ec3cf615470f939eedc111e4737050a82ffc2ee60a930aad827cc3de66d82bddbc28542c2a16250e9282ffc6e4e1773054987ebc3ab665d10ef98317414ba17eb0f769a6dccace17beb4dbc55343c9a17b10eea879243f9a3cf2bf5bc2004142a1615225b82ffc2ee60a930aad85d6c3eb609f304058282c3de61e4b05e58592cefd6088f04928589411de4f57060f512de2c2a1e250a928307c11de46d73cc987ebc3e5e6f372f9bceb3cdae56f379fc099e5c187615470f9391cdec7066eeabd9bc28542c2a0af9269b857e46eb61f2f2c1b82ffc84e66d37ab1b8223a9a6f0a1524a982ffc2ee60a9304128556c2eb61f5b04f98202c14161ef30f2582f2c2c9677eb3bd98223aac6f0a152f599b5ccd0e60c3b0aa391d0c17fe1773061282a4c2ab6175b0fad827cc10160a0b0f799951a886f0875065f9bd5ab06f0801050a85dcc104a0a930aad85d6c13e6080b0f7982f2c72d577d7ac398b202afaf0a150b0a8b8042de60b670fb38339c17fe0bdb061d824ec184a17c5053d820ec11f6088f047796a9cfde579d78f2e82c4c81860b930bc9827f4885a1e2d0bfc85d8c3f196ed78ba49159ccace57631eb459b5e19420a40a36bc28543eca54d6ad6bc2c4cc54e40c2a56bc5d242c2a177b0423878a4c9ae1de50f048bc3c3c265a64aa6bc296450f564d78b0a829943eaa77950ef282054ff4570d78b0a8568411c2088f0e9287634f34d6f578f9f9b55a9eaf7c570eec5dd5e17361f9b04f985fcc3de66786adabdfaccf34d6b57850a98d5c623209151b2d58d5e142a0899311d85c543bb16d57a5cb9e6129aaf165d0f2c8596417ba53c71fc68546ab2af0b13290c5a55e2b2609932e2b8fabc197a15d30f598588abcaf09cb05e5827cc1016175b0ac98264c3bc615e325c05a95e17965501040585e8c7bcd62579c2f89a04f8af4fb30aec5715e2cba085304e58772c13e617f30a8d87e6c7d5e4f9105ee5215e3d821584b82bd2a1c9d0d5057a5319e06c7b72460b2c3182f2c10160a4b279955e5e10e20c48b3cbc5d2410763367061d820a4626d4b978b0a87fa43b1a0a150b0a87edc3a7e0c9704af82afc2f6e154f0f8f822fc167e171f054b91c5c158a) (ReplayFast.packedGroup 6 0x159304c9826f411fa0bdcf840c58558e020ac50e92824951e01a0819ff99ec2c19dd80818600879743f8616d50f6a820f42c7a55870b2f63c063e7e8d010b5f9c33c2ade50272f2b9dbab8e03095f0aa7bb403f6030b49050a856943e321dd912238772c3f9217f30f728a0dba60316150b328f02bc60342730eef68c0611b60adb04f985fcc13960bf324cf67406a04e16bef680d28649e861ddee680c25942b518d01bfde82853ea030adb0bf99984baa0322573be5654062ab61d5b05ad827cc3be617f30b4d85a2c3f367c0b4d006a40610020a312acf830c3e2030801044585a2c2a961e9b0ecd87e6c14620c311d489f42c3a861e2325ac8570c2b027ddd294f6d80610021dd90aecbe8042d1617f30eb59c04bf40308010518972ac18619a018ea18748bd4030c0105208de041a1208a105a26c80610020a150b0a8597410a64ebf056282554dffe17230f918334c15a608f7041b8223c2df209e905b09317c3d260bff0f1285494183e08ef3e7dac004edd6158105e589bccda3db0018f7982fcc75b609f30bf985fc43f16154b2bcb8b682dfff32193e7f82234b03e0c3b041d8551c3e4e1e0f0f9f85edcb5fe0cd70b6b8755c3bae5787277f85854c3fe0a37281398444a31e574f20678235c144a1f56b0ffc58543c4a1525046b9415c3ead4eff8ad09b60c11c250270f6b9f53c146d5aff850a827a416c21d3f0b8f98bfeeeae57873bf75f3fe142a165d0429983fc3b060b830ebb85f5c2e1e1e23335f827a4173632a526ef583fe10020b49050a8585410a6797f0f9282294156e0cd70407827a4cafe42df0f128549415de0a6f05b09e06cf9f615810ff8825647c4d657f8ed5945acd3bd797f8bdb985fc13ad697fa8138f1dce23e48f33bf5585fe142a1615363f8243cf4fe17731ff982a3cf61615250bfb5e9fec4fe527f054787d84ba96160ea93fd409c444d627fabf582a3ce33e724b0b075b1fe142a09e936df901fc16c21d3f2b97827cc3de6151b046d9377c51124feea03fc28542ee60b610400858548c7e0b7f0f12854943bde1d6f3c0d9f3ecedd6158105e587fc410160a4b22c15b6fe142a0b613cdf85dcc8c7e51bf05bf5e6fe3a7e572f04f987bcc9bbe59dea8dfc58543c4a15250ef7875bcf9f66cdea75fd937c111a42bf365f59afe142a165d04298760c170617d70b8785be4cd8e3198a15fc275c3c1e17611fa65b2fe142a63d5359f5d2fe8e4e165caa5fc20041692573f0624821243fe217f10ac087ec43f921e4b04f98556c132615930ef19a602ae7f164b050587d6c1326729f0ac95acfe10020b493a9f82ac42d6215c90ee4875dc11ee442335665d4fed27e0cbf2d1f594fe142a0bc529f9935cc9e65693f850a8597410a61d8305c185f5c2e1e1e2304f482e6c13e61ef30fe29377a8c7f3ff3191295cbab47f0a15241f85a543d2a1e0f050a82f143a7e171f2c1f5b0fe3de60c0b04f98282c12d60b9b0f8d90fd2b07f09d73f2f8fd32907f403f04eb5c0fe18167cc931e99c29a807f6bdf0f075ff7e71661e4b0aa58752c13e617f3050582e6c16361edb2ed85af7e142a09e90e9f826342e3e56df1da48c0647e923f32a6efc7e6c18b617f305058312c13164edeacefd79ac2a4569df8ed585eac3f5609f30bf98202c3de60c4b0f4593b7e10925b5f062455b7eae5e09f30f798792c11b63ff327978777ae5bf7ceb216f95e1ca89542df85a48214c3e4a2e26b66fc2004f03630c7294185602c9bf154f0b8f874fc86bd58df8f938259ccb8548df8bbd8549c3ece695ab06fc597417ba72b3067e8a4d2debf165d398982f72eebf165d0ebe823f4a9061522bdafdf3ac17295b5f8400828c4186215411e0154d7e180216c1242b50d7e2f6e755ebeafc5a34e1655d5f850a83094e23e1788baafdb17c9fe21e0eb2afc211c2a4e3e29062e85d242c2a0c532939899a43ce62276bf2fc20041692168d2f198b064a9a640231a35828c43e9231a10a949a49cbfd216210ac087544b65a15f2b62fc32fc90bd4c5f8aad85d6c3eb609f304058282c3de60bcb36b55217e142a165d04299d67c3b060b83056f85f5c2e1e16f904f482d84c73e0c3f3bab8c8cc2ee6581f3339857fac73f168d0f1187e6c632e17f317ea8ee5aeb3f519f0f075567e16827e32b2cfc792c2a9609f30bf98272c933f0b1b35675c67e2d1a5ed2a8cfd2a7c2b420b61050a85b5c8d3e0a370bb98c864a04e6d82a34fc23843dae740b061d9607a953f3219220f5ca7e3bc655a0a94fc2d243f920d1118d085f44151a1d50a64fc20042a360b1b0f8d92a1c13e617f305058322c3f16154b0605821242b020b4905f8966bc3f91771f85a48285410a61e4b0ad587f243a5259af0b4587a2c2fe6080b05ad87eac75ed6d1f840082d24189208490b1085484f27615d90a9495bbc3b95711f8fc58592ced2209f3050587d6c2b266d1125c05d87e2cba5a1f0b259da4414167e46ad0fc2d242cba0c490424831c417e21fc90f25827cc2ab63db504c982f743afa39b8a20fdc07c13ad781f861d9ad2ab03f17490bbd8549cafc5701f850a827a4eeae57873bf79d5aca8964fefa95791bbaefdf0b49054694abc8dde3d1b382b8212493de31193b1385fcc50360b0b0b45967bcd64e60bb063887f24152208690be8567be100259af3517527be10020b490ba0855043f621dd9122387f243b9608692b77c5fcc2d1617d0a377c200416920a150b2e8214c82de1f8b04258312c149609f30ef985fcc10161ef30b8585b2c2a36099b068582b2c2d36168b0bd582f2cb0c61dd90aec9febcbade0a010ea0890cc113217590be885df43aa216230b348750cfadf1d3305ca575be1002165d0429904ec2b020b990eac878842d7a17d10b1182a442b860bb31883505be1002165d062482124a8de1ef30af982fcc13e61df30bf98332c13961ecb0aa5877642bb267af0ba08548473b660bb3d63551be1002707304e58772c13e617f30f2585a2ccf5e59af0b389a8baff5f080105a4854842b021d413ad985f42cf5f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb612ea28203bf5c31d3f050aa2b84ba8a080f04f49f3ac85bd8ae1aea2b4d83e5c31e5d0fe1830f43c7a61d4f170c56850102154f040082d2529c20ab10b58857243b921d77047b87bdd990285a10b1b65386142ac8e105ff857fc16fe085f5f1082a2413d271f13bab9dfbb91c30a155fb082094142aff610b1f9c9b49e86088f04f49317bfec31d3f43b06fd86142a3233061f82e6c3f364f4304f985fcc2e1e22570f798312c3b9609e9383961d863bbe0b49050a8214c9e86225769b085c943e4a080f04f49ed7ba6c31e0f050a827a4c5fda36184009fa1c2b024c9f3b0f6f587dac216d7221ba0203dac3f5610a9b8595d73425b22fab0cc8642e920a1560b08313c119e15cf0fe78755c185e44370f279e61c2b1e8f21045887cc4104ad72111b98552411527830e0b0f89842b42d66147308275c886e6d73049f85f7d4cc18e61841b910dcdae6163eeb30c5f5c886e6d73061f69986142a165d04eb910dcdae655930e8f8583c104a658728139c47ca31e574f6c30827bbc4c3f7a17630a7184b64617d756309751412ad9c61ad918775bd8c3657b051b6b186142a0c250b2e96c8c19ae5027388f96bdca31e6d830bab95d3c11aed861e8308f6e43c96244704f98272c2ab6e8810aec741863cba4c5f04249c1cc132615930ef88272c3dc609f306628236c3eb250032e2b7de86b6460836dbd0c28542cba085362d085c8c3e4608d3066982b4c11ee1fcf0f6f875742ca60bff05498556c13e61ef30f25b5684106e44372beb858fcdae6c32105c69db44111e1faf1edc823e498bdd5a1850a85be4716622274a80716862f6ee9a0c2d0c285413d25d5edcd0c595c886e6d730edb7a6863a7edea0d4d0db0fc142a0c2504f4983cd8542ecc119ea8548c3a4609f33e598546cfde1dea1850a8597410a6d4a10ec182e0c3da615cf056f857fc14460b9b0fcd827cc2fe61ef30f258312c3b96bca10ae885be47166a181061fb0a842e1e4f432ea270a86142a0c2518cc9377b79430a150beb910dc187e6d73619085c3c184a0af93bf5752866432d5215690ae2842dae44372671a020371430a154b908755c185e44370f2782e34f30e158f1fa48ed24422e8f210412926cce23e77eb34b59186c2bee0b4f39e882e3b1e430a150ef082095ae435af70afb65c86142aa3210ad0a6c84dae64f43051bbb48412ad9b21850abcc84deae0a3704129a8cbe643093f0f6b9564c2c1e71f134bf68c86ba8a8320e190c2e3488358321de9096c8c12adbd21ce9096c8c146d9d21850abb486184a697ed690c313c3c3e0cd7221b9161c3a3dd521850ab4484189e1e1f042fba484101e09e90612995fc85bde921aea2828542b424f430e8f820956c81d121ea10af08412be9c214f10ba0851042be21854793d0c127d9e21843a978ccd87eaf411c59bf305f481b621850a830947ea65027388f995fcae5e4583228d9377ca97e0c4904f99dc7cb3be15230e918546c133608db2f489a32c81a6320f2ad96f08612bee1814e10c285413d20a150fe29d5aceeae72df27f7750862b42095f05b0b860348434a2f590082a24197ef28104af8553d6041e8218f279d32c185e8821a2e592eabe043703f0b2e6c086142a08537360b7f042da61ed30beb85be543027df4efe0cc865d3823f4cf7e0ff705a5827fdf040085974ca5e0c31042882944a216e3c104f982e6c2a464ab106618336c3db60bdd0ef98282cc7a61f0b0ea5a6703c78308010f7985c2c3c9699c0fee0c2004142a0b730eca8ffcce31a652f046d8336c3db609f30ef98282c19161f0b0ea5830c410a20a514ce0d4a7c2b01e9c1843a8275c3ec21d3f0bdb82855fd826c3f0b8f97b4d838316950f62b3303fd830a150f4a876551a82eec1850a876547fe608db056d827cc2fe60bf3766079b066432da410ad087cfc13ae0a156fa082b142d2a1e950bdba0b04104ae3010b5f74b061916098b04f98282c18b659dec160db0fdf9830a150f62874fc2e3eccc0f660c322c12d6cb40e660c20042cba48cb2f199534d9682096b0ab5875ac2ed6498904f9877cc2fe60a0b0b658546c15961f9b0be58748dfe82095d0b5e827643c421758ffa0c5974728e7a78efa0c5edc3a7ef340f7a0d462c2c29af418400859743c96094b0aa5827cc3be617f304b582e6c2cd60b1b0aba9d2fc2a460b7d0490822d396831d755480855d3e6830a150b0ab45043ae60b730bb987655ba82085f28c5a3503ba83085335459d5ac2ba6728b30c56350610020b4905648747c9826d38175c0827cc3de6b6014ec08772c2f9617f3050585a2c2ed60a3105a0875d3a283c64140a0909cc2e3e5ed30eef605062c2a171f2bf5b9604ead6fa410457821bc9e861ef924076d9062cba4c13361f9894cc44e9040e320c58543a4aa040fd20d7b4cafd6093eed20c58542cba0853250c82b1412aa1d250b1282495b0821d8305c185b4c3da61d770aae85f5c3fde1e2305cd85e6c3f360c5b04f9877cc2fe60a0b0f798792c15961dcb04c599b33b08309d7050aac1042ee6085f0f7b82dfd4101b041c02085edd4081904185ee9dd7c1325a0418b5f85c7d6301804184298274c14ee0b7f0ef7875bcf3ea155b0bad827cc10161ef305e59906bcf031dab0bd5827cc2fe61ef30a8d8772c444e2deaf5c0c242c191609cb04b5828c4a2720a90e9c0cdded3b021ef304f98272c12d61dd90aba83264c1bd9d818400ad8042b021dcb0be585fcc1416168b0bb58a45bcb03858111139b0acfad585818f7982fcc18167ac904f985fcc14160b9b056d87c6cd195b181850a85dcca4fe57eaf0c0d172c9cd5a1818b2e8214c3b060b830ebb85f5c3c460b9b0fcd8316c632e09f30bf98282c3cc21e4b0eb58262c93521d74fd40c90643ec26c2b1c5997b4cd516728b30c58ffcbe503088d2c0f830ec10761547190cbb20413ad828186509bccbf9031f8d3f359bbac3dfa4118f640c5a342e3ef480e640c26dc9e861db6fa40c74fc2f6ef0810ad0964bc2a9e161537a1b54043e7e22274680a7403d103) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf7b18ba485dec108e16270a93ba2443c51c7b1865faeec411c21ddeddd8e06c56b628bb159d8857fc3e5a0c3ec5d8c217c3e5a1d1ed9d8e0ec42fbe093f7c8887b5cb50657eac1d8c7cb416feedb104dcbe4445931edb1fc88b06c4127e1ed72d41935ab6b63161560d885f7c187e1d1f049fa26c4afd61ed760988585485d61e2f0afc9ffa31363088d2d4187b5dc362d1310b57786c6efee16f53117706c63e5a16bec0d8c5854192616f30b8fabac33d6316150af296b5b5d6316150b2e8214d4262088d61588760c2f06155d0fae830fc6466ba910b4682e6c2f361f9b0beb827cc3be617f33ff4858ac56b615f95a4870ac63bbe0b2d0b46831d414eaf4b156587b2c6178662d2d658c585413ae4ff70f577d2c6cfee1d3f050a985ed766208bd330985fcc105617ab056dbbcc42bb209cb0ae5827cc3be6a531044d857bc2c2a1e2504eba6cc4d0e66b43061d8568c4c51ef318b0a8316414b209d70a9f857bcffd268730589878943f2a0c3b2d49898a37663f33126aba6cc62c2a09d70a9f824bc2bf246a6f998c28542bb209cb0ee5aea4413e617f3056187f2c3c560c9b0f2d8236c2f561623057ea94c4102616e510eb8a9e41729a531850a8214c14b21f6505caa24c42ba6200f0f618a9e42c458931850a8ca043f4a2186e898c585413f265d11f30684c702621ddee098d3fdc2d5d8131850a85974165afc312ea1827a53462095d4b188f6e481c6b4510f25658c61692085305b687db412a617530eeb9cc4ddaa19a31b375b28c43a7e3db8e518c59743c96154b1223827cc2fe609cb058d857658ba20bdcfe18f15443e7e0b490b0a8597410a696d10eec857655fa20b6d0fb68254c2ea61ebf4fe8855f42efa15590f2c8548c3bde15af05cd8216cea1e15e52061827cc1016152f061d856ac3f561ef9404867f46cdd6c5d137af6bf4610020a150b2e8214dbda266eb74e8b174417ba151b0e8d82c6c13e61df30bf987e2c3b56086b04b582e6c3d96166b056d8748deba21e750590b57442b0208b50ba085b0c3b1215d30bc29f5bbeba308010460828d3aba308010590822d413861758e2e8c20042cba16bd0ade87a6442367372f4e8c20042cba68e30a9192624173667f704f985b2c2a36175905ee82c842b7a1e74ef68c20042cba177d067e87564f99249890f3a823042b0196d184e58572c3b960bcb0be5827cc3be617f304058282c3c961f4b0e95856ac14d6151b04cd8236c2e960c6b0b4585eac3f360a4b0bb58748c2a46fd5122659677c511284d10461bfd455aa22b3b63a86134610020b49050a8597410a6ba910ae182af417661db30f3a82e54116a09210e90876243cd22be4ffa8c2004142a165d04298257416fa08c32e499b34c3cea1d330fa082e54585209e4e3a8c20042cba08537428a8e44100a095d0aac82df43bf25c9336698a23c3cea1d330a9987d0416821f28fea8c214c2ea6ad510eebbb546f4267fe8d6a8c20042cba25e90518b894412ba0b7d0f3a82d041469c55185a4858542cba085304aa854943c4aac5105b687db418fe09530ba9875bc3bde781b27718748c2a46bc5104e58572c3b9617cb04f9877cc2fe60a0b0fe5829ac1336162b063585a6c2d16176b3ff48775c4bd2e25104ae82df415861e750bec995641469e2518b2eaea4496b20abd390c879d378a3165d0aec955442efa6f5ed628e51442bddcc518f799f3245ff6b45184f985df454a994518b2ea66454b22e8510aae87d7575221dd96a4885763d0a3080105a48597410a64a6351809a38d1b2209cb0ae58772c179617cb04f9877cc2fe6080b0505829ac2a36099b0ba5831ac2f561f9b052585dac956228890e91a8e4412ba0b7d2e499b34c3cea1d330a9987d0416822c2919b968e462cba08535d488570c157a0bb30f599258c3cea1ff1045a636463bb215d90aac82564b69a7fe90fab696463de609f304e582e6c2bb23233238566647a3221ef304f98322c13960b9b191995c2ba323080105a4a9a4413961dcb05e5827cc2fe6080b0f2585a2c149625e905188b61c598e1fc90aa09e68c3b11a6918eec85764b8fad49120a96ea462cba09cb0ee5827cc2fe6151b0fcd8c8cc17b9b2918fd78ff8461e225a113e468a46142a1d89058285fc43b4a2da0ee48c58543cba17630532898a410fa6462fa48f64457121b491b5ab82cbba92308010b0a854943c4a176f27d987fbbf12316f34c486e246505216bf4c48c26351121e891adde8585351231dd96588857631123581f2d79830ec2a8e1f273ea77824617360b1b0f6d9132b01231749050a858542ef608470a9387d9c3eaa36b704d2878a4172a1da90f8e827942d664372c388c575dd2220956dd88c585411ae60790b1297514f3d5cb1184009be0c2cb9f3118600879742c6a1e350f9e829042da25830c188c285448be15d936c1826243de615f30ff9827cc3be6080b0ed582aac2e560b9521c1830143bf1f9118b0a82d54eaa5d91184c6a844332234123050a7a4462c2a1d55170082d9c3ece0ce705ed830ec12766ab2d088c5855e82265cb0eaaad045a421de11850a8214cf03676eb32cf8272c3b960bcb1c59827cc2fe6080b0a8d85eac3f36175b0b4985e8c10c615d32e49833942c465ef305ca74846759e1e5d058e831743c4e152705ed830ec2d8e17c70b938551df901cc11a66cbe8043bb1f411edf0ad046759e9fe1170082d9c2ece08e7067382f6c3fb6163b049d8791c198e1f47047d830042e920b1d065a8d3244ba60af50ff682904121a0ad10f1467f8618021e5d22e1830ec2a8e1f27377582c74196a612328b98974c3dfa0a4105508a74bb7c31e0f0b96854fbd7c30a8d78108889cafd58be1840082d24142a16155210855cc18aa1d5505aa8b8042de60b670bb387d9c19ce0bdb0fed830ec127615bb053d8791c2d4e0c87041d87c9c11f6b7a10446af5842df2168d7170964bdddc20ab10b58857243b9215370ebb823dc3dee85a12ea2858dbddc316bf0f9fbcb8444ae0cbf7d70b1b84a4fe5d4505b08243b8dc3) (ReplayFast.packedGroup 6 0x177b047d8258c3fb60c3b049d8579cf94e3730d414d008cd87e653f3f2f7c0a63e5ab620d814c285410a615a505ca85b943eca15d328c88550c2f46316505827bf26460e0a14d7e4fbf05e0422226c7e4c2855f5026c3f60e075f26142a15ff283685dcc1a065c4cc3e4c27f43c59fbc98b0a8314c163aecb10fce830ccd446081d11bb7cf26142a1df10b848307c3d8ab2f1058a876543c8a0aab0b55877cc2fe615f3788073726167e161560e48324c2de6170345f082854163a1f6158e4a6dc43d8a15ef0b8482c4c983215490eda9e8e363930a150eb982dcc3d2a1d956ea0707262e067d5357c4928637d931f6125d577b26ba8a464d25c29778b5d93084d064ba3b263e3ef6c9845fa9e25d2229f490b8185855019292c905628255555921f613ff48555b55930a1545f0bb0243ec2caf10bb9828db25936ad37864828542cbadaf10f3d830ec8b86b4c90eee823dc17fe17730412b4bc369931f615264bb0259f120a36d264c2004142a165d060c828642c321f8f0ba7820bc2aae08252ee37c326142a165d04ee875dc2bfe8be10bb9bf123019316150e929148dbe931d8d7cb867d262c2a165d042987ffc129eb2490649874948a467c730ec685c0d17c2fd4904698334c15a608f70eae823742ca61d53041b822b43fd6081b04f985fcd06931ef34e787f526142a1fff2ea2b6bc4115a0a7b0b3d879ec3fd6081b060d82f6c3fb60c3b04f985fcc10161d7b0b7387bcc2a3608db0b4587e6c1796ea4940a4875cc16e61e951160b5923029315230e9187d0c2c8667f30fce9f88d041217ed0b0998a0c4f9dd649850ab2bc43bb215d92f2e9ab3c3b2afa010fab9655c11adea498b2e940ac10a5ca499ff9b7505460208d6d924c2855b8921d770aff85dcc1a068be17e24c2854104a8af0ee24fb0242e068be15bc4b2124142a0ac56c24b2bc43ae60b730bb987654146e0b7f0f7bb7503b0930a15047b82ffc2ee68af0e424c28542cba08536d78879ec187645c357c485c8c3e460cd3047b82ffc2ee6082566786be262d7ecf89850a85dcc104ad008dbc4c285410be17730412b2bc34f1316150ad0bf22593121573062a879543aaa2e0105b385d9c3ece0bdb0fed830ec14f60c87041d8241cab2617034cc4957442ff2e9890b2e8214c129ed2890b6e85b4c3da61d770aae87d742fae176f78c487fbb33130af14d447a6262e12da89750072627a31217037f447c6274b22ba913b7574626ab26fd090bed820ec759e171d54847fa26129e0a150b2e8214da51216dd0ec182e0c2da61ed30ebb855743eba17d70aff8788c2ee608254a0476a2619e20948cd44c30043cf609490f9085c25b8121ec1130074a262f6e0cbf0b8f874fc13aeb4090b5f7f2262c2a16f30e92830042e9216150f2e8314dca12fd092d11830ec10761e7b05e38209c12ce51e3058eadc24186617ed04b187e744c521e27049387ef417b61fdb2d99875ec2df616e70fb8833c4b7b2542d0f14b70242f2a5c22db84c30042e920b67067382f6c12761e27047d87e743fda1e2904849ca9c19e208cd4140b702366131e5d0bf68258c4c520b930fde877342d99fd0986299564c3bb6083b1d6782f6c18761531067d85dec3ecefff106197942618a61dd30b0985c75a21255930bed820ec759ea9098fed830ec12621efb1664a0823a21316156f04830ec13f61de7246fa0824102a4c02ef04c30042e9216150f2e8209c12ce51e32a5396464172616fd04fe833343e9a092d0fce824243e421e270493b702417b61fdb0560875ec4f9e0afb0f1485e542b5182098ba485dec2a4e8008ee04c30048cb60be0f604c5c0dc011ac098f2e8758cb63a09ccfa04d2e5c3fadb409920c92eaba8134b97061b6502617360c5b5d48827cc141615d90eec87bcc3c96098b78786a0262e920a490fb889b8c1459b009a6ac85d23a0130c976578b7f03c01315d1221badfc587e180099ee987e73ffe317490b0a8314c3ba617ed21b987c743c521d6524536dfc63cbabbf10e9e87c3cab261ddb05ed8789c4051bbf18aa7b6fc6fd661e0ecdf8c30043cba0c530fe187c841942537ad9f8c2b042fc1d3f18ba482bc5a6022dd704a470fc62a9eadf1050a822fd95e21773407882a3b5be30a1504129c7c43bfe80f0daf8c236c15b6a30104f985fcc195e09cb05f982c6c5bd5d9f18f969bd5b33e31e5d062987f0c3d8e08270f538259c2f2617bd0541828f413fa1e2d049687e342e3a09630fa68b44b5de3174905c98599c12ce0bdb061d875ec16ce15270f149a56c14ba1fed05df76bc6d6b25e02cd78c7ffc107e16ad0adf72bc62f6e8af1e3d885c7d65e30cbf647874bc62c2a22a70fb087bcc106e09f30aad9c9b4c3660bfece78c552c7166f100d678c7fec3d71ccf185ff85a4c2ab60b5b0bad827cc2fe6080b0f798792c2d160bcb0aec87765e1e250a3041b723c63bbe1f3f58787c3c67166fa00d878c74fda1e38c7177b8b7dc43c1e09d74078c5854ffd20955285177dc63ec2168d2bf57bdc62c2a9b71044685a352ee209556bb8d28643c1d97718b0aa95c481624a18e3b8c585414ca4c632e918584cdf459b71deb8a8dc460323f491da488a9cc61ee37114948fccbc6e3276b3e0968dc62c2a393b04ebb9604e345bd71e2b8826e4ead630191fa48ed254ae2161520589f6f47e6649233051695c6ffd20956e2b8dffa572e2f9718fb08275b72e36a8b70b88783c2c2a40b135699f6f413aee58136158e2cd42e1e171e6288597342e3d2710426af9c302e337c90490879d37ce30c530f57bdec4ba8a0c3b041d879ec3d8e082704b3855243a921f8d0b8490654b7b254a70af7855bc186656a326b193b8c146608bd3e49749c63ffefc7128d182f2c10160c1b04567f1c6125e153f0af792b5c18761e7b28d98de0318e316150eaa82d545c0216f33a31874b5b0e25b23438887d84afd5d8718b4696c8d0e21e871850a8214c14b21f6573c0b7ec4444e1dd105e8857cc65021df30ae9824ac6e01dfb184299e06ccb3ede111c598578c8ba9)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf95986298774c3b1a9959ad1182c743f1af4993511a76a45fcdb159864b87edc2e3e3f4d0f8fbc16599321749050a8597418a60af90f9faa1642bba17bf45f082cb4111efc5905c9b6e642c260b131644830cc183e50d10f62878a41212fbc90fd791b5c3ec20c610eb0820dc62f670d6fe2cc314c85460a150b0a879742c26171d4bcc85e4c3f5e17bd674c827f42dfa28e95eccac6643f2a0c1f0f629c35c8dada8598f2fa2f843b1aed98f82cc797418a6bf99061990dcc12c667f337f982ef5b731bf998b0a879742c26171d0bc982e4d041217bd040a8a3a59d3197998f2e8584cc5a6179305c985bf42f7ace98edccc7e4ca59ace98f5ccc236c19b60adb04f9877cc2fe609cb0f6582c6c3bb215d91af5a1ca42eb1bd998b0a85c7417ca28e8f6ccf5a643c1eaec97ccc8584c162609d70fb08b0651ad21eaf0484bef23f3331e5d062985e4c172617bd674c827f42dfa42a358ccc30042e9216150b8e8a3a4c5a61f95040a878a4fb7a0af5361685c843e19ce998f2e87f0c3e7a7791054175a66142a1e5d062982a2411c21fc57a4ca7864f1e60b3b05ed85f1c2e4e5de37e4c82e4c12c61d63061987cf42e3a421556b47f2663cba09130b0987cf486e62c8933f97326618a61ffd544c7d267a932fc290f07752662cba0853118cbe2643b060b83258e7e266572e0b2d04ab8906417ede8998ec68795b513317930fc98584c8545f099841d85cec3cf60907054387b1c178e08270f938259c6432397b064ba3c65be921ddec78cc30042e920a150f2ea0c642b621db105d887adc2b6e1777057b82edce54e1e370fe2a8c6418eeb319a8f1ab0243e7a091343e468c66165a7fdb2f6960c6767d21d8d3c79b78643cbe0a150b2e8214c3e3e8be1608c85c8c3e460ca30569858fc111e08370fe2b1ec4165a09e90bdfaca44a3c69eb1060fa4864578e08ef6e4887cbb82330a155f0c87f143c1dbe198b8fa7863bc331d9f640c67866142a1f1f1fa6b85c517c2caf10eb982dcc3b2a3ff358e4b292411b60adb04ab82c4c13e617f3059682e4c13960b1b0aeb85d8c9bd59219850a82c543b2a94196a0c8272c2b960bcb04f9877cc10161e4b0655822ac1496a818ea0cd3d5c100194198f79857cc17e609f30ef985fcc3f161f2b05558552d50332f5b514872066142a165d0f6e830fc2e1eea4945f087f14165a0b9b0fcd876fc13e617f328f187bcc3b961dd90aeca9fa43fdeebe928c982cbb4fd30c013ceb822253d620a4105d7859046231ebe9840087fbdb922095922a885dbb67d30801050a8597410a60a89577487b743da61d9f0aae830fdd492aec95ab482e6c2f361f9b062d87fbc13e61df30bf98282c3d8a1ef30f2582b2c3b96098b0eec85764cd9a519333de8296412b22b3b05979564c175e15813edeb1dc41532176ed774c797c1802b3690aa487524bc061df10b8482c24121217b10fc682904a94e164104788570416e258cd7fb487c7c142a161545f0a2bc4b7b2f3690eb982dcc162a0c950ebd87dec17b6163b0add87fec2f0e17fb5074a63a42bf2156511f387d54cfea1d30cc74c2d2410a6d0e9045282bbc2c5e2cbb1f13743a610a615d35180857bb41d3165d042985c8ca479ff69850a8597410a61f1f45f0a2bc4b7b21d7305b9876543af60bdb058e9ba8ca5aa08bd0f71a2da419460ad3046e858fde7920836c5b4c5c7d9491f369bea28314b66d35593065f8fd355d921f8d4ed49529c3e3eb56904eb85edc2e3e8d68d6b4c79741226740cc6b4ebf256392d568dab4c5c24f3add56985a485d24142a08530629854fc2bde1ec551809aa2dc2e26c2b28d18e2cc9ac609cb0ee585f2c186209f30bf98282c14d617ab0fcd85dac3a4615237d34828cc3a660c3305ca8339c11ca093b0fe4823ec7ff5fa6984008214c2ba65c93046182f5502e1ca69e9348777b14d348df7e44b09a558d1d2698b46abb2558d248df6134c5c2418760907054387b1c104e09673ceb6b1a618021e5d062987f0c91be3acf061d821ec3cf609070f8387b1c104e1f270f538319c12ce1ff90fc69529d3b52f3a92a71beea43c4e092705ed87f6c16ce0afb0b739778c1866081d2a1682a0c4c52091304fea67c4895a0a490560856a3f7531749052e83174103a0aa904a4a6a24105a6b1cf9d4c5d2418a6c9a90f149778c18661d7b05ed8789c14ba0cb35ad4676a618021f1d04849ca9c145a16c1336b6d6a618021e5d06298297418ba1f33131482e4c10fa082d0f429ca9c2d8215f0e4d4d7dcc2e9189a984299cd3dd0e2de1104e58772c2bc61de304f985fcc2ba6ba9104cd87e6c600daea98b46abb24d0daf6a99a0cafb236d535cf36b54c2c0d2d53d91145f079aa62c2a16f377a071aa64d0215d9142887964b699daa984008280414e2ab28d554c20042b020a910f1085f43655317214df874aa6193208993bc178aa62c2a1fe92f9b70aa6142a16f904f493b7b795362730b0a772a62aaa2e6139f5823ec1876093b0f9394b64b1be0ce726f1792a63f1a0c010ba4832d4fcd65173379982c4c2e4209690644722a62dfa1f3cc454c30042e92161528b9831743da216d10f138249c14820bdb0fed85b0415821d7b057d878a43fdacd00db94c270416e9d729fa48a2f832e532e010fb39654cfaa5c7298681b67c30e5308010b2e82c843ab21e750ade82f7356530a094c8872ca6142a17730681aa68366530c530ebd82dec11f60bdb0fed824ec3c4e15e7067382e74f94eb3090619734a62c429910c694c200524520b48da94d74bc899650cb06189162c1461c5298aa78257c3e3e0b3f045f87abd54528929411485afb125316150b79bc8a4142a16150f2e87f142e06588b38cfa2bc4d516092f0596859542aaa2e6139f5828c42a7e9c290ebd830ec1222262905ed8259ca3c6087d1644ab3c354530a1538d187f14e515f2298a9685c0d5051d22985e1825cb24531fc90548821a42a829910c114c340de051fc298596854fdd9625a22ce14c285418a61fc50b81a3f2502620b2d1730854fc16f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d3f0fe2abac43ae60b730ecab29237a0be1050eec77417da0a87f8ce82febe42caded05864b87634cabe0c3b041d85cec3e4e09677702a70134a0b0a150fff874fca3c6a105045687fdc3fd60c1b0f62827cc1016e1710a8d82f2cd59de105ef68bae63420b16150f2e82c4c818679d70f84bdfe55de1ee05a2b39959d35f21e270e9382f6c2c761d7b05a38231c174e17bb057a9cd9cf60e0b1d4afc8783411a21db52d939bb5b640b088d0b469957c1876083b0b9d8209c12ce0c977602a70162e068be0f602e301494325593453463017a80af4058a9f82cb43c1dd405f2029ffa413ade405bc799478c18021749101482c743c4e0bdb0ebd82d1c118e0ba74afc82bd42e420cd1046882904f60e6ed70f14827043c1a16132a5387fb4ada60bcd4cf87dfe62bfa09630bb18cc3c41c60be52bb171fe6151286f8c3fce6fe49be6655eddfcc74fd4bb28a68cdfcc74fd4bb1ebf984c69957c528e0c3b0f938259cb1be52d931c187974bbc6091305b387cf417b61e7d0f1382dd42f9a0c5cc6fcecaa41801f5f9840085a056df20896cafcc300558f268fb59f8717e795e28be0c2fcf67e4d5a60b030b5f767e62e921615477c8253d3df2def92ea2a9764f3d67183048485e543c525ed50ebd820b4a9f1def9ad418275b3df3174904149f6f5cdb2509cc77cc26357951f6f986739178b6df30875557c75be618a617ed0ff6b26a41865c6f98668babe30df30c6d57647ebe615125fe91135b82e335f3152d2ef17abe63b1a1f30d57cc28541926177306818253c142a16150b2e8214c3ffe1d3f75bc82c8c2e461f23046982b4c10ae0c57047b82bdc3f9e179f0f6f855fc13fe1d5d046e8594c3aa60cff7fbc8223c2fd2a0f9041b910dc2a5a9729057cbb02341f30a150b7c85a35d171ff79850a85854184a1f2d10d29c9b4d58e155b05ad87d6d17c209f30bf98282c3fd21ef30b458592c106e168d61547ade6142a165d042987ffd02f209830f698765c2f2e1d770bbb8573c3b3e0adf0b3f87bfc2aba1f5d0f2982d4c3efef9790b87830943e5a86793ae385be42fadf979850a858542fd291790ae8910dc2a5a506d4b94b462415f2fc48c8bcc28542fae16f90b46b7ce302f3de79059fbe9e4f309de79850a82a24184a1f2d433c8275c2df2168d04f485d84192e40232768b2ca30cf315d163947e9e6142a16150eefa49e43fd217e9040b858dc101e09570b7ca61e324f31f1f050a82be5b8f1c2798ba48314c2fda1fed1db1771e63c1e0a970fdba91e358f31731663cc314c2b7617bb05ed858ec16ce1d273da7691e77d720abf064b85c7c2f6e095f743c661e62d1af6a8f43ce16e5cb72152d0e96bdaa418020a150b0a879751b72adb976dc824642a321d190ee782d3c104ae009062a8795416aa2e01169e82d9c2ece0ce705ed87f6c12760a7b0ffd8281c11f6d3f1580482e3c2b42e17127718548c3a461f430b2185de41572158f71b887a3bdb73aec944dc6b6e62bae1d574764636e62c2a1d557004ad2e55d9215d6f2dcfe2e53172f6a90feb616e62d1a15ad0aa7822fc142a8be160dc82095a1e189b9f0dca2f851bb21d2d4b948575bc3730bbf0e96bd023837308bf1d679564c13adbeb984468325c157e1615045fbd2e43aaa2e010ece8567416ce17670673a2f8417b61fdb049d874b42b8e1fc7047db4ae53972153762ec821dba5730c010f2e85b543daa15d5041e8757c3d9aa80943ec672e75972154f7b646b2e6169e972957548575be973154f525c6d2e6142ae0090412b7dc43aada4b984afb62e42a5ab8b8fc5cc5744972db8b98ec6afce3b173aec956ec662e62b5a8be0f45ce9ce41526155b05ad88e5c13e617f30f30a0d23c173080105a482ac42d627d5f0b2b6fce62b5ab020ef9cc59743dba09dd061fb5f241a06a1810426854b43e5a8ec90b8769ce62a5a1f2d2236abb24111dbb39c2c08c6c56a52151b058d827cc2fe60c8b0aa59122ba6738d290fa4854a59a52e3c0e19cc2c4c2e12d538fe9cc7974162617096a9c9564c2a92dec9053d9e8e42bfa7bc2ea9cc79743bb617db211c82f6c3fb617dd053d8599c190edb9904a482a14885989399da48f6e4142a08533187a10e43a461523186082b0d5c7224c10e99aea4464b9ae3984298574dea02461cfb1cc7ffc2e7e16150ff485fa43bbe09d70f0796a0c58321f616294668e62c2a1e5d3cc2b5ca42eaa73eb1730830ec16f61f7b041d8551c3e4e1fdb0b1d904bc198e1f47057a832d4163a17750f0687ef5915194398b4eb9763c8731e4b2a3e8552b8873169d6914610e63b567bf70bd56e0e6151aafc8ec1cc28542ee6b7d8f41cc2c0c3bfda8398b0a85e742eaa0b9cf81cc5cb4e23e5027040082854db06518f3f4385604b43e16e906748f6e4f2761e4b1e52827cc54b1b7d98b96b9f64a04e3198f3ecc5cb4a04ea360e3ecc2c749b0d87d98b0a82bcc5c02159d05b382f6c14f615c70fd3875242d9a0af1057164f662c2a088d41ecb0f662fd21e0ec1ecc783c12be154f2e79a5aa33bb31ead27137b766886e1656d6ecc340cb3fa8be0c6ecc340d17c21f2d0e96b80242bade5d98f89824b34bb317b742ec717675d921636c2ecfc264187609bb0bbd827ec2e8e0ac70b138549c3ece1ee70ef3ac5642cce1e670ab38759c17b61fdb0b1d824ec3bb616c70be385c9c2e0e1f3b0abda9b65cdb317031fa669b66192e1f1f050a82be43f6e3f4d0b8f8797d17c21f3f065fb8b642b4208e133ec8783bc5b3e0d926f1a73643b1a9959058e85acd7ab19cd986008797418a60a89576499c9c3f1a9959058ebb2c43ba61f9d0616858b4e0fa0bb50eda87fd42e120a410f9e825cc2c8208bd05b1b8d63c1b30c010ba48797418a6f959061985acc2c26171d0fce87635d962bd590544abb24e0fa1f8d1b5b82aa47b16162d0ea487fd4176a1db50b84825cc14821f3d0b2094d7c117ae359ac66977d56be276271ff99804b7ab30a150b0abd264f1e61e0f410487f150362081505b987655949209730f84828343ed1) (ReplayFast.packedGroup 6 0xe8e50ecba63942ba2168d50c066396886e17d6f472fe2e511ca0c9750726239610020b490e9f82ac42d629d05251368396135a9c64e072c2c6df94980e58536b9593fecb0d0f0b36b9593becb17490536a3d942c521f9765b263d97b6cafb6541326dd9610ea096d65b265d963ffe08ff057f821fd16ca083efdb2c79fc3afee564edb2c7ffc3d3e0b9f0fcfab59396cb0abf45b2e55942e3e1f3f050a82be5fac9e36586298549c3ece5b4f1f147f596152e0c973cc287eddeacaad658b5b8213c123ee564fab2c253c3cbe17b76cb265596131a7984f2b2c2cfd4acb1f1f5cb2715963a7e0b03781c7e596c0e61614dcb2cfd35b2cbca650544ab9943bbda965860085d24cace95f90f138249c2c6208d10ba882f6c3fb646470ebd82bec2d826ce30f146b9962c2ada655532be9942eaa15550ff4af1941876740b24c1a68e3f4cb16156b54b0993b4cb0a150ae8827a50949aa65f1548275b94cb161561ec8777d24ca5cf30f0764997ad5216bf73548783b84cbf8910b5f60996142a177344326f1962c2a175539f5671963a7e093f7c328ffcc15b617f305f982c6c5056f8b9051b85a346362eec0fc32e6194146e170337ab661963a7e168d1ccc87d851f918865850a874fc2ae61e950eca8ffcc11b60adb04f985fcc1396096b0ff582fcc163616bf47d2c22fc157e2aeb50d2b7694db0653f72c31aa2443bb215d93b49a4695074aa3a5159d87b5c2dae08d70faba8294456e6b4ad1d2c74fd814ab1c8c1d2c58543fd22d3b50227769643b216150e9f95e1df94a5e5d3567877642bb253f70596822342d1a769348d28aced408a08550ff49cfac2dae08d70aeb830ec1626ff24c8d2c2005a552165cd0d2c20042cbac6a5735288a9df94a5e5d3567877642bb22deb0b469da4d408ad2a9159d79a97894a168d7e5271a963ffebaa56252a0a93754b16153d858889d46023f4d3b49b0a942fd273eb0ffb8583c141e781f0bfb70a963ffe82a58656a2f83f94b1d3f115385764d59ebd04f652c28543eca0a59421c8ca0506220b9504e58569413e6b184e252ec2942c2984a5c85282853f14b16150f0787494152e9bf8f452c30042e9215b10ed89ca9c3c6db0a58bf487fa412ad90a58fe282d855e49a0a59730a8113814bb8395dc260296111a9bf8ff92c797412ce5919234985e4bde4b6ff10b116bc96197e0c010ba4858543a7ef9c50446b649418aa1e550eaa82d542eaa16f31700823cc5a7a88250bb387d9c11ce1fdb061d858ec198e1fc7041d87d1c2d7e0b036c1cb5aa42ade0af50a9f82c74196ac7d91a6485c8584f20a4104b494d7c3e9a6f32ec92f3715104a16157d128b9843bd273eb0ebd82dec3ef60c3b05ed87f6c2c7608270f138331c3e8e16bf0e9f82c0db072f025057a854fc163a0cb50f06aa0e41786c278fd12c74fcb03e3acf061d8551c178e1f27491285afc1606d8390a9f648973f0a9fe10b5f830043cba0b0328b982c74196a65670b908789c14820bdb04e085b04168e08c705ba82bd43c1a16fd0f9e85ef42b9ad6f905e1b80943d5d88258402bb313e04b0b034d1c82c75e7899025b9f59170bc04b0c010ba4879743f86083b0aa38209de78a0c5d28b98789c2e420bdb052085aec168e08c705d38590413a20af547628e66c12d21e0d0b7e857bd287217c2f9e2c58545cc21de905bd87dec3fb6163b0f5d8331c2f4e1f4746fc82bd413a2c7d8e6e2c5855b952f1c52c0f830ec107615470f9398e0d338a612efce2c74fcd516750b68c266716b03e0c3b063d87b1c104ee4a8f8e2d170c1876083b0aa38209c3e4e638335e19159dcd8a65670f1382f6c118e0ba74762c3004163a0cb546fcadca41481e6c58b0aa2b142aaa2e6139f5823ec1876093b0f939637dedf252d8c562d6bcc8b864567061d9959c2a8e1f270f1382f6c168e08c7057abcc448de5ecc5d5a2874fc3e7e7b0b1ff9b9314111ae6d93ab5793163a7ef8c51ccc8b0643bbdf8c58e9f87edc12be154f0b5f82c0c3d5ae43951229d5ac7166e8714d1ca4f642b42c6a91e8d8272c2b9609f30ef982e2c3f961d2b04558276d60520bd95da2ac614d2a221670628b6aa3768b0a150e9f82e942f465e50d5a2c7edc2d7eb6f90eef8fd343d5add450b0a8783c2fd2095f0aa7adaa42d7ddd45850a827a416c20a150b0a874fc3f6e095f0aa787cfc3d5e16bf3d85b46142ee60b031fa6baf85cfb289a90af7a68e42a7e15e5058ebe914759e8e451700823cc69921767613c87f6c3e121ed10f7d87da31c8bec454454824bc3e3279930eec94644139609f30e957e9162c2a17551730877a43af60b7b05ed87f6c3c4e15e7541cb09e43e26c438d122c76ac2f5609f30bf987bcc2a361dcb3e4e7b1162e9208530e9f87cfc3d5e16bf3d85aee14160696a90bd19a1f42ba6456732b38789c163a517305eda22a43da21d7b0497878a41252fb00d022c253c3cbe32197fc2c5c7c12bedf858aa7bee133f0b0b6764d482f6c3fda58d0c7c2c74fd767238b30f258552c3a9609f30bf98282dc121fb85c142bc613770b080105a4828542cba1d3f058a8325418463ff377e48236c19b60adb04f9877cc2fe6090b0fc58272c3e160bf3058d857643bb2e9853fd7a64442e8215810f10875642fa20bdd0a94832655551e985840082d24156216b14c887c617d7f21dded8c2c74fcf2a1d18585a4874fc16c26a8b0518830c4e516618b1ff9a1a1455d6151b058d827cc2fe6090b0fc58552d1a5231a10a94957cb0d0b080105a4874fcd856e17166088272c2b960bcb04f9877cc10160d0b0525b4ce3450b1d3f70b8a24e3050b08755902b5214192eb485464285c0c3b1a5b56c642c74fd77f285f8da42fd0153809d4858426b1fe5ba0ae0850ecb875dc2e1e17030470a6fe4759e655f061d8241c150e1ec704138259dbc31e085864ba5c142c6ebf050fb0a95c37e0b170345f0a6fe4cabe0c3b048382a1c3d8e082704b3a94132e0b08e10bdb85c0d17c29bf932af830ec120e0a870f638209c12ce51e350829ffa4142a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb5854ba78d43f6e094f045fb1ad4f309a6b58412af8d38d6b0b3f5d5a61ad7982a1773646a6ead62f6e1615449a8325d926a08755b7c85afc2de60abf050a874fda3ca94b50f4a8ffcd10ca08db056d82b5c13e617f30b468272c12d60bf36072652d63e3e1615599a85b5de16a0957625287495014a0a154534b2bc43d8abb10f85ac585415120b2d0aeb9068d204a0c3b0b9d82f1c12ce4ff1479a85554f1e608e140d863cd62c2a1d3f28f182384f1e6caf10474877a45cc20b7b0fed8579d166a1757514283235ec718b35cbccb09e56651b335850a874fc2d1a242b47c2ab4d412bedd3504f4b4613ba6b16155a9a874943c1dad3585628257c142a1fc55a9ac58554a6a1e0f0bf4be2934a6b161561ec85855ff0ae93505fb87be43bede9358e9fb29a59b91c935855fb1053126b152d064bb44d3626b1773774a744d7c26a0875508a784d7082a0a6d0b369c7c57a2abe35850a85dcdcca99e358ae8828543a7e97d50ab985dcc3d2a1d951ff98236c15b609f30bf98272c12d61feb05f982c6c3f6e16155a1a8253c886e152d3cc287fa42d7e0c970bdbb70d4167e8fa4ee1afe594454e15d90eec8d7ad234a2d3b3a996d0d63ffea835047f82bfc2b2e097705678237c10fe083f65b2854b5d829a835b6d9b80d43e2e099705cb8295d2bca0896f01ac7975bfaa153d05bb828fdbeca1dfeefeafdf559faa8415053685afb9fab8f6504efb1053efab09b70b3ba9c543b6d97d58400828542c2a1fff7cea87a04196216b704db859dc12ee0b77067b87fa587aa1db705c6b6c548fd29154e1eac28542c2a08755b7cbb7643deea6550a9685bcc158adf850fca87f143d8a1dc50b1b822ddfa721736fceac30042e9216150fffba354188215b10ed882ec418520a290bf3874dc2aee1f770b7b82e043f021fe9626a821d56df2f8b904fb854b42de6fad57452879ec18761527744c900ebf5ab0a15054482cb418ee1fc5744c87975c6cacc79061d85cec178e08270f938259d663216150e9f825543c4a15250bf0832dc3e6e08e13c0d9967c7b72eca5637c82cdb89ab0bb76d8a878ddce2a0a150612b9953d1ab08bf059fac35391ab1fdf6f4abba559829b0d5ceaaa4554158a094f0b0a9e6143fd20c975eaaa10556df2a1150a968257c2e920a150b0a8314da6aa16a50f5287e7c18be16f30fe287b143b8a0c0f0b77859bd86725593058993113a6ab16150b5f85bcc157e0a150fe2b6fc5aee1bd55843a8895d26299d5584468325d52aa0ac504a79e6142c2a1fe905c68777d6df2a1150a968257c2c2a16bf0b7982afd37f1a9558fffa99556df2e655056782e342c9d9155d0aa8253d6ca9a155840087ffc190217170f8b8565c172eba555b7cbba55ebf2db15040b6d9562f6ee655045fa9953ccab0c936fca699577f2a17b70aa787c7d74ab79850b0a87fa412be0abf064b8797c2c2ad05504a7b4795b5cae0550b5f85bcd8bf216152c0f97acc187655930b9d87c9c12ce1e0f0596854fc405245670f1382c7580aa0bdb6fc29778c168e08c705d3827e43c627b07136b7415610ead715702af10542a5abd14e02ac585412aa0a5554b26fe563b1a7984efcac797d6df2095f5bca879dc3cfeee956f4a6de563f6e1ddf0b2e8797410a60c530e9fb1654a04e711f5acaa365410860c430fee828f43d5aed9536c1bc0e5f92a3db938399463ceeaec5e5262f9a55bdb2bcd9504c6be6539b2b098d78ca63657dd2a9dd965b26d6563ffe08ff774a82c3c175acb64e2cac54b4117ecb64fccac7f0c196a0b1d0f068231c17b61e470b5396e1be32b1e5d06298210c18861f0f27a1832d4163a17db292587833bd2b1d7f478a87f7bdd2b0a150fff83095b52a09970fa785d7c10fe167f0ebf87f7dcaca1fad62b2826fbb52b1f3f0fffbca54149e0acf538a8593be52b1fff404a8565c11be1d3f0581bc0e535e29764fe4ac597410a61e4b04a58552c488e4a6304f9877cc2fe609cb05cd8296c2ab6095b05f982c6c2bb2a891584a82574137a16bd0b49927c42c45b0958b2e8214c17ba08fd0bbebbc942d2580958f2e82c0c192ec8150a96b1054167acb650f1f63c56132e1677064fb1c53ae2b082f043aa5793ce2b9b1504fb69c563d5acb64e38ac7ffc3ceeff65043f6ec563d5aa564ed8ac59b596c99b15860085d243ffe0c410514855dc14da8b64e98ae57942bbd93158f2e85afc14dafd15059eb2d93fa2b095f40726f4563ffeae15043aaf855aa2a0cb10abbbe2e5fc2a1e56ea8ac2004169216150fff874fd422a0ab10b5885adc2cee097705bb833dddbb2f8b94472bebe517c217e90b1b68456f30ad1e56a04bf8562d1a86e4df0ac20043ffe0c815b728565b5c2b0c970bdb8553d082a1fb704af858543cba0c530fffb085410860c43047f877fc2de6d215667287f5c3fd20b8d3c23748562c2a1f0f0bf482634f08dc2158b5f8314c3ffeec150fe9a579415fdec15e60ab20556829cc158fff821fd01ca177eda0ac5afc3ffecb655bb2829b4161dc41584afb9593082b1fff041f8597c147e1fdf05db878fdedc9c8158e9fb3394af0e97e53cc2879743a7eefe5059e85ffd6df2f0390f1f8bf3d96c9efe5e8f2821d56fcab1e504afa95936fcb0c5f61f2b37932fcb1fff0649aaf942a3e1e9f0fcf82b5da3ca44370536b6d9357cb1fff49f282bfc186ec3e5221bb379327cba3e572f29e61347cb798561f2c58543fd21e57061b828dc2daed1e5043aa03939bcb1e5d0b5fb9794167a1e3f4af2c29b596c9e5e5c5f0829b5a3c9c5e58e9f8236c15b61edb04f985fcc14161f8b04e582fcc3a9677ead8f2f15945f9dd1e5850a858556dca165f051f82c7c3fbe1e4f044bbdb942df21ed70ff4b6b9517c1f6e5ed72a95936dcbf8b904eb828542df2168d064ba1b963a7e1f617f60a3f23b5cb152d45728747d6df209ad042f62b9664320a157272876dc187e08975e72826b538ca0c2538636f396142a1d3f1f85a71942ee6fa78e672c28543a7e09e905b087f14c5fef9c4f272c74fd6df2) (ReplayFast.packedGroup 3 0xa15190cb2ed43c7e0c8f0536ac4d42ffdb8758f36859b510ea0c3f0f1f8e665a3c98875db7c85ffd7769b0758fff8260c19be09ff047f8285415f28eb575da828fc14dae838f7dac22fc2a9e1fb70fffb1ed43efe0cff0faf8237dd76a9764e3dac2a5c157ebbb4fddac5b7db769bbb5990cb2ed3b76b0af965da66ed63e7eebb5850a82be57369cbb5eeda8265c2cee1f4f05af85d7c2cfe157f475a85c0c142a86b50fef776d6129e0cbf0400b16d42d021f170ecba3ad42e0608974af282c0c14adc5b58f9fb66d43cbeb9b58b81a3ad3b36b080168da82604136e1db7475a82c0d2bca1ef6e8dac257d3d6afeb5052fa9594135a3998ff5aeec5596ca0a6d34c167ad71d6a0a5f698aa9ad41429)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdbb4f4bac5c7ddf6a152d0aa782a5c18021749050a87ffd54ea0c41051485f9c2b6e15770bbb82bdd0cea08750536859b413ee1e370bb98309415f20b035bca619d6142a0bb70b81a3ad5f17216f90f2b6a9d6142a1fff583aa49d41646dbb5067f649d6142a1fff663a87dfc3ebe0af975daa3ad4107e0b030ed685bfb98eb0a157ddaae1d5376a) (ReplayFast.packedGroup 1 0x50a87ffd6aea08190f0b874dc3f1e0acf04e785f3db769b57585a4828543ffee9750658857243fce153704bb82ddc19ee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 84 ||| pos 102 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 84 ||| pos 102 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 84 ||| pos 102 ||| neg 103 ||| neg 107)) (b20 : f 20 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b56 : f 56 = true) (b84 : f 84 = false) (b102 : f 102 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 76, 86, 113, 168, 204, 207, 215] := by
    by_contra hno
    have : (neg 20 ||| pos 38 ||| pos 43 ||| neg 56 ||| pos 84 ||| pos 102 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 113 ||| 2 ^ 168 ||| 2 ^ 204 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h76, h86, h113, h168, h204, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b38 b43 b56 b84 b102 b103 b107

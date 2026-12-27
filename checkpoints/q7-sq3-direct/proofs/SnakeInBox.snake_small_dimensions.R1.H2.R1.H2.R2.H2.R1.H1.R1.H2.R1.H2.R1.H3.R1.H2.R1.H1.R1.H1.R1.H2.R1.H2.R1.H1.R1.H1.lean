import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 37935634358277) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 40134925950983) (leaf 22541129293829)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 112709673787525))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269272494218) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 88520954929301) (leaf 119307280507029)) (.fork (leaf 88520954929289) (leaf 119307280507017))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 88520954912905) (leaf 119309428007061))) (.fork (leaf 119307817394313) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))))) (.fork (.fork (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811120685952352403462))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 31338833174537) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128104447402121) (.fork (leaf 101716168319113) (leaf 128104447385737))) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))) (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 33538124849165)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))))) (.fork (.fork (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 103915460010125))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 61026049810471)))))) (.fork (.fork (.fork (.fork (leaf 34637770743823) (.fork (leaf 34637770711055) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622121) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (.fork (leaf 106114751783081) (leaf 132504104607919)) (.fork (leaf 106114751766697) (leaf 132504104607917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 33538661720085))) (.fork (leaf 64325524299813) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 65424633258023)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418967)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))) (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (leaf 4362592305)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55530505150469))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 98530627489893313900199942))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 57729259987013)))))) (.fork (.fork (.fork (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125765) (leaf 110514274869385))) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59929625469003))) (.fork (.fork (leaf 51132458688525) (leaf 51132458639373)) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (leaf 121510062301381) (.fork (leaf 130306155323589) (leaf 114912724033677))))) (.fork (.fork (.fork (leaf 130306960662733) (.fork (leaf 121510062301325) (leaf 130306155323533))) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130306960629901)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (leaf 52232104501263) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609573945487) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 53331750412365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412361) (.fork (leaf 53331750412305) (leaf 53331750395977))) (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 132505178595533)))) (.fork (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145))) (.fork (leaf 132505178579089) (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (leaf 64327672045637) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206597) (leaf 134704470204565)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1777753) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 53332555767885)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (leaf 53332690051153) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (leaf 15504007331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 65427854647335) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (leaf 66527500738601))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 132507192107185) (leaf 141303419363561))) (.fork (leaf 132507192074417) (.fork (leaf 141303419347177) (leaf 132507057856689)))) (.fork (.fork (leaf 141303419314385) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511223) (leaf 66528440279095)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183))) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393817) (.fork (leaf 66528306077785) (leaf 66528306077753))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (.fork (leaf 4260159) (leaf 4292927))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))) (.fork (.fork (leaf 4260191) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4260199) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4424077))) (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4538769) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4506021) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4440509))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (leaf 4456897)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))))) (.fork (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4424153) (.fork (leaf 4522457) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4489695) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (.fork (leaf 13691347020) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))))) (.fork (.fork (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))))) (.fork (.fork (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (leaf 16107462768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248)))))) (.fork (.fork (.fork (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 11677687854) (leaf 14698266670))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (leaf 117661435084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))))) (.fork (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454)))) (.fork (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))))) (.fork (.fork (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (.fork (leaf 136355548954736) (leaf 16643981427)) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff966589a6adc9445b517298ba1e8a47039c01d580ee40f8207c323e28b9223dea1ffe5ca403f73735cba0a5d064397039d81d257326b9f9740a1d560f7207c5dcc9ae7c973d51cbe074c03ba03c0ee5d4314c1d9c0faab9910744076303e881fed72eab32c4d3547cd1725116d45ca62e70173a4b9908eb207cb36b843e4566589a6a8f9a2e4a22da8b94c0ecf07e9b6b847ddd66589a6a8f9a2e4a22da8b94c08c7075d36b843ad566589a6a8f9a2e4a22da8b94c060c074503b1c1df80f8303fd03f3db5c43ede0e800f7d2ccb134d51f345c9445b517298b9748e5b072f81d100e900e7d6d71073cae53172dd1def6fe6b94c0ebe2e5923fac235b6d2ab96011adb94f5996269aa3e68b9288b6a2e5303f8c0fccdae20fb55b4b47ff967983fa43ffcb32c4d3547cd1725116d40962039803a681dc60ef6077d83bf91e040eef6d708eea877901f301ef9723e1f345ae20f751ce56cf303f681944d9962e2c2314c19560e8f074901d981d9e0f0307c583fd81fa6dbaa07dda29ed14f8d996269aa19d8b8cc1fcf46cba33d81a2e10fb2dad971b90a0020701e3d0a7b6ccb134d50cec207007cd03c79168d421614f68a7c669aa322c0cec0f9a028c02a1c0a38051a051b83c790f6cdc381eb5090e453da29f11944d996269aa322c0cec0f9a2e09a16e816ec0e8203a103afc1d840ef707bf83f8c1fd607e66dd501f69b86c85180543814700a340a37078ba3d9d1eac850029d44dd6853da29f19a6a86762e17213e80a0058c61e2f5c286d71a29ed9a6a8676054558c6853da3c5d12b40a7b45d3b34d51916067607cd02e89a7500d7d46bfb5ca419ec0cfb033d0358c1b340b462287528aadfc029ed14f8d996269aa3e68b7f88e6f075583ab81dcc07c203e303dedb7908a87028e03c390a00508545a303e68b4143ddab7ea87480767046b6da5c243d092c0e930401229ed14f8cd354645819d8b79085180543814700a340a372c3f96f7d103c0877039703a2c0e648e7c428002d1eb934100114f68a7c669aa322c0cec0f9a077996f3d080c0e5b03a20398d1cf6d76e42805881accb03e68b69688c7076303ae9b4301d3a235a0400448723ffcb32c075e2dd4a21dc1cb60e5f073783a0c0e88074643a40100812240e7d6dd501cf1b6b60e7b453db34d51916067607cd16eac168d5dbab44534d61f356b861fbe0ef30e72a328db3cc5ba1465f83a2eda5d6df509a048dc053da29f1b32c4d35433b03e68b71c5b4b475703ded1eecda0644fd94a6513fe09fda6ff090f453e23e68092c0e7a6dc0a2be8b33a84fa04ff827f41ccedaf51cd50a7b669aa19d89a3639f2121e8a7c47cd16d9cb6d885002db9212581cf4d99d2cfa8e7caccb03e68b6968eae07bdb68187bb566581f340f12439903c3ada6d6d900e640f0eb69708024487a29f10a005b4f443e821f810fe0496b6af0a7b669aa19d815f54ed214f6cd354645819d81f340b46290693fce99dd6d2d168d5dea1d3c5ae10f150ef3075f03f7c1fb60a7b453e334d51916067607cd16c98b65e5b3c454d81402d42d6cb914f6d996269aa322c0cec0f9a05b514ed01e26d06e69d402cfa9ded6b8c9a6adb2b26ea07d8accb134d51f345ae226ea0fbe853da29f1b32c4d35433b03e6815f45b0e456f16b8816965b1003c52147013f65b1129eb96675a73609ff04fed39d87cd5aeb853e23e6ac8ac29ed14f8cd35433b03e68b5d484fa02800280813fe09fd2d7f83c49adb60b6aa67f0a7b6ccb134d51f34051c2d7883ec90f28879e6d76029ed9a6a867629ebd3a5853db34d50cec0b6a29d6d41585b35a5f85b35a6587d9a29ed9a6a8c8b033b02da8168f5f72973334d61ef80a7b453e334d508f80b6e2d3d213e8153e0550054d81400140409ff04fe968901fb45ac943b5225680a385a7b03bb329b510b47302121c8a7b4651334d50cec5aac42dd02dd81d040ebf07cd83fa81e5c8f1747a1225680a385ab045a595cb110b42f26467d835fcb46e2e8a0fc0da33442d016925cbc1001121c8a7b669ab6a3d080c080f021e021e81d1e0e6344ad01470b4d68a7b669aa19d815f4572c442d011791a148686467b033ec1b060d2e06cd169799a0c3f780f98075e02d2029ed9a6a8c8b033b16a1070364cdb1e270a7b669aa147014f6cd354645819d870364c761f7f0b4b70370ba76d3aa17681d0e0762b4170fd70200334d519165a692d3522038101e0e8f2d04167d473dc3bcad05410010810081203b35a0f853db34d5191608b604fd852911f668a7c669aa322cb4a88b3e2d2ab68edb4488a9bade90e7bb3d50a7c669ab69041cf65a0a454f81540153609ff04fe968901e548f3e6d18a21685e4caa5c067d81a19996c29f116965a3b6d1222a6c1cff6826759e3b8d20de93bcd14f8cd35464582a6dc0ec1688111568c2238a512e174ecd3550d3234290d0c8cf6067d8360c1a5c28b90d8ca8f7426b4409946f8471618040b46053db66589a6a867604fd810c8564e311ba7650a7c428014a11167c5a0e669aa322c168c56f40eb55a0d2cfa8eb7a69aa322ed0443f680f980fd7b40f0b4bade90fde2d00a2d2c1efa4d354645d6f482d2029edb32c4d35433b046b4b3d459f42cfa81ef01e26843aa77b4dd49a6b0a7b669aa19d897e40a7b6ccb134d50cec07bc1ce153bf853db34d50cec4ecb1f7f090f453da328db32c0b7305bd02df016fa0660074183a180ec00ec3077b01df01efc07ce07cf81fc81fcc07f607f7019681f9c895a053e334d5b380850003c6366b1b38a4b991f6d4d35464582db80ac00b4bb36f4d356cd422db8b3768b4ba0594d354645966b10ac059b146d501b501c5c12950813502ba69aa322c0e100e1f0721b826853db34d50cec4d261f850a7b669aa322c0cec0fb645b51515da0dc8b3e05a195f707e1429edb32c4d354645819d815f40b4ba8c305a82cc9a16d269ac29ed1ffe5917433a019d80a80054202a202a2c0a8c4d7e270915ed89cec4b9807ff96528b300cd381fe5595e0e72b4ebc9d344b19269d134b4a7664d392709914201f5e23b71997048c9af708d9e65be033d896f0d968453e227fc3490df8e0800d95f45a586920819288c245fd026b950dea2ee9cee3f2a1ffe0b3e2ca983fe81ff60eca076583e1c1f4c0fa703fa5948a9d793a6896324d2d29d9934e49c264ed607d7d94787ff92e7c7f9c739596324d3a11db865ec24648d9f46d1219f019fa0d3f069b164dc0f20933a45a3164587dec29f196f80fbd499d364c113fe57c01e6d0a7c4d24112a596400bfa08132303c0c080f3644d7238b90e30c1ad1d2f830bc12dc0daa06d783db958308deb06ff037a80a3c0a63666b0f7cb2290a7c428057b38487232891ffe58a245b9816e816ec0b77074101d081d7e0ec203bd03bdc1efe0f9b07cf03f881fc60fe747f503facb1d4d8e9453da29f112b40ba246bea35f91afe8cf6033e033ec0cf40d8306bb034b81b3458a46c73828fc7ab5637ec64429ed12b534ea14f68ba7451b818c819268b57464b22f2abb342168235a4d3a45d12322c1afa8d7f467b033ec0cf40d83069703668b19e58a4426851f4853e22cf8b1489e3445a301400adee1f6a14f6895ab18b0b46966d4d3a45d1235f51afe8cf6067d819e81b060d2e06b183668b1648b3e2c5222d1c0fc0d2a4280d14c943ed562ac0fc0d01a29da01f693c685325b1490a7c6c5221400adee07da572e82d1a81d43c5d3b612e5214f6d7bf428c02a18150e1ce547ef829ed14f88ca36c42219801d060e8603b003b0c0ef80f9f03f903f980fec4d2d6c3f8322c0a380fc243c621400a10a8b3eae554b4e2bed83f6ac4042cfab82c1d7ac3f42bea80d4243d14f68a7c4651a22d8b0be8a4e0527814a01cde0e72075703b8c1ee40f7303e103e2c9dac851c051b81468af8a0f0e47a723d7d1eec8500021d0305c99449f30a0ff07f0453da29f1174e851c051b81468b0968bb6074783a481d9e0fab07fb03c790a005023459f01688ae0a3f1e08008a7c6c1d2203c10ee0e5b039d01d101cc685002c1ea2cf80b4457051cf7520d28b6a2bea940c29f10ba8d82242f003a2c0ec80efb07d103c6d1ed487ac6be2814000fb8843a060b816903ea8871e471fa36a81b5e06d403791221853e36031167c5817428003c3c0ed452a02be283c4d16963c4ab0248552073b03ac8a5063c3ea5400b47288c01f281e26875ca0290a7c6c0115fed0e600e9a077381da90a0050286bee4a6a853e215481cec0eb20787a1400aed340a214f8d7c52bf422a7c0aa00a92054b8140013fe09fd25d621e201d3c0732078935cc910b4237c2bd938c3abee13bc41ea6d7732bac03c4d0fb0875c021d0305ca45e265fa0230afaae550802453da29f10ba88962025a025a81cbe074c077301dd01df80efd078183c1daf82851c076b21400af8a0eeb45a5d7c485a356f3821d0305ca41826da9de23bba34912c8214f6895a03af03f7c1fbc0ef22bdacd29a696142143c84397e5b5c322c1fb55dbe14875bde0ba88872043584a550da88dab46d721b611b668daa036b036bc1b6406da06dd837681be6070403840389c0e3c0e43072b01bb01cb40dcf0729037c81c66578d4f6d03108185441b442f12130822608ece121e85d44651a312d41da0c3b066121789158420f042e3024bd1136424342cc0166816660aee447f895687ff839c81d5c0ee607b981f08a5683e1e1004881f074595c9473e439febb5429f11cc685002906d28183e6576782d115ca87c9d5d7ce72c2e9d1afa8d7f467b033ec1b060d9a73f7573d295015d541fb60fbf45a383df6b9343dcc0f948b47ae55080242ea212d012d40ee603be03bf41ddcd7486ba4a305cadda3baea414de0a100485d4425a025a812d604b6073103a6c1dcc077c077ed3ab853e213e80a0009ff04fe95ccc9a6e0f2a479f35cc4789c2beab97d4e9e9abd4f5c71bd4d921e2cb8de058fd39f9bcf22db8965c3bcab9442feab93c1f32b9342d1a98643e68121e8a7b4651b5bc90a30051c051b814681e2cd70d45bd02dec16fa0e86076183d5d0f68d0855878a305c08745039665132c3aa2c42009121ed33e6b82a21f410fc04402b74c8daab7fa3a990ea8c8db460b810ea99ed5bdcadf2d3a80f4d221a83a88c272168c56dc1ea556e0060b84872803d5b829f8d1422835d51850b5056dd43f615bb1168d42861f66d6e003a0278882ea2305ca582542f2b708178918540ac2a85b0c3b6f3f0db3680aa1b6a68355b6aa26548807b1c2d1878942b78ada28bfa060b83c5971bc0a7b44fd86921cacc1d00abde07ec0eae14054ac84047c29608c2941d7c0400440121751835a0f165c6f1343cacc427e9438f238f91c7e872046d501b581b5e0db207278374c1c240714071b037281c04567e02f122f1818540ac202bc215b0104684122af9a102916640b2f2b23029ed1ecc89fb0d240263872b2b6fc45fe0360d0d848d8646c3a850819ec067c067d833f4134e8d0f03550356c0d740d97035301b401ae6096e02af049d00bdc862e10a2a2d6da04e0a0a9ff1080244872243d14f68ad702bc21560158608234843827ec349009065b7e2234c1b068d87467b033f40d740d73093a02d6d0b58863205c101ea9a546123a10048a7c4677833c8201e8e4f4394236a80dac0708071381c781c2e0e2b038e1592d15ae0c3b101ca15e1160e0ac32b0b882382ea2178958d20ac229d18c4e99ce1070d33580897163d0a7c42a702a780a900a961cd88148010048a7c42ea23af8a5823a1d53f4a1c791c7c8daa036b0375c1c2c0e2a071b839181c9e0dd3070901c501c6c0722072b81478090009032b0322b0815860aea02f1231e810468c3b2b0ba2c1eb06c2009121e8ca345cd151610b38885304a9817f10ce01732121e8b0602c20334c0940092f422c2c0d84012243d0ba88ca342bc215b015ae0823432201789185455f3459901660165e09561d07024bd5cae330a10048b1b505f010702f742009121e8a7c6a96a2338119e04680495810301036091f024907570a7a252c1052181751137489bb6ada333cc12fc05e245fb82fccab7c871e471f238fd1b5406d606d7836f41c2c0e2a037d01c881b9408b6053e2328d1734045a059da24190b98854c0659831dc286429f1189c8628454d0403d1c9e8daa06f98390c3db414320ba8d56c6ac6956740bc48bf704cb02fcc0af0858a058b031390e3c8e3e46d501b581bce0ddb037b01c50137e0987560b04ec853e2175117340c2a05ed825f0a85ad58e436b038f818a4ad8c4679036a81c4e2e3a1b79554e14f885d44651a2c2816160b06172c8b6440af08598059902fdc5cde0c4e4461817890e3c8e3e44be036a80dac0ddf037e039181b7807141697232cc120c8c870549814583f26267e14f8d5466ab2a36a81b8e117d4551090682ea2379c1c9e100f14272b9bc1c7c86d606de0376c0dec0e122aa90178918540bdb04be02c79116c226e14f885d445dd02fdc132c098742bc226fc185e058402762153048341751aa648daa06de838581c9e100f10cc238f90dac0ddb0709141380bc4898745fb8265817e65456022d059c82ea237680e10071e282750838487a328daa4e8b7d0eae1511453e4243d0ba88ca3445b154510da88dab46d9b4055a8c40daa036b01b6816f40b7b06f101c201c2e0e33a8cb090f453e2328da9e68b7a0eae14f44a582550a451fa843853e3541d1487350e14f885d46a7ca2a78201e89ba44dda393d50140daa02f12376817ee54eb0af10a7c6a78a36a81c9e12584521a81e853e2290ea71c37680e3c1ff710cc353aca8d08fe6100485d4456102b0c0bc4882344c38266826e4243d1946d4c55afe3536024facd4346f122dec1b545056a93108024487a328d1c5c8e2f438c236a80dac0daf06f10385c1ca409ba44dda403d12f60b7b0411a15b2339551eca9468e2e438c236a81b5e0dbb06ed037880e08071e0729026e91376a80a2a33a2009121e8ac30411a261d720654aa062921639201e89231137090f4651b410916f62c695cf18338c314552611b540dda06f101c10137489bb65d68a028130e8ac3a09508024487a175119468e162a46a2b08158605e24411b5215c81c243d0ba88ca342c622c69185405e26a41b4f4516f75162100485d444dd226eda7520bf705fb0107268c417510e108e124709a36a80dac0daf07170378c1c140e3e0377026e91376cbad14050261d0bc48ac32a2f057882bc29c2e825426eda09c54580bc5546014f907eca89f0a9e051fd06a853e2175117ee0bf208b1a2a7831442b5e825d23703c6429f1112c3953554fa3849154406d64095542c2a219512c8ce74cfa1e2c8a7c460b87570a8880ebe0521d006875f501684012243d10fa087e022001cc91cfcd33e646d21580182e542d4615018580ba8d2c1104c8178915ae059c470b329a070bcb96458dc2009121e8a7b426814fb917f45414443e811001cfcc8dc073d240990ac00e2e46d501c2016368c2f0733a13f0a7ae53d472b7539ba64508024487a29ed91b809fb29eb94e6c34900fb348132303c0c0839e8071721c611c668daa06d781b681b8e0dda06f5839581bd40e5206d98e56c5f1a53f045b714fc5119c08cf03a82e884eb4c4a569e7c3cada36e3cfe3ab853eb246e0fb3856f140541004890f453e21751a7ac887d0220039f90ac00b6e057734b0415ae371842f1233bc19e40c2a3b370b42a66352c1075f53d3a9cd9a48894a8ea6dd0ec378933bf2abaa54490264607838b91c648e3346d5036c80db40dc703820387c1c860e1e06d9906b698854ef597e43efea76e9e334f482305ca76c05a21f7d5028a6810a7c4521cc0e85a1cdd2a58c8ed395810accd21db3e520ba88bc3972505a029564b4d85de82efe97bc45b02ea42d1a906c168816854e92a7374d92a7443c5a41d415e214f6851c29cd81e59a6c81e821e56d3641e7f090e453da2e9d1944867a467ba33e919fcb8de067b019f019f60cff0355035f41b260d9706be01b400d8828b9180e832590c9485dc5cfb831f456a631ae14f68ba7478723c991e74851c02d102d08a6c8867a467d233f919ec0cfb067f8343c1a3c0d97036801b105172395b580e832590c948863042fb01f8d240e56d5d1a2f26545ca2ff042840cfb068381a181a340d3a03503964a9a994d459dacd3311e1d4d2d6998878ca9a012c649a588ed307ff03cd991b84b2047deb2e7034908fca628414c791faccba84473d329a99883c7e997c1d0299954b04a419327214f6d06d2835a399d150c09f7297a239a93a2cb9221fb74cbe14f6851ca5330a7b6993214701d7c0a7c4931532785b7106a904dd41b878b43afa990c29f10a000c17a5e9450d97350a7c6988a140294d419e919ee8cfa6284033d80cf80cfb0355035dc1afa0d7c068d01b4258fd41ba94d4158016dc0aef667638fd8401217511cfe52f444b1012d012d4096b025b039880e980e9b077301dd01dee077c05de82efca5ead2f745a3d2f6a5c60ed6a90604dca6ea0eee840121751a5868552055581558155c0e7703ac03acc1dce0f7307cf03e7ca5c84dd40f950b47296fa15e10e08d2081c170f9267f994b6ca5321e2214f88a43053db1438a142506d1c8123e5d1e4e89f72906030bc1e7689bb5058a767513a6071e46d5037381c9e10c20807876099e8c1d001d7d4aea1c5c871846d5036bc0e3c0e520807a7e9a959a3aac1dc60f7207bf94a64a10a3c3aa53e8b7303b003bd80f9c506e294c878c833d233e919fc8cf6067d833fc1afa0d97a51d4dd20fc1094220850b4b0eae379e87794dd4a94583f5c0f980ef203af03c5914f689fb277a92d6d0cf48cfa467f233d819f60cff06be81b400d8828b99f290fd7a5090ae742ba21929192c85f402f4211f83af5028875783e6e8374243914f68a7c46512290ca41e852405250292c1cdc0ee207b794894a4cc8bfa060b8b9210f7487186917236bc13f409f7072901e490f38900f628d0a7b453e2328da46007a6691e8403ca4a689fa04fb81e490f388c2f0cba31f580c3c5202061f8805a363c29ed174e8fff0547282310d548d5646aba18c819ec067c067d8360c0d480d8e06cd0142119268c9645e5817c05cba301a14f68e4f6810836a80f388de204fb826ed151ca08c44b7035590c6477b29f26cd1a201f208c453da2a390d548d57467b033ec0cf40d6390590a7b451b814680f4c8f5e45cd02d1c5cde520e460b8b9211c5c87184719a36a81b5e06da03890373c1b6610c227dcba62873fd085a9064ca2842d520186f12677dbc0437890de48daa06d78393c1c7e100f05a3ae838617cf03853e232891ffe51f44629832ac0cac0e8f074903b3c1fec0ffa4280508587ff9459517f404da026c145f9a30851e7439c01d581f040f8647c5518e83e607395182e51df28e6239bc1d5c07c6a32108024487a29ed10ee087e043f81cc00e840e8a074583a4c1cf4ae484717a1b5872048def04fb88340735547211cb6074403a4518e8487a29eda36a892b074d03b081d8e076403b403ad95c908b471c81227e813ee07504751a30bc0c407ece14f68a7c4651b464119760f0207f581fe81f788b470435010e03d3486d446d5a36b972048daa036b036bc150c09fa04fb837480e3c0def06e793f7c0f3487a4486101fa9185e06200627a1528153543cea3188fe317242cdbc719c17511946d085430603078183e0610077dd09885b302da80b684c874e928305cea7d4460a28e516928bba2da8a2408c17990f07cc28b703f68a294516d289e23a680eb8cd491d6d0c17a28304004487220381235450a1ffe0f86460b94482894429f11ffe5112288c1451ca2b6875607c323e280a0144f2a2aa8e9a075903b081d8e4dd40eb90a7c4521810e8a24033b119d901f30a25a8500289e21fe81e040feb26ea07e4852383b8c1ee40f7f07c1d084a6ea0e7b87ff83bf81fce0ff226ea0fc6853e2328d1486043a2890144a00f9833b119d9144b5a244860c065f03bec9a261f8a1ffe0efe03fa03fc899b63f1a1cdc0ee207b781f001eeecd520f7533b119d9506e85b501f200fb4073c03dd03edc1dd44d370fb10730039c039d80e840e8a26ea0e7c853e22be81efa50fe45b5016d0990e850025ef14418a20a843a1cf5043a1d6d05d44651b4401183c20a40fb907ec280b2092853e23ffca1e88877072d83a0c0e88074643a401402871543bce72c27cd116633a865cf2037853e21400a13e50e6286ba2dcc0e840ec207f5d0e2839c01d581efc0f8a0f4d21b511b5c8db346d5036bc0db4071e0729038cc201e58b60f9850d2474503b1c0ff542161004890f453da29f11946d0b2443e821f810fe0440049701cc01d26043a073d22d1c72048a8604fd027dca1420e674735239f9185e2d790ec42d9bd6cb88ac702e2029dd2d4542bd1d340f02a10b043a053da3af8a10a8fbc4f4d21b511b543902438f027e813ee079a5bce07a4a7efb211d72ec3a2c0ec81e9a436a236a80e3c0b473ea90a7b453e2305c136607dc45b5130240fc49e9a45a381b511b54390246f581c7813f40c4f479922a68c6543df6837537503de41789130e8bf306178c4e8401229ed146e051a07a723d7d3eb04bad46f12378d1b5406d6037e01be89cf88997047b0a2a83f65028853da27e88a1ce40a100485d4436a236cd432c8daa036d030bc18540dda06f101c100e3c0e3302f1218a117e60bf2026e2b9682bc41c211c248daa036b038581c5c0de30705124e82ea230a817b6163218762cda10048dda03840163116348c2f0615010704c3c20096826897d1385838bd104686d60429c485a28733f6853da1751146e051a07aba1ed199449f5806f1a17890dac0c2a05612e84a6ea0fc285a584c510ac0e0ae0f99408e19448c9345aba19b082dc3f78a03334d61c9e8e5246d5036bc1bc40dae038c4b23828c4ef1877903f689ba9405224389e28819b0a7c45219402c7dfc29ed146e051a07a9a1ec973c7122e9fd08b4b060b810e83ab8309c1b0c2403d73c60e4f4729236a81b5e0dda06f101c60137689ba493eb600853da3289151c8a22452b9cc2833d233e919fc8cf6067d833fc1afa0d97036801b105cbb3e5214f8847c052193de49f204fd8453da27dc13f53f6a221633ff228713c253f00cfda0f2cb1460f410a7b45d3a32899efa4fba45db818a818ac0c57269ca3eed1916358e442d010c08a1c867a467b0343c0d740d970fe7a1921146e051a02b803d690f6ca14526eb0fd387794fb8a6688b72a5c8a322c14f68b9a07d9ad63910b4450e433d233e919fc8cf6067d833fc1afa0d97036801b105cba4f94451b814689f2aae48471721c611b540daf03890373c218407aa5edda2dc999a23d9a9f261eaa969e325a168e27e95b07a829853da19d80a80054202a202a2c9c244b1907fe92de132f6332e22870df8d185e450e046122208168eb80216cc2092258c934c65bc429f10ce80cf30807a393d1ca48daa06d7837881b5c07180f4d0b92050424b252591826e9137684c404b70a018332c199f27b022d999bcc29ed9e86079447a923d8d1f7a879e4295028c80a680a8e5a3b2ccb850e886aa46ab2356919ec067c067f834481a2e0d4b06cf01a200d3806bc06c10aa959b5c29ed69e0cf39270901eb91edc8f3647a53143914651ebe08008a7b45d3b3c409e46896604b382eb80edc8edf476d23b5d0a68052a054731b091aac8cf6033e034f80d3847d713c7450e433d233dd19f48cfe6284033d80cf80cfb067f81aa81aee0d7d06cb835f01a3406d003620b976786c29ed146e051a1e974b1f03252325996ec3c8e0d600d7d06cb815d1174c85aa192d0a7c4651a1b511b5c8daa06d781c781ca40626461f818781984a0160531a02086cba6c0db9fd29a551c44a5614f6ceee451d4d2987ff93a999dc48962072f81d300ee40774077b83bfd1e064ecb96fb0fff276a93b29148e0e6f075583b8c1ee40f7f07c3a3e2c9d964b191f1f0fff043b81cb80e600738073b01d081d1c8e9225cda322e682429ed9a6a8c8b028e028dc16d405b4272e93ac89d7c8b7307cf4eaca75b93ab11d060760077b03df80fed34de0e740758077381ee01f5734de118e0e5b074d01d581d840ecf9a6f4c8343a203b181df60f8207f1ce7a8200224391ffe4e99420402048122e048c03a603b290ecc4dd4258c8ed2853da29f11ffe4e7d45b983a080e840ec203bd03bdc1efe0f9b07cf03f8c1fce8feb269d2322c0a380a37028d03c5d1eac8f674280138880fb48b439a9305a29cf3082344bea70d87fb4d10a710139d669ac6922570c3ffe6c0c29ed0a380a37028d03bc814f88fff2719139309cba4dd4462983a481d9e0f0307c583eac0fec0ff607fd23c791f768fd367270f5a853e23ffc0aa40e76075901dd01ee407ce07d103e991f5407c84787a3d3d1f2c8500021d4dd5820022439174e8b7f05d3235f91afe867c067d81a200d6c0d76271c13751154c055405550101015fea1de0b590ba74651218a818ac0bab02ec1290853e23ffc148e073803ab01dc80f700f7e07c103e191f14078643d323d790f748500021d0305e648c29ed15bc4dd9270c214709c1c8ee207b7cdd287ff938489ba4877407d332c647d743ffc12c40efe658c8f06853da29f11ffe0c8b051b814683e34885a26f3137d89ba48962039803a681dc60ee7077b03bec1dfc8f0203b523bbd0edccde71dbf0a7c47ff815481cec0eb203ba03dc80f9c0fa207d323ea81f2c8f0f43d823d3d0a01354208008ba750cda2ac81afe8cfb06b183bc89ba48aa7055502b89191eab2a174e8bb605dbcdd2a6a82305e651c1d781cff34de15bc0e7f0487229ed1944cd8566c7936410a380c0226e0a1490149407c40219029ed13f6a37e08008a7b45d3a32899b26862a062b818b01956076605d5817603f9eaaca10a10365d0d988d9a46cda1b3919ec067c067d833f419fe067a03440349c0d480d7f0359034588a1a0ba64fdf015d115ce85c202ad0102908dc084b1564226ad150604fc52c14b74475f934fd4d9d361e6c641dc81dee0f0396c70fff07fd03b281f0c0fe796df4b1907c748f287ff935489afc4d7a43b903e1996323e3a10048fff040f12e6c74743ffc97300fff26ba23e9d96323ebe39ca8a7c65c9134e896324d3925cf934b01da40790476981fe01f1e33b919c48290c8a1c394e2481849ec1e948f364f950402d8fac0de24379243081b540daf06f70393c0e000e3f3e3b0c8b03af4d49853e33345998a8aa20549815303dd8b9221fbc4d4607be4d3794d9ace998e5c35f661324b2546f12677e3dac35f519ec067a06c191434f9e52c647f7d2c647fed2c647fbc29ed0ced349a1de60fff03f7246b65c8c2d9c66f28fd659b8ae48a58c87f8853e32c640a001e421ffe0ef325c887ee8645934101de60ebe25f903e680fd80f7d078b21d009a0a29f297e41cca1ca490c373c70802436a038dc1046899a0bf90a7c64791341478dc146266dc32891a34868e467d833fc970cb0aa65a9a368cfb3c38cc8134290e66dc2d9816d40b6b02da016881fb60a7b44ad03bcc1f3407ec053e333bd14860f7d03a003afa66cc1751137689ba44bf1cf1875f01d001efb33a614f8852004738486853da29f199b68518029013374974a8f1643d5227d8349a4bd497b909db25d10f16823e03f6c14f6cc76428e028dc0a344c9b45a182daa5fb4239c999c2e48998b090f453e2328d1c5c87186633236a81b5e0c763ec508024487a29f117341f582603a57241bc48de34379237991b5406d606d7836c80da80dce037c0393c0df4070007130e78c21843a6245b92239c120c847a047b024bd10468a5f04beb9f585b744aa8401226e91376cc9c44cb825f48015126c2ea43ffc990807ee47ef8498c1e2c8fb3460b81ea91ecc9f582603a37890de48daa06d781b501c9e0e3f1cf191e887ff83ee908741e3a3a8a3ece16cc4c7707ef8824998f01ce5478b2305c727807aa5ca614a489319ce58ea2a09287ff9319d16cc0b6a02da052910fdc8fdf07d9b31a510b4043a25ee0f1688e2853ea5c9d302262a42009121e8e2e438c238cd1b540daf036d0371c1be60dcf06d98241908f408f60497a208d12fa7de21ffe0fdf03f723ecd0b444bf2053da29f11e2c8500021d0305c12b439fa19c487b3c3ee8361f420022e9d19448fff05bf92eb9174c8d7d46bf235fd19ec067c067d8345c1ace0d6f06b9036781b4e0d1f035b035d80d900d8e093a12fc072204ae14603217c017c40bdf0649a18c818be07aa46593305015ee05a4184e12aa873c6040a6546a2228e9c429ed67748b92053e81659116f298e16dc14fa19b88951d717a997e1687301216872fda0ba89163624c89bba600043ec72389ecf5cbb0ba7468ba346919ec0cfb0358033e81b0c1ef6172eb3bb853da256873f4450e3e350a7b44ad4b7f85d3a2dfc975cb91002ee217c017be0c93462f829ed1ffe0a7f04fd08381677c0c270f9a22bdd4afc3ef108743c7e14f689fb053da25680b4439d01cee21411d78c69210cf48cf7467d233d80cf80cfb0685034780d540d5b06b5835f41b1e0d130691834fc0d4c0d92068d01a680da00a7b46512141096989d57429b01148151cc7e5052b826f0196489e75cb6817280c352e4216fee43673dcd04e14f6cba80785a28dc3c8429ed0a380a360f5d0eda07a523c2914f689fb0e54cb7ea58c87fc847182399845ce7e8d2452c6474b520515d8c2daa46e52df477fc2db8238a1026397f1a486f251026264b4b191ffd4b190fe10400584ba252d084823ca97104b85659881690775c29ed0ced2df61b0d2d5614f68b1f25bea322c0a38308742d10e7ea5add2d38783c29ed0a8005422593399d87ff92d607dd42e9d96ae328a96da4b7165b0cb6f87ff92d807dd52d8c96d72c5a1ffe4b691d950fff25a80746a5b032d8c96c24b1925a803b4a58b4397c0e992c5a08647c6a1dd6073c03ad0cee496b08a7b44fd86921c19d2c647dec31fc18fce7e61b3428b90c950ba746c30e33985552c643a54e7ac3254322e594514354f94243914f68ca24d242217c19ee8cfa433e033ec1af80d1a035a01b40091c8af7052b0a57d088819f94cbda184841a46bfa173e8d7d5547a33d80cf5143691b88a7b4543843ed96548d1a5069c50d853da2a296b543bcc235b2c6632f7143614f889fe96430a7c44fe3163893e09baa58a0a7b853dacee4174cc1980547214b099ec29f119e60f9a962733b92286c8e1827e4ab287ed9297915bc060a03f64b0d893f0de287ef81d781cfe0fd707be03bc814f68a7c45d3b2abc95e88bb3074503b1c1f060a4602dc12ab01e3489fb02d212b9c785a8fc342d137ed853e32b944aec4aeb257623c390874050095274a6495d30e9e421d4a9682dc12ab078b416e0837b2b0214f684d004fd83df656e41688746438e559c4848ca558c29f1956a8a9f054d827fc0b704a7302d2029ed174e8ca26560a18a80c580ecf05d5817601e66a91f256003d69348c0fc7451b0168811143aaf355d07cc95614abe094acaa8836a236cd22280daa036d106d10e3c0724071992f583a003af80b48f0b609c1121a89ea230a890c1e5a10b52a861bc499e067a90a7c4280464382002209a542416e04dca27e7105089b903c8610be18970a7c42dc029181d7c0a7c654ba2a7c1efa074002d237a087beca8e853e23a790a012a421ce40f0e42dc4a85874f216e22ab41691383429f11d7c074007be83c590f2c85a40280470682d24a8384138aff82ea315c44e9c4a7544dda39290e4c999c036b036c81bb60706224c22f6c2bd5129933c09cd60e600e7603a103a281d2444841ccf0ed74ede259290d3416883bb4a38c98a436a80dac071e03941f6382d244948487222fd3a7008a620dd1caea4659288116cc4a4003af03af814f88a4607be83f7c0fd84a4703a0129201e3c0e6303c303c681e24878a64782216a1964305a321c3f781f66843207be039fc1fb40b46776f0a7c427d027fc0a00075e07ef03f5c945807c807bb03ef01d6c0e7a07db03ec91dd40fb703dd01cf091b23c4a1ef80e7f078b210c8944a07cc07794a2185d3a2ecc0bb40b466fdb44840f2d0a7c647e1272110b44a12454f82a6c0a000f1f03c603c380e640e9e2467078a853e2328d94148cbb03f523c7d182c052292ed0a7c6500a231c1d560760075d21d39182c052266a90a7c64f79277516e60e83077b03df80f9c07f203fb03ed90f188c1602911143973f40fc245a3b668853e2291c1cde0ee307b903dfc1f060f8b07bda3dd91e1c8c16029102dbc622ac50e5cfd02d1c3de52745182c33104aeb2574c0e64071846d78373c4aec0b6f0861118e92bb127341d3c33540f1549ca19aa039fa4e4d23f475dcce2c7e5c29f1937e8e76075903dc80f9c0faa07cb326a8787c3ecd0ebc0a7c64da2314c1d240ecf07c581fd81fa6c9aa1e3d0a7c473f9269d148e073803ab03df81f140f7a43c3230580a44050067170ca3445b02d1868b8257603f6125f40f148eef07e781f981d760e7e07bd81fa82bac4643638203ef9671221a6248183cad1e7ec7cf431007a69090406d446d5a36b975809cf046d501b581b5e0cb31007a37f81bde0dcf07291e40878b2305892ec496943a103b081efece2e0ba88ca3462d0316c0cbc0e9303b40193916de07244a39236a80da87a6a92ce0740926908024487a2338119e08d2049503a681d8e040c048f82dbc7274260664ac02d1c3ae42be8671221a6248181d411d46c9494717242f51b540c2b07018387c1c4e0acb23350a7c48d18514c09088a9302ea2188030d2062642f1230b8132c09b742740ccc574228def46d501b581c060acb34494931249823e0d9c5c3b8dac7d241d922a338b4487a328d149c0a4f0529024880f789e9a421c0ce24434c4903036a236ad1e4c8f3a46d501b581b760deb06f78113809d489af6663490819c5a3c9916de1e9a461781b511b668daa036d01c780e480e3321a9490614f70b6f920509fa24802ce49a41d240453dc3df4b62c27dd856429ed13f4339272530b6f8aad04d007ed03df091e48e5e074b83ba914f68b4604fdc7dea339923bc7d9d233cb62c29ed13f604322473a39cc1d5e0f9b03ea38e3848732391122cacee91c48e8f55970e7f91b90a7b58442a874151628b472390432895b0b461d6d0b461cf50a7c427d02a6c13fe0a0203ca3121910b40b6f1881a471598842dbc2caa918e662105d44651a16a091468c53062d0316c0e900ece078103e281f540feb03fd03ef116ce4836053e312b41e3e8c160291014000c9c8b460725b14201b5e0e3f234a81f91168e0c524314230bc0c40079a43d22667c67251236121c8a7b453e2328990268bfa060b0301c66208e2e438c236a81b5e071e06e79219d12360a47073701ce01d540756077103dbc1efc07c003e20244c09140ca7065501ee90f0c8b670219027ec168c345c05230430890e88ab21459a15d10a880d634874a19b853da3ddd90d88a36051981e991ebc8b4784cd29af154e0ac6867fa9f7b51a90fde03af01001121cc85544070203c0878087a043e024681d0e0402039e2398d16ce0a7b44fdc7f587ed029ed906a84fa0545876c014f6c84c04fd9209853da2d9c23d80a7b44fdc84186c1a361919ec0cfb06be83469553c29ed0ed4483605a30e53833768f1344fb830bc168e1f951e150b468d2d482b078783c5c0ed40f1245b382d188a104708228733fda0e5920990ef40f9b240a87da87d9a1001174ec816240aa258c0964043204d5234ad1a5c8cf6067d8367824640b466f3b043271c7043282c105a053e50a7c63eda13e813fe050004fe83ecd121c8b6707be12015122c074e45a3464ea400a3a3c1e3c8b468fbb0400448731fc1101c080f021e021e810f8091a0743810081cc68b460219022fd8e483414627747ed47f102d1a3b242e9d8fcc8bb302ed03c69168c04326f990b468fc70a7b451b2c74a28411c208fbc47dc48b7c70a83b5210c957c51439a2051a5116cc07ec23d80fb3845b84e486e72373d1b540daf06f1036b80e3049f620168de24379236a81b5e0dce06f7038b81c9e0700071f91f0821851ee2121e8a7c4651a2a3c14c40a630497a3309187e08b366ff0a7c4651acdec551c37890de48daa06d7838b8949c2d1a3d7414a99c043df41d7c08024487b1e1110ee087d043f011000e5c0730039c039d80e840e8a074901240124c47082284119308a1c0b9a238a039f1168e27e9438f238f91b5406d6070b038a81c2407142121a156015c68ace02ce22cdd187c17321944c757073f91de9195e0762078d210c814f689fb55f1476423b923abc1ede07d40787b1c2008651c2a121cc76f448bc650a3b511d981e2c843207be44ad877101da908641dae55f10ca2432b4664875f81de81f360fea14d9a3c5d1afa8d7f467b033ec0cf40d8306b1c6768487229f1194484d0029111cc50b740b7702de03a081d7e077a07cd83f88194c29b346bea35f90d808cf6033e033f40cf406b606bb01b201a1c0ba747ff8cd0c8e0807e0628702ac854d88afe50d301798613c3f788d740fda8e590cf6033d450e87be01001121cc71a421e021f08e4847051cf70b7f055902bfd1ad686b6467b019f01b3c0d7e0919219ba28411c208e0a46c4238503efd174e8fff055911a550ae88bae05d9018091b16b3c31b1d040063630ba7835826700885cb931d004c504100485d44651a2d1c6f0033ce13f4b1b9d0e3c8e3e421c036a80dac116344dda38b81c9e0e120391025f4107c041c04bf8178974300bf61610275ed199cab361004890f45a38de00679c30a513f4ac54c5cde28e2038f238f93d34082346d501b5822c689bb4215038b81c9e0dbc06e181c081c24072212328a99c581eba180475ab93905cc75c501742a98154e2b8e0f980ef28a1d0ca247ff834dc1a8e0d8f0f58214210cc4309a0800890e453da1190119408cb02330245c0ec44663075ba2d1c6cda378013f4ac54c3d34116344dda1c791d3e84c404b7036a81c5c282118b18a0180ea48ea24753a14a8146405340507a661c28851422287516562abc243914f88ca2633a22dcc0b740b76074101d081d7e0ec203bd03dfc1f360fe207f501f6916ce0b4602e8235f51afe8cf6067d819e81b060d63233b03c5d0a45190e52a2450d67ed467145a30fb384298b37853e232898cba8656074783a481d9e0f8b03fb03eed16ce0a4623219193c78f42dfc15642b3a42d6248c921dc1aea121c8a7c6326a231c122c0917039703aac0ec0075a452302d9c8c86074e4f57810c959dc95da325d1436256d147d09a0464720e5c642843b8396c1cde0e831991453aa2aa916e18c5c4636231c918cd1dec0f7e03e7462a839801ce01ced18aa1d3407560759462aa3178cc89148e0f728c550ee366450e8a076383e0c0fe4cc8a1004890f453da29f10ba8c50822eea2338119e092a0495810301036091f075b2e4e88b2a455703ae22d1c4eca2e59173789fa5679c278713c48b2b00908871e471f2446c0ca08c9f475322a4c0a980daa036b037b81c0c0e1607230393c0e0407141d0a882d80ea88a3222f7913b10a800542199702309110435a142f60566853da1751194689fa04fb81d411d46c5e104eb226dd17ec09ea02b70b05c645426bc54ce333144e79d7b84012243d0ba8c5bf22e3221f408800496040b839e98b2a4557073e22d1c4eca27e959e7076211c7c865042f601b580e04159a8b880f766645459522ab8cc890f78c5b93d350e8607db27a698b2a455707e122d1db36c243d1946c54522ab115288b188b7a05be83a180f9c07f207db3142014f6c59522ab83f09168e457122ce8442c8b3c89fa04fb83cbd20163d0e6906ddce14f6854002a1015101516332e19c90dddc4614100114f6a9671c970e498897a44e34545913a4919516251d140f838a75450803e601d00121e8a7b4651b14e9149c0a4f052903dd98ad0455703de22d1c8ae245761b4d2e0b9b32c29ed13f409f707932402c79d437890de48de646d5036bc1b640e2e071f81c9955cca59c725c3926225e81ef114f6c4e34675033ac0a80054202a202a2c4f0c08c2479322209bcdd12d453dd1544487c243d10b4454522a7a24a8125714de8a944548474503e0c0fe514ea0e700f7e8a8d450803e645418523c53a839803a681dc60ef68a75453e229eb14387bb514387db514dc8a1c0e7a1c9d0458d8a5a26ee28d2b93a06e3a1b9922c689bb46d501b681c5c0e4e8a4108025c9e114810e488e4e46d501b680da80dce037304308090cc4a7121731590ba9450660e5914648a2e8f0f421907c8839e210c8731d14510f7484320f0d450c6288a10c878d514208a1c84320ed5336d0801308308010f12477503edc34908cfa550db3ffa27f22d9c1eec0eb607db03edc0f74073c889b0ca243e6113e1195e0e871a300fb7873f83df089e03ece16fe1277044302e995a4ce83289da876a4ed72b3ba2568f1688858cffc6906ddba08c08da34451833fc0814868e54990400448722e9d67fe34085c8fa35f51afc8d7f467b019f019f60d1706b3835bc1ae40d76057b049d0898a8adf0567815a00bb8840a42f20aaf816b688be446ba850820022e9d15c69214455b82f7c081488a320970a7b4559076a90ae88a8b10cdae429744435f6671244ab4675033ac0a80054202a202a2d9a3c29ed13f6c32a543ae432238ae53214f685448193042a22e1080246f101c104d9c89bb44dd215e915e68e33441f0215c8f6c26ed1374897e67bf08024579a15e94e16b96a121e8a7c424b01cc90b700500021d2706952e0d965996d12244cbf12225c98487250961f58509d04d089090e17166f047c1ed6106801de607f047ef8739514f88cf321e3a220887fa0f9a2210a2fe8180e0c0e221603f6c1004b3104717238bd0e308e3346d501b581b5e06da06dd036ec1b8e0dda06f98380c0e100dbe0378037e81c0e0e1706e7836cc88968b3e062510c6088a2840c040d908ee2175113c1114ccbe54908b66776f0b661ddb8fb3a18c110cc84720a7b453e222d8111430ca213ab057d1ea48e7a03ec22dbc0c980c9a02a2029f8146610c207b1b099913fa42970f3d080245b3109d50818081b0a34a22d843b4243d19468b7a05be03f981eae8fb65988238b91b540e1f856d08b6044510ffc88388b668389440d552110c608656332f620aa2d1c73e429ed82c041a8451981ea9168e07b255750fbe87ed90c60865641c443a0029f11f668b4605b38e6fd153e07aa5eea907287e5c3d5d84083eda1004890f453da29f10ba88ca3456f018280b70415f451990f2c87c08b7a05be83a181d860fe607aba1ed1111405a407e130809153e274e2034ad9bd252b0b7a111405a407be90c241004890f42ea30f488794887e0220012401cd6c2570e6d0a7c475321d518326875c454f8cf3a0ef4222a1e4ca47c3d541f2916970bd6872c8b3e02d20243d19468f9a21de10ead149c052803e143148487a328d16f40b7c07f303d5d1f6caa4845b382d981f9c88e706398feb516c6b3104cf00e1f99c9023090d0c8cfb21d222d9816dedbf61fb60ebe053da3ecd5490c1601640aeedd14660c4a03a001ea91f96aaea1ecd42eb045b10c4c1f34090f4651b0e1916f40b7c07f303d5d1f6cb0ca60b01081116cd067e1fb60802618c10d15180e0c0e1988238b91c5e871846d501b581b5e0dba06e3837681be60e3a06f78373c1bd4435821b6a103010370aa614f8c3300861026f884ca090f453da29f182be879e47a9228cc13fa3dbb47b1ace0c10ec8a72023907bb15cc2121214f68a7c45b3108ec6194415f43cf23d491cf40a3304fe843081ec68a72031007bb141d6853016780618853da29f186668b66211d8c32882be879e47a9239e8146609fd07b1a29c8614a10c220f28e3143ec429f1865643264735239e913fa30ca45a33318853e23a991d6cc19342a64175853e30c7c1e6e8f5244fe82d1882c0c9b614f8c31903cf227f44f0a90b161b141d76195090f4651a29380a5042e91e9d0a7b456f018280b70415f451990bd40fd80f7d218423a2ddb042009121e8a7c617e90be510fc087f073521cd913fa0a726cb90a7c475323a8d13fafcb214f8b8ee548f827f479bc20090ba88aab02ab039dc1d660f7307cf81f48845a1ea213b60f7d85bb0f7658653058016cc0f7b4473831cc2b6a850c5988267806f9c30ee10643f6c121e85d44651b096917f4060a0603830381f3405e24717238bd0e308e3346d501b581b5e06da06dd036ec1b8e0dda06f98380c0e100e1f06df01bc01bf40e07070b8373c1b6642b045bd02df01eae8fb658653058016cc0fce4473831cc5b1c2009116c42102154210301036423b043b1469853db09d516cc0b6f032603268619438c820afa3d491cf407d8453f028cc21840f6361332200914f88a92054b8311c0c444281051721310099c9f8802100205810ae085304832b4600acc0b3b5727075ed0b90b46610048476047b011e811fa0823422d015b858fe8412059da17216a64200914f8c268440b839ad1cf484c2186522d1882c03318473f22a5e12e4430884ca3ece59e0b43214f88b4620b00cc39152e07aa5eddacf741f9688e706398a1b845b03af80e8108e21cf8c1de4392239290e4c8daa036b036c81c2c0e1a0717038480e20071403830e875847c4243456102bad1da4328d17340b1a458da333c5c74239c18e605602c570b6602dc0c32875b420090ba8c20d4555815581f3e07a86116a2d980b7030ca1f250a7b4651b086c8318c16020afa3e4914660aee47b121c110e0c8daa06d90393c0e4c0c9f60ae8650853e22a4c0a980a9f04ad825782184c17306e723e491b55033e14f685441ccec0cc83f641e88615017891c5c8daa038202bcd0af4856c24e330ca45b341788401217510b7041ef46d50371c0e480c9f43282190818e405e24719a1b681b6612950485a121911ec865e0ba886d407170f218193e86504321333083d52a47c83af071214f8b0a5173b0b41d15468c3b02982ce2864fa1941190606420637831c8413306e614f88b661eea907351526054c054f8256c12bc41731f6741ca07e5a2d9c7d9c20090b5011d21881a239c7bb8e2c661943ece121e8a7c46e70375c125e8a735abd0a7c454f8e6c48614cd4c247417510bc4ac690717244c4625c328d0da88dae46d5036bc0e3c0e5271eb0a7c4551086e08614409946f8f6ee733a2c81467d81a181a340d5706bd035fe0c2c56f453e4cc411f9c8e2e46398239c1b540e1f16c7090e46512a7600ba4866e569f08024487a1040104408ce04678f754242420090ba88aab05578206817782c991f2f090e453dac329168c21a605b38230908c08887024721290128e133e17473fad186522d9c7e74c33882c03aee121e85d44651a24bd6652415c0f7601ba1193e86505d0181b6818e4072a06612320882c20f9a0bc5077845b3b0ca8e72a3bce0ac431bcb27429f10a600c6f19949e458401229f10ba8c0ce455581558155c0e77075983dcc1f3e07d203eb0206817780faf43d423e49148c0cf30305016e01946c12f10d301f2916960aee438221c191b540db2070b0393c0e4c0c9f4328231bc19848670066f8b36820022439121e8ba746852342d0d0c8cf6033e033ec0cf40d02068b834c81a860d4b06c1836781a3e069c069708f3914061232207a0ccb972a41fa44d0fa2f8c0be00bdf05f1012e00814c0f5024721260110e05a4186182bb91f2e87044383289d81b540db2024e237381b9608d30861024bd0908847a023b0288c7b14aee848742439121e8a7b46512328d14a6052c052d01239196489420335103690e488e4a46d501b581b9c0e4f06ed81be8125e8cc242610238818de286e194686505d01831bc1f2e8cc25f250393d0f948daa05a581c10577503103f842d2d471429ed0a8005427c670a7b4675033ac0a8005426fc3090f453e2328d148c0cf31fca22de816fa0660074303b0c1fcc0fee049183d5d1f6c860a02dc0feb41f9c8a7b445b102b10a80feaa121c8a7b453e217511944c03f433d233dd19f48cfc467f233d80cf80cfb067e833fc1a140d1e0695834dc0d540d23069f81a981a3406d006a301b10434c0fc245a59019832f6852c052d01239196485ca203383d0d47aebdf24229090500988045e44a5ae3ad0f6889c6023b02f1813ce8c322034a2a7c15242aa44321017891c5c8e3346d501b681b8e0db3094a890b93a70dfe43144fe5453e429ed14f88a7d1fcb2243914f68a7c51eba14d814dc3e0f1efc8123925103de044438e3cd17bc049c46110a17811a60c52454f9011910e41295436a236a81b760708044d858e82ea212194dca0dc74328236a818e4a38214f6c033201c03d0d806c8a7d029b3ed5853e227f5fd6429ed7c52852c7d8b0a7b453e234291a1686864687233d80cf80cfb067e834081a2e0d32069f0360c1b3c0d1f034e036981a5c23ce43600ffc1153e09fd07a1b0028665cbeca4296029681b8e8dcb5f25036a81b640fc2436a038b80e0c0b4b7c4304004487229ed174e8a7d1ca9014d814dc3df902ee21239251009a745ef82f88110e04b8024e2102911a608a21fe821099252a84761ccf06d48200229ed174ebfc2453e8e5480bb89a1f45f1817c017be0be2113b012e00814842002d2020091944a74e094a8208d08e43fd007a1a26f47c8a0fc242d10222834dc2b3c17470a7b4651229b811440cb244f32109909c404760665a24290c5c06e65cdf1e45853da1751665c852c052d0f9283e680fc245a589d38252a27e703142314918640c3b0615083810bc48c7c08e08e2e8473b0c990d30f9207e1429ed14f8854209192ce4932f623b706cf2367d0da08b3e02d1033d80cf80cfb07e1234dc1a7e23ce5f0603d0d13faf91e1004890f453da29f17c96840e043f021fc092c0e8b0749839ad1cf4860a02dc0f7547d423f6d4675033ac0a80054209192ce49173c23b706cf2367d0da08b3e067b019f019f637e1469b834fc479c89fd1f060e6a9f810fda0434c0e7c45a5a78782002243914f68a7c45d3a32891a148d0b43432343919ec067c067d833f41a040d170691034c81a7c0d4306a58360c1b3c0da703440347c0d380da6069708f390d583f2a0547214b014b4048e465927cd07e5cbeca42290f7d948280a9304a5a1310098c098b04d181cd908ec2aa450852102918f80bc702210c2e866f439a90b482785485899be82002243914f68ba7453e8e5480bb89a1f45f182f7c17c404b802052fc5c137a2bbb5a3fa30880b489e16121c8a7b4651214d814dc08a20247232c913cc888705c30138809388ccb446fa18b816a61e45585b01690679c39f20800890e453da29f1174e8ca2454f827f41cd4beca453e814d814dc3ed546852342d0d0c8cf6033e033ec1a040d1706990360c1b3c0d1f034e034b8479c848e46592f7e472a4088705c30269d0bb8849c425c02f8811a6040a42422228808ec109a0800890e5f65a34ad0d2c8cf6033e0345c0d382edd091d3e2047af0a7b5f14a14b014b43ebd1f60a33d81a563e3f47af040044872345c1a7cf9120800890e45d3a34291a168686467b019f019f60d17069f07cd00d000d2e11e7212397bec845202630262c13462d1b50852102908ec0bca02210eae04194243914f68a7c4651219e919ee8cfa467e233f919ec067c067d833f419fe0d0a0695834dc0d540d23069f81a981a3406d006a301b10434c1232073e22d2c7cce197b429602968091c8cb242e5019a87cf20e6a44fea787853e28f5d7be48452120a013101296845e439b211d8138c278744f3a2a4818642aa443210a17969e4243914f68ca24651a299c14fa3e4d073528f5d0a6c0a6e1dec08429091c8cb245ef0e3cd1986285e06110312d41da209946612a0e967c0393e14f889fd6cb90f7d7c1b0b7f02d1335a85a589d38252a27e7337d048e422901179088409c629ed040045d3a34dc7be484c604c58268c4214840a45e381108419e117a2464a3b70cbd836791b3ea3e8467b019f01a6e0d3f7c190a7b454728edc32f606aa51eba33d81a7cf80e252ae8760800890e45d3af83c081488a204c581179134e888704b90270c091ca10a434622f7c0cf8841e0970044261733ddb1f67040045d3af7d9098c098b04d18842908148bc7506f0400453da2a397becb32e14892262c13bc040a4221045e8263013b850ac842a0800b8cd44d3a2288996cf7b9134e88a204b938eb8200229ed174e8d2b035508f5d134e8a8e44b9012e00a58210a420522f7d083434981a56283c108523d7841b1d848305016e07b9c3dd643b43dcd875f3dbd86e3a1b991b5406da07170393c1c9c9b4a0b48ed821004890f42ea2328d18b40f5b4f22a1c911c9c8daa036d01b501b9c06e6094a84309ed841ea90b48a47e1004890f471721c611c668daa06d781b681b8e0dcf06d98242d090c88e20239117f853da29f10ba88ca247ff81410146c052a04b78f5a517f423ce44d7233ec0d2ca3b74368019f00a8006a41eb983fec1d1c0ecb077f83e1c1f4e07f407f983ff1148c3c5c07dd216e018160c1202f1238b90e308e3346d5036bc0db40dc706e7836cc2184129508e28121974c40fd2446983dad0a148a6b06330cb29e2e0f5bd1e0e860a1dd70fb3430503ebc0ff00e9607c7baa183f60243d14f88ca347ff8f4cd149e0528073903ab81dcc0f7303e103e1d0f8c0cba07c7a33cc148c3c5c1c558ef281eec85b802d20f5144e9c1295187803ded77c48d2e467d81a18434c3d3b0f790a7c454f827f41e74962a1e7ea18b83c8a87244ec33c8693a704a5461e027e707bda66f81e74962a780d1ce542ea2f4a10bc00bc2074581ff178b807dc42d2016e1db04200914f885d45e638f27d0968096a04b5812d80f040f0746798291878b838ab1de503bad0b7005a402002f3710b440eee5e7c8cf380ca0862e1e7ea58a81db699be438f236a81bdc333150682299c113e16185997058d508bc898e669130da4b34033ec3f0cf37a14f88ca3454902a5c13fa0edb4b150f0180ee087785e71a18b83c8a87244725236a80dac06fc07278395c1456b16d2c9d30da4b81259a019f604c604d72ef61085429f17352bb8c1e2903bb979a889fd1dd70edb99e70de310ca08d0b43432ccb90c5c067c067d81a901a5c30da5d5cbab18401229f10ba88aab02ab01f581f5e8cf305230f28478b80a7c4651ae2ac77940f9242dc02bb90e088e0b4383236a81b5e0db20727838fc0e4c06505e5283ced13fa0c52431421998d19458a8780c0f625d118f979e2e016907c94f265167c3c9b02d23bb59e2e016907de429f10ba88ca35e422316818b60e9303b403ff919e60a461566a1c911b5406d406e704308790c3c5c1f7905b8094aa6e584012243d14f8bc6744670233c09280ed346798291878b838ab1de503ad90b703b9242d101d7170128a9f04fe812111d468dc74b15036a8780c0e2e08d18ebb84012243d14f8bc36443e821f808800e9646798291878b68b46779738ab1de5039e90b703c5545a13b8c9e28839f10b443a3275d70a7c42ea2f0dd153e09fd0735258a8780c0736473f25b097168164202b00e88d15dc8724472522b5c1b5406d607170376c1c6c05e258bdb38193b327069ddb22d1871563bca045b0168878580fb343f82ee4c53e429f1153e0550054902a5c153609fd1e0683ef50fb0879e4b150f0181ec68fb245b785b0923a416421d11a1c911c948e4e46d501b580db40dd3072b81b9872ca316d5a713c05099d23d292c543c0607eb22db9c0dcef4ddf1416e077eabbe25df9a34ad0d2c8cf6033e0350c0d483bf70281059a116a6283e2c5437d11e7d3ab61be88fbe84872ef891a568696469728edd19ec067c067d8345c1a440d9e068f835fc58de048e4443bab782002269d3f0c09ae50852319c77b08cfb06a509afd86d429ed0d340d3a06ab8e548547429ed19448d2b51dba59a119ec0a6e06331a189dd0b9a9853da15002464a3b706cf21b411b449f8604d7233d819f60cfd1085234dc1a8e06a2069b0775d4d78140a736e29f2772a0a7c5cd4aee6513fa3ba11c5581e79665a8d0a4685a1a19665c8cf6033e033ec1a64069c06970e5483f0c842a5902a8b4467d81b110d0c0d1a067f833f9a3f43ecd61948b6605b3b9bd856f0ce49dc9433cdc77422d8764e3b2e1dab0ed81dbdced1053e429ed0a54096f1cd4ae2ac6e748d0a4685a1a19665c8cf6033e033ec1a8606a4069707e19db7429f176e0875c4769ae26519e6380944ff827f40ea0aa5c1d473acf1db68fbf8eeda10a853daeda10a54096f1c55b899853e2ed881e6c89ff184c8e01cffbc29f1148cdf4614f885d44651a3078183e076403fe233cc148c3afa18970a7c42ea2328d7682383342da0ed29183c076403f123cc913fe82920b680fbf475f029f1759e3b3b44ff8c2646ff27fde12de2f265067033ec0d0c0d1a68fd0a7c5c4ca19e9419c8cf604b7834281e5688c25c5122208153e0a9b6f8f0b661a0c8d20c6e7e379d467d8de49426c1001121c8afa1d190ec186712341908ed87b3c3de8373f1bceae3953c6208c2493b833ec110c3792020521140091c8d17467b035f4174ca84d07ed83af814f8bacf1d6b227fdb7dc29f116cc0b1f1d758ebc475e48764079921ff113fe0a460faa21c791c7e8daa06d781b501b9c12950861209c875f3ae882da06df1110c04440efd8a2e5d5a43289746c11ac75c70a7c5d678eb9113feeb3275aceb3614f6852a04b7886993c6a888a0d0baccb909e00536095e04dac2884522a19448b7f05c1832c9746c0f365d5b0f2b853e22a79bfdceb2c71dc1fc214f889fd1d02a343919fa06c005d1aca910f2c888a09e694428651a1b511b5c8daa06d781c781ca4747e143c269e11a6121208d8e87e14f88cf34cf11ca9585625929cac429ed0a54481e14f68a7c47ff83ff518068cf31c7721b1913fe067c0799a69180d48052a0a110bfa060781828753487f05cac82db87e5c3f7c1004890f4651aea19119c08cf046901d901da690265cac838b91d768daa06e38387c1c861d6942bb1d1d87ed82e9d19449026471721c611c648e3346d5036bc1b6406da06e381c101c3e0e4306e7838781b663a644315031581ffa8c92486104a5474c40d9746cda1ed919ec0cfd033d034bd343ce95c74b01fc2121e8a7c428f1f658270030bc13781fb3461901880549c3d2a72b23f2e0b500a7c494a847150a3c3a391cd48e9391696e3fe0800890e5d2083db91f94b33a4695a34b919ec0cfb033d0345c0d0ce89e1f7eba3d47b32e5ece54cdcfc68321ecf1caa1dc4859f0168871fe3efe14f6852a0f1aae8650d341001121c8d9e43682368d19ec0cfb067f8342819f4068e0230249dc1184b96f091d165119470cf61ae50c2f0d0320eb853da29595f8417510af48af3456112cc8537332e82ea230a80c2ccf5614f88a3e064fa9b0c3284328d1bdc0e4f64e10ce7500006288200224393e5e048e45d1a11402ca835f6434c30ac1e450a7c46398290832849a090e3c8e3f46d5036bccb6c903464b416899dcc32c918bc1772174eae7019450aa3453e2328d14368a16463b08320503c17510c0c0c130bc50ca245d3246602e94303c0c480c43062301811075c403d1c9e8e5246d5036bc1bc40718504304004dbe22228088808860e0a0102938aa1dfb0e6c8de75678ae0be365639c64d24219e967728cf60a7606d851a141a52117f1e314a7606d8534a4e2d6252a886b08f8309c87edb9bd836d0e4e8401229f1736c840e074b233cc148ccc6214f887f04679829181d7ccc3a1b9c8dcf4374236a81b5e06da038f01c610d3c243914f6852a11e7225bc19f609ae4d5721a181a3432e8476f0daa682f0400453da2e9d0a800542091928edc32f60d9e43682368919ec0cfb067e834980d600d8616408c350516809ae426b2b291173c39814417825d8552015ca08008ba74205212f110960bd30ae5333a4695a34b919ec0cfb068b834c81a7c0d4b06cf0355c1378e5b608a008860815090e453da14d02050898a0547229583fe2731e1714ca12121c8a7b5770229f40a58048e4229011790884e38a5d262e8d5e2505b447610ba744d7213590974b5827226135a185e80da174e8bcb142b2cd104d3c2fe87238482611ce39431410a1b511b5c8daa06d78371c1b9ee4f61bc48de646d5036c81b9c0dcb08610486838c2470caed437890de48de646d5036bc1b640e2e0727838fc0e4c10be0f21862683582358d19ec0cfb06bfb8ec88ed87bd06e7ede421b068d86467b033ec1afa0d1a036829d888858cffc680acfda174eaa1d19dc8a8d4174c85d24f9fa33d80d60a8ba174e8c96599d864a85d3a2ae80bc82d5e3ee487762216341167ed0ba7455902b8d159e1ff502ee21791565426688b1cd20c23b61ef46ccd05600577a20090ad80b4f0411a23980b648b6242e2063c866121858625c29ed0a5808871a3fae398547429f1148cda4e0b40d02e14f68d0a0355083456e76117a09e0117a0b44338908c10b46683f04004205211211316e336174e8ca2433d233e919fc8cf6067d833fc1b2e06d003620a2e4192c864a46310317d72fc31882ee4269d13c689c304e10ccb822f4c2d80b44338a1e4521a642d133898789a3c681e3c074e0f198ce283c2429f1153c100f4727a39491b540daf06d726669a2f2f26853e2a38d1536e02e14f88a4206398c4550ca08a976791067a467e265ed19ec0cfd06958351c41a28d463bb727e9584e03af814f6929513f3a2d983de88676509b0802453e2175170688518054d82a780a900a961c27095d8709428e313f4ac270679c3780038f238f91b5406d606ef8379c1bdc0e1607170393c1b6e0ddb037b038480a3c05201c2a84a544fce89031c33815e115860ac20411a1789130c0c3b0fda826fc319437cc1c2d0a7b8401229ed0ba88ad702b602ba8133c05e24411ab044137c33311be60693c6936867608ed8d20db9b429ed1d8e0ed3433b0476c6906373f6ef70a7c45b3029187012890f453e2328d16f40b7b05be81fc80fec078c43fc2dd4d1a148686467b033ec0a3c052006c1834b80f688f57545cb33a83f638259a418d0646e7e379d467db79282a0015080a88ccba1c1486d6070901c400e441db50b190a7c5bfc22d98700c3809454f827fc6fa40ebe0a52215806c36b7c7443904a550da886d846d5036c81b760e1f070f0226d5c9c0b4f05c50b628382267809614c2704fd28ebe6ff308024487a29f11544100f4727a36a81b8e20a144670233c24242a884142403e252a9f9e14f6b7df433a033a819d6067602a0015080a8837ec5bf0adf5c53e429f16fc28a9f04ff8df8d6fca8ecf6f61339203a837d187fe8ce4879b49ad8509aa006690634191b9f8de7519f637d41bea83f69bd9427f413fedf326ef429ee14f88cf3075f029f16f608a9302a602a7d0d842e9d19448c1a060d81839a40c17511946856005b70d86d41421295436a236cd1b5406da038201c200e3c0e3305772ce7815ae0cc242f1230a9076c1fc16f243c5a523e05b810508de81252a86d446d9a485422280daa036d01c781c860724071989fc4625c9b90986c2b5c2ce42db898a434688eb430bcecec30bc09d88deb437b236a80dac06d407170378c93ec29ed0a38cd061efa0b4707ef83bcdbbdc11811184889f04410ddf80ed8b32d076da66f93c64834214f88a43136f0de259e606f286178275d3fd27fde1f34ddd21e3c8ffd428e1fcf844103cbd185ed9be6ed0ddba1d0c0ec303fb03ed96d22d0820e800ebe1b4883f781e2caa811f67090f475f0dd51125c0e9214718a3884fd2b3ce038f238f91c7e8daa036b036bc1c2c0e2e0727838480de4dcda0fd8dd2208c088c2444f822086cde8c2f0797accb41e8686201b3819be853daa38c51c430b81b4f0dc1d6e7a8f1e428e0ffd86cba47646cd4c2e0557edc1e138e2a3a0800846044612228da3bc2009121e8a7c5b83a21f410fc04401b8903a596e300e7e5b2c811811184b71a4521810e822c6928642e40174967b80d7d5a3f033d81cceb31a0e8d0e6a83992dc39b7e4175116dc056005772762115ae42a614f88a4602dc09d9937c429ed0a30051c051b03a591cd685b84da50a7b5b4f0d85c61700fcb5b7fa3c590a381fc21e2cb6fc0fe136591f9728b94761040044872243d6dc236c9449581d716712046044612670c24ee089f044303a8d081486200cdf211400e3c848e46d50cf711c1c0e1602e42a6a820022009121c890f443f011001cf8b389023022309338612770443039a9081486200cdf211400e3c848e46d50cf711c2c05c8167536b507e1047ec6d3c0f13453da29f16170129507e521470517223b007df2d86d0a3c052003d923d4d5aeeccea0800890e59c481181118499c3093b822180814845002472345d19ec0d7d05d322dfc0fd811fb094a83f2d16dc26140cdf07a0853e23f7814860f7d6c43365902302227c6cca365c03de2670c79d4c2e10b709d3a1fb4365313338243d14f88ca347be8d95116f40b7b05be83bd80fec0fb65b330d6800ff08fc2467982d1c6cd0b659023022309113e08821b37a30bc1e5eb32d07a1a18800c50929416750c524ce2858e836a2af5d1b540c3b038f062887e722dbd88acd3fda86c11811184889f04410d9701e74b32d0793230bd04a4188013e49e320c510d0a4687233d819fa06c03fc136476ca507d46c690ba746512d8850c540c5707ddad6381ffab648556535b599c58fd38200229f119e6100f4727a39491b540daf06f1036b80e30363944098d3c077542e9d6c6a8bb61a780fbb9b19ad07c3e4429ed69e00fbd4f4d0458d1376927d18b18a084500c079443cf23d491ec6b32d4295028dc0a68ca961de436166bb30fcb45b7053e866e24c9616dc14fa137213259afe360e82b028e59afa816905c98121c1b082d7f07dfcd8387dfc678038f4a38c4fd2871e471f238fd50960daa036b036bc1c5c0ddb03790458d1376a80a091c0261d158615e23fee871e471fa36a81b5e0e2e037920aa8200224396712127b093b8670c08c088c24443010290840045002472cf710b90080242d20b930243808234948a38b91b540de2038f026ed337c097b1e4535d75ad00fb387dfa2d1c5c9827e94f4d01c791c7e8daa06d7838b80de431631414826ed1374927d14030d70c0f2cb32d0f410a7b46852343919ec0cfd03cb21ea91ecc8d170360014a814640ba65a0a85d287fea3f1d168e3153172609fa53d34071e471fa36a81b5e0e2e03790c58c505209bb44dd225b8500c04c4332d2e59163d04004487278c46b32b3890230249dda7ac1001174e840a44430156811848ae342ba2342917c4a99667163bbe0800890e453da29f1174e8c8b033b0866423b634831a87a258c0964096604b381e00100e080b05d702ec814863531457d0d54408c088c2444f822086aba0ed75a982221c6a4e2e48460501820091c8e2f438c22d1c08a406d606d783b691bde0dea0310026f82ca4b02214f884e006178d54c0edc897a052f0d4e113b4ad7a5c910a7b451bb54286852342d1a1ca967067b019f019fa0d5e035701b0015ac0ba642e922b8d3f962afe121c88c24ff4235f90cf80d060352011213fe0049a141f0a7c44bd0297840408daa036a0373901747c683bb42d1c5c9827e9438f238fd1b540daf071701bc9a6f4243919448d17434621a3967b88cf6033e033fc09480d3706be81a101a7e0da305d32d44c196493fb033209ca865122e480cdc0cda3e8b34ff07ef0b9746910a1b942ba2a4f10d0c8d0e467b033ec19fa0d9606cd01b0069f8174a174e85d805d534d2853da2e9d194485dc42f4019216938325a108e04500571a12393894acda14f88674054f033cc201ea19908ed8393d1ca48daa06d7837881b5c071817240d20c69bc9e9a24fb0ba75a5ea176017640baa1a6907a6862c609bb54108458d500cd26e14f68ba7465122fec43728ae759fe8342d0d0c8d0e42fa019f019f60cfd0365036680d800648432522e99198c7cf63d340400453da2e9d1944b16304ddaa08422c6896e02620a018332c349b5a48a202c0bb8ae5d10dca15d1527886864687217a019ec0cfb067e836581b3406c00324232590ba48cd724f10a7b47b721eb91e0c0f3647a5214d00a540a321952b32d853dad2211dae8eda476fa1db90a68051a02953476820022e9d081485dc572ea9d486c1a7bc86c341e6168d21e8a265829ee121c88c248f52100108c088c2422801108205429ed151ca874435521ab11ab48cf6067e833fc1a2e0d0e06c1049182e9429ed54b8332d46852342d19ec067c1073a1a70996429ed67a43c6a19f6068608c10400453e22e9d19448fff027d0d101176605da060d0306c0c1c0cae065783fc90a0009fd04ff83c690f448798552e0a98c665a840a46852228819ecb2fe14f89ce54280027f413fe34364651219600ef40f9b6813090e453da3289684285240525014981dc40f6f048981228194e0caa03c921e710f0ca937547b8aa710a8833ee5265341f68372a810f19040045d3a2a98154eabc2682caaeb0ed50d2b48ec8d2e86e3848495408f1688f3b352955d0a7b84dda91944dd42e9d543a0ab20f7222b8d178ecf1a1a2e0d9e53b12a811e2f0ba642e922e499ef4360d1b0c8cf6067d835f40da0c4fe19f490105559040059fb215d11b068ab7067b0a4f020541001174e85744573a2adc156c040a456905dc833d233dd19fc8cf6033e033fc0d600d7d06be01b100ae885d245598a7445cb436a838d413302f142e4c9444b9c44014345d0d1c8cf6067f835f41b4612320ba52c200bc50de2493606f284fdab3b8651a33090b88ba2a0e488e4b46d5036bc1c9e0e3f5d070e4a4a218a1b85f105dc8695a34b919ec0cfb068b836781afea88219448cb245c920e08fc585dc85c90cde833d233e919ec0cfb06be834680da0a8821f36ce9a1d0e090e453da24681d1e074a439e239ed0cec7c6a116408b361170ebf03bd03f881fd40fef54d9a1f693f041f820b8806163af7090f453e2328d151e0a93029d029cc1984892f430b2e57853da33a819d6054002a101510665c9d6a16decd6e24f68d0a4687233d819fa0d1706cf30ab853e229c8f57430a8fe0c14d0cbdc17510c4c89f346159cf1853b81880e8fc3ecd16ce0b6a19b9a29f119e61fc21f96b35b0fe10e3348e2a1b681b667a6a0860042e0815040059b2218c025e88b860b1aa20982374243919448cb245c3a31f8091009360289274e023c4cc88b62c34291a1c8cf6067e87cd00d802e8e16de5b16088c684a121c8d0a46872ccb919ec0cfd068b81b00091c894a0ba50414081508c2493b82218ee9c13b84dec2d286138c5a2174ea8b90ee22c2a90c9484d645e92d5f85d3a26b909aca687425d32ec8617883ad13acb16b137f062013df0c720bc50b470fb1331614f704004461211810884a2ea14f887244725a36a81b5e0dce03801ee58f4d21b511b5c8db346d5036bc0db4071e3c4d08a20229315d85b381d01987c34291a1c8cf6067e836780d58583a23e417521fae05d458b20c9b517f40c0e0603817891c5c8e2f438c238c91c668daa036b036bc1b6406da06e3837481bb40deb06f9837f81c3e072406f7839681b9e0dea0729037c81c3c0db319728fcb867f2263c19fe06c40bb9088702302251c247429ed14f890c208e2ac458651c09bf1955a294c151e32d2196c227ec78b43c5965aa0ef265a70a7b451b07aa995fb2ca8401231cc11ce048445a78213c0b648837104707cc03d521e8114f6b2b142a0014d00a6c079644b78b13d617c243d14f68a7c452f02988140c092f43e601e810f54b2b1429a03d9908f4aff60800997b11db826b909ac8973509f0a7c4551a299c653e32970cddb2a38cc00a7b8f1a8f22878b23bc80f98329c0f410c7304738b1cc64f429ed0f548a36194b8afc83cb420096226082344c30213c13ac848446178238cc32c243d14f88ca3594182a8d14ee0a760661224bd171608e364df08024487a29f119468a8f0ebd0208d08340837024222d3c0b648b62464b8333833580cc24497a30fcfc3c8ee0661420093b0a128264868e2e438c236a81b5e0dfe03920373c1ca40650464fa3f2d14f68a7c4651a42f533500c73063703c591de407cc061101ea9198490c20b62a28d819060ce20551a3d9914a609fb188881e59185e0fbf4f4701e8157f4964824650a7b58b283f2d1e2c8ef203e60c455234614530b62a27ec646490c24481023f81b9c9ed6234b0a7c45cd0c72114a60a8f18f68436d0e488e4a4725a36a80dac0daf06e70379c1bdc0e1a0396037ec0e200714038002d3c64268c7304738297c0a600b6342d9216185c7c200914f68b9a03d5228d864029d7a0411a1068106e05b245b1266c018dc19ac05c7a1899185e299a0f40b1f803cb2b20519f6068603680c2b02464b196121e8a7c4651a298c14c40cc24497a1751187c1869160e05e2853da393d0e508e524395259081b5406d606d781b681ecc8e1f071381c901bde0e47038701ba014660650464fa433c2c6c0b4f063981899191487aa461102f7862221ead03cb248c8185e2bfa0f5507a08487a29ed14f885d458cba393d0e508e524729a1ca92c840daa036b036bc1b6406da07b3237f81c3e0e270392037bc1bfa0e17072381c381c1e06e8051982a8d0ca08c9f4867858d8169e0c730313232290f548c2202fd0c4440f2c8c2f02be07aa85ca40a7a44a9059e886da1c911c948e4b46d501b581b5e0dce037c0374c1cae070018bc83efd62cc07a05856234290d0c8cf6067d819e81b060d2e18b501ea92890aaea140f0802441b09828487a29f119468aa358b6833090ce4053c0313224bd0b100b135d1705c40637237490110a7c853da28d986a42d283d30c2a20c40a6d223a43f2e182cc55a100485d444dd226ed132c04ca246904004487219e81a2e9d9e0ca08c9f45fb128987e5a47483d345b16185e08024487a2d1c59a627e958a28b80151c4089a0226024bd24cab91a185e0b471700222680898b8420b4c2d845d050ca245d3217490b8043ce14f68ba747ff834291a16868646872a1a519ec067c067d833f4156c0d83069381a700d900d2e06b181b000bb8a8b40573a2e9917d605c0026b226a9184c0a82051b08fc425e436790da08cf6067d8361958e47a608e2c1fb01efa9702100488333f130a7b5640a14a812de0cfb034301a681a740d570368011813d60923209fe09bd8487a328d2d8a8a4e0527814a014a40ee307b903dfc1f060f8b04910249c196c0cba0adaa5120cb5c2d187db420090ba88f76586b894fd0c508e2e4717a36a80dac07040392037e81c8e057a4579a327d158c0bf20411a215c10acc3560d440d4a2cc506200c51241752d38f7685150c8a820022e9d51681e4604d728a3c26b42009121e84680a240ea685a32a818487a328d16f40b7c07aba31cd551c20090ba88aab02ab01ea115dc8c730383251283284277c4e5c8dd84d3c29f1148ca3ae616486c0467e834398564c2bc0b44164854410d17467b034280b44670e0d80a8821b0c0d9a6135309c18528c24d422c37391b9e86e846d5036bc0db4071e038c01ca8fb1c36b93c4e47ee5172325a1b5c9e273e9d0a7b47ff8278d6112279a1b7e8dc246d501b680da80e4f07210403d5f7c2009218c243e14dc18721686a9c614f68eee4f5782569841421790404c2011804c1fa1dd6b0795fc5307b11d80bf89043c29ed12b43011181a8c07860a8076c46178bdb81db68ba74d242216c10be067a467ba33e919fc8cf6033e033ec19fe06820685035f41b2e0684069f834680d3406d0036201929137805dc42f90677917d408ba13cd090e453da2e9d1944b0310d24219e919ee8cfa467f233d80cf80cfb067f81aa81afa0d9706a901b400d880c9643252177118fa0c7f065928da1198e0cc60547225285d14a2e50d888cff067f1a48980f02e9d08f81a48442f819e919f48cfe467b033ec19fe0d0f068f0365c0da006c4064b219295fde177234908ca2433d233e919ec0cfb0355035dc1afa0d970368032595fe8192a14f88ba74651227fc13fa076c476da218c3490885f033d233e919fc8cf6067d833fc1a1e0d1e0355035dc1afa0d97036801b1051720c9643252bfbc0bb88c5e0631032c957700cd717450ba746512131818fa05f20906a8419198e0c5f031803318110e08df093904004487229ed14f8afc2427d027fc13fa076c476da25685e4cae8d1749a33ec51728bfc0343034681a7406c450a1033fc19fc2ee042960123908a4045e44e381108509e269e14f6af5c4270030bc5edc0edb44fb0beac12b40a7c57c6a2fe851728c5246c1a38f919ec06d6068501aa80dec09d642a62fa7853e22a68201ea02f13ad090f453da29f11946871e471f236a80dac0dce06eb8393c0dec09d644eba294c151e0a62053182208151c892f4661214d008bc8770444fad1a820022e9d1944a31117b808dec56c609ae426b21318131605dc46c1a1b1119ec0cff068f0364c1b2e0cfe064b2102912e604160415031ad198e0cc6024e2c2882002bd885d3c29f10c402f160627a1c791c7c8daa036b037b80dec09ef454789d695cf826b909ac8bd204bb0262d074c29ed0ed884fc1793233ec1a34069a069d0355c21f62e8d17a78ba4d789429f117f428b945fe01b1142840cff067f0bcf45e548aa20861237390dd08daa036d01c780e54ba0e0800890e453da29f10a40051e076f21dc10a54096f0b1502a39134e89bd05350263809c8848e4445840a977b03b6d0c402f165e490d86145ca3ce853e2ba345e248bfa145ca66f91b0c871e467d836a81a340dee1754a2a3c4f7c29f10a94100f4ec689ef8487229ed174e8ca251e728dec56c623c111b9833ec43940d5306ab835e80da005dc57338360d0d848a8e467b019f01b2e23ed064b232c946d0894a47b72e9345fd0a2e51b068d8646c3a1b1119ec0cfb067e833fc1a140d3706a3835dc1a3406d006a3033f821f62ee04529aed882002a3a958508887022f2228809e0285208150a7b453e2bae90a940cf206778403d1c9e872846d501b581be60e4306fd0391c5d862e671475214d00ee08c8714570a7b42d4031dc142e0ede4295025bc0c64162a2cc50a7b453e2baa51b540df306ff01c781c860aa346292299c51d4852a1733a3b790b501eda142f090e4487a29ed14f88dce07278ba0d1c7c8720436b036c80df40e020551a299c51d4852c0295012391dbc894208210a1691e7233ec1a3410fb17468b2b91ebc2ffc4274b1aa11c612821946ae834661238f90c2c06d60709058c93cb8ca3941787d405cf48daa06df81c78506c9d5524b10dce07278a0d940ee49621c04ac0346d90301c0e409fa6106c130a0c60b9821b8e8dca46d5036bc1c5c0e4f071f8b920fb1c29ed19448a5a0296032c9170eb0de14be412218c60cb2463e85dc85d3a2ff817f61772107c261e0e10ad941c250802444b817180940841e3af7090f4651a3398095429ea121e893b11370db348fda1b681c6605d446052d8584012243d14f885d44651a1c791c7c872046d501b581b6406d4036e037381bce0e1607170393c0dec0e020411a24bd137e100f1714230ec187c05e24661225f0d08c200914f88ca3570f21530151e0a6306612b035172e8256121e8a7c42ea2275912f8122e02f122b6c167684aa04a7012a0154689b2085908024487a29f10c402e02438f236a80da80dce06f70208d125e845802651e19862723028fcd4b7cc5b18ad894627a31491b5407184310018201bd60daf104ca37a94384200914f885d44651a1c791c7c8daa036b01b501b9c0de706f7038181c2c0e2e07278374c0dec070207090395c5b3c2dac16dda18805b9009da44bd825f0245c082342f127fb113e68c0a02a4029dc41500cc2458f2334d41528b5f0acd090f453e2328d151e0a620531827cd125e8cc2426502658172e056e1677080242ea2328d137e2cba4a7d8275d1984897b04be030f8172e082342f122b6c59dc20095b4c09bf165d2275d08b0736a1004890f453e222c8116608234497a25ed656c200914f88a9302a6013b113b489bf44bd848b80c407e9a1b5406d6071f2d8c86dfa37091b5406da0721038b81c9e100f02ea2313d18a48bef030405e2871721c611c668daa06d781b681b7e0dcf06d987d4141b47ffc717429f1153480c619448d2b4697a33d819fa0d9e06cd832590c948c7e063f832c918bc850a08008ba744b10397c0e98077203ba03bdc1df80f035abb04c60bb90bea0bb9047a12ad10fb468ba34691a368cf6067d833f41a5606b0067d03618516809ae426b2b2780bb8abcd425f0498044b8b4ed5a4a8dd343752375916fc06d606d7836c81c940df603850b4c8349875ee58d2312e093008970efe2d258487a328d1b9c0e4f1695ab024497c311c559a8c8303212c6985cd02e3811362c7a19468e4f039603309190686ea389435f60800890e45d1235f519ec067a068b8b46d08148454091d2d0f121d047a581d0b7e1745040046bea35fd19ec0cfb033d034b8081484b813550d1706910252c2474243d14f885d456018b33c121e8a7c42ea2328d4fd2a3f9038f238f91c7e8daa036b036bc1c5c0e5707258178918e4064e4641833090a602c1b103f8aa3853e217510c2c0c2a104c8b38858d285e2429d0320c1c5e9eec436b03969662c29f119468c07032109fa50e3c872046d5036c81c9e072c0701033090a742cc515470dce55f3a36a8180ea07e181c05e2560c238b90a600daa0551a395814e62c1b125f090f453e22a3c14be0ce745cb892f8200219e81a7c040a44c589e68487a29f10e3c8e3e46d501b581b9c0de7037b024bd137e0a6209d9237b56c70a6213b50deb437b236a80dac0e2e071f0af151876313e174ea3ce164e0b2780bb8abcd0979040051140ba7820027ab512e684be11ce0a7c4679831cc16de05b2470fa1c411c448e2346d501b581b6406da037c01b901c940dde06fb81211193c84c2050d2289c503c361851688f3a121e8e2f438c21b581b5e06f006fd0373c099c092f423d0a2e82950a8e853e22a8d0a188a26140f090e42510251c12942bc217452b9f47b905d44651a30a80c2c762e121c8a7b465123ffc12de052a0b150b0bd09102c4f43000a2d11b068d87467b033f41a8e0d8f161f23518184c86622cc5090e465128f3947aeabe1467d834ad0d2c9668469d033d80cf8066204e72350c0d4809323eff0a7b4695834dc0d5409a75535a13b8547424391b068d86467b033ec1afa0d1a15018ba28487229ed585028b411e728f5d19f6afa6121c8a7b46c1a361919ec0cfb0355034688644328d19848c7b0641064e85cb9454830b031bc0b8c334e413283ae0ce02cee121e8ca345cd024fc19a42e3a089804c0107f10c2120d0b9712ad0ca346eb8393c12ac8b97198505d44651a178941d69d6d0e310dfe4701236a81b640e2e03902bc58378037e83f1028aa14f6853404c502a39476e04d6435527e0145a48f5d0a548ede17041272209486284717242381b540dbf508b0d1a0863a3b786e72373d1b540daf038f01c615e2c243914f68ca251e728fa019f60cb2468d0355c14dc8dd60ba886d446d9a36a80db4071e071981789181c0c2a18a5040045d3a34bc0d6404d644d722fac105e2b9a0ba8a7e9460705e28487229ed194485ce05c101700337a123a091c8947025104268487229ed19448cb245c3a19b0126e2a3a08008ba7460108ec05706ab8615cf826b909ac8bd204bb032591b2e8d9b467b033f40cf406b2444d090e453da32891a5686964697234bd19ec067c067d833f41b3c06bc06ab835fc1b360c9643252317819648cd7033602e89151c8937170f0ba745e9817a109c42e9d46f62b63026b2adac56f284c8159fa17713f00356e08008ba755a7010290cf48cfe467b033fc1ab60d97036202afc0c94a12e0bb90ba7435821ac919ec0cfd06c18366c42401772121c8a7b4651234ad1a5c8d2f50a1233d819f60cfd10e3235ec1aae0d9b032903259198e0cc6054722e8912942e5a174eab4604d7234bd42848cfd05f50366c32541001174e882f057322fac0bb8aa690d85040044018212cfbe419b865941d7957c4866d16fe0ab2082e8d7e8685035f43f92230a174e85744573a2afd1ab686ae467b019f01b06069602ee22fac26b42e9d561a8cfb06bf82e9956140c9646cda33f41a5e06b2517b0d2b03582a95830002ad8561aa86902ba233ec11848d6646838112119fe0972034c09ae85d3a34b81ac6a2f6174e8ca242f4033180ae88b8746b1219f035e435f51afc8d7f467b019f019f60d8303570358c5168ab3a08008ba75575a2a98154e0f9b03e801f5015c686b0467b036782464476e1de4ab2e1004890f453e22dbc18e608e708e9019410e488e4a4727236a80dac06da06e7038680df407100373043080908847a047b024bd169e0823452f869302d942afc2ba429f1148c193a1fbcaaee433690eb54d90400460103259428404d646cda212c19fa06b215cf1fcf1ffb0400455b810505adc3f69540c151155bc19414ea2327e14f6854002a1048c9476e0d9e4368233d819f606b006c32a95833d233e919ec0cfb06be81b40174caa1a0ba511c13f59065045b1a39290dac1c42185e0c524ce2a036833d233f919ec0cff069581ac00d880ba7545a0a30009ac8ae745f585dc8200235f51afe8cf6067d819e81b060d2e06b18a2d00ae8aa5304d7220bc2054100153442a7254a88a6cd1afa8d7f4360233d819f60cfd033d0358c1a1c293908152a4608012a4154a88a6cd1afa9f80546b0ab250d5096f3d61057c1675067c06af8ad682ea22f6c2b3433d81abc2b5a14f889ff03cc212e0088408c249ca09cb8487219e919f48cf6067d834281a3408c248f584608200234b81ac604d644258ae7853da14d122242439118484604441a85082002a68852ca040a467d2a86d0ccc2d1c3f14a87451682a35151da345d5470a80a5440aa2b46cf2156819ec06b00ae90ba746bea35fd19ec0cfb033d0358c3f160574455985dc82002a8811b3c86d0467b033ec1a560d5b0358033e85430102a121c8ca249191ec686c327b3d19f6684e121c90ff194504004487229ed174e8ca242ba22b9d15a4084b026b226a90a880bd302e922e990bb88d864f67833ec157e86d021ff05ca091d040045d3a345d1a348cf6067d834ac0d600cfa06c301029516805744573a2b481096a4fa0800a9c414d98a78053d429d8468baa79c68d410011b3c86d0467b033ec0d600cfa06c301029516886f6539e29d846cf21b4119ec0cfb0358036194eb448c853a62e9a516829d142ae05748919048042e942e9d5168a2d6174e8d17468d233d819f606b006c30a2d00ae89f7e02ae05dc820022e9d1afa8d7f467b033ec0cf40d8306b18a2d00ae88ae74fbf015a00bb8855c08151e8e0c4d090e4651216e816ec17420800a9a7046126ab90d0c882f067d8358c2ba410011054082b04d727dec2ba4a65952a228b446c1a361919ec0cfb06be834680da012320ff70ba68200224391944a98742dd02dd80ba08d7f4360233ec19fa0d630687015d11056230a08008a7b45d3aa5d10a8821b948ed834290d0ca8694573a33d819f6055c04178360c1a5c05dc45f589aa82002a5bd50d2882b04179aae8200229ed1184a1b94415015000a8423b7135d0d0a4ce0200794ae8a4f119ec0d8306cf294a850904bc8222017085814243951688d8346c3277ed19ec0cfb0685035f40da008c249191f9b8487232890b740b7607f101741422ca2d208008ba74919086e523b606865434a2b9d19f6084b0569034b80bb88bd313550400468501ac008c0884715cf0a7c44fe827fc0f38a9020f250ba7433d233dd19fc8cf6033e033fc0d600d7706be835f00d880ba642e92a2d0170e8574455b07e0c2ee416e052269295436a236b91b668daa06d781b680e480e520719a6d2937226e0820022e9d0d548d5646aba33d80cf80cfb069f01a701a5c2852142b010294214898b50bf0400547d8102950a48442034e241444614262c114404604cd909e382002a2d1168c0d834362233d819fe0d0a069b833f808c0a852517505b850e30a7b433b0a2e5151c96561b070b6e094a857a8eb5870486d9a4051417c38b82f1429ed0cec0a8e43552355d19ec0cfb06c1834b81b3428b83b89040045d3a26b909aca8c543582358d19ec0cfb06c181a180bb884c80205220a84614100115ce8574442582adc20542e9d1a5606b004d722f4c2ba420a820542288205453c85d3c2e9d425a8bd2192d1f7e0bb92861174f0b7f055902e9d51208cf6033d035c81b061274144d8177117fa1f8b46b1235990cf80cff06bb01b280d3005ac45aba26b9141c31aa174e860002ba235891acc867c067f835d80d300b5745e909ae820022e9d0d600d6b035d035f415c6857442e822f880c0005dc43612361d0d88867c067e833fc1af80d73067f02e5924e8056802c8016b10814841415ff0a7b4547276b05d344a55383426fca7dc10011a140d2b02302211826b42dfc5abc2e9d1a148686467b033ec1b060d6302ba2180017fa177217be13ca0ba8871e471f236a80dac0e2e071b0a0e82f142e9d12e409ae45e389ca825c01108272422982474262c2054a1308bec16e03f8436a8edec1c791c7e8daa06d7838b80de4a10e1004a842121f121c50431f9004632118908ac08ae08d708238edca25c84d3c2b0818540c7250090442139d08024487a7e40248808c64231286f0497c1b511b5c8daa06d781c781ca449624cbe117d46d50393c24b08e3f46d781bc822c6a4651377071e4fd3080242ea21c791c7c8e3f46d501b581b5e06d406ed81bc8252a116344dda82a8501405e244c3a2fdc107c15e210048ac204bf89c1c2bc420092b7e1752178c05ee44b720d1853e29ec14ff827fa45230ed2853e229183a549fe14aec3e3a14f8a7f44783214893aa429f14fc08a461f1f05d44651a30a80c2c05e2463d833091904326e0c50a48b18a5080242ea21c791c7e8daa06d781b513dc4200914f885d44523056e50a40051e074b03f591da60ffd07fb81eb91edca3b70cbd848c94d0e962706cf236891b468cf6067e833fc1a6e0d7d069b01a384d78257c079b2835c4eae0fca4ffba1c791c7e8daa06d7838b81c16057a4579a2b08158605e2456d082393c683a581fac8f8e03a503e3c1da60ed207fe83fdc24648d9e46d1a33d819fe0d0a06be81a381946a75707e5286e0218420a113ca818a12076314a0e3c8e3f46d5036bc0da80e2e07058835ca4e49d094e9c275013be278893820ca3875f129593b2a78585a1275a862921c791c7e911b06d5036bc3f660e4f0725a6d284012243d10ee087d043f011000e5c0738074503a481cfc923246cf2368d19ec0cff0685035f40d1c275713b30e7c8ff9040a93b0a42c418540616104c86288629276210e3c911b0575836a81c2c16721184844204439dd385bf816883e5e17421df4078011db9dbc939705d4873903ab894ac17510da88db350cb236a80db4071e0392038cc0c50865053960c9f8487a17511946a70645270293c0a500e720757032d81974272b1379817510ca08c9f53742382d1b5e0e3f0314231490bf0786a100485d44717238bd1c668daa036b01b681be60704072181c901bf40e4706d9815e915e68650464fa17b00bf40c7b538603d7d4e1e0823442b8215851542009107c0472142d050e1915080248b1a26ed12fa085710470ca3537c238b90e308daa06d781c780e480e520314231490ca08c9f4333109e82ea29b391b540e4f1376a392d0e4c8daf06d9038fc0e0c45660ca08c9f485f09ba1308818a20ba8857a53638af3936c88028401238b90e309161229508025367236a81b9c0e4f086109b490e4c8e4e4895a36c80db407060373111d82ea2328d0ca0a6c5193f05d4438201c900af48af343282327d0bd805fa0bc50c72063790d582ea2328d1906064221c7050a44c70236820542e9d12de162a1068a26f4178e7ac214f88fff02d409aa41d1c0ecb07c381fd01ff885b6052304854252a57e20f98090e465129a31148e052607bf03e390b6c268e12bb0905c0c508c524cd4230880e488daa07170393c24b0102307bba1e49111421a649ca04e6853e2216934449a011f0607f212e10ff7852325ed820021359135c898e04b9840a831429278629429f14cec88c7039703aac0ec00ed242db029184bbe5b164c24885a132d03a580e940f8f03fc03b4c1e0c0ffd0cbd82db8397ea6670d24079085218a7c8401237880e0809ba42bd22bcd10ae499a0da88db346d501b681c6645f6194685b6132223a0c1d0c0ec3077b01fd80cb426140cbd818a118a4a5761324236a84c421a480f1906d407170433d252e951e0800890e5319a21dc10f4087b072d839bc1d1e26140919236791b3e8cf6033e034dc1a7e96d214f88ca352e0a39c81d5c0ee307c5832d832f6261405230989834903c3a0c508c525310a36a80da8977a100485d446f101c101c7409bb44dd24c5015e68bd705f98215c203018620e3c9d864b4f08024487a29f14be888ce0469024a81256091f0769a16d8148c0ca345cd0905c0c508c524cd421c911c948daa036b038b81c9e0710038a0496033600b6346678b8f92eea3a481f1607f607fea16d84bc29792482e06284cd421c910e4c8daa06d9038b80e0c4c5a14f88a460b1e15d7853e22918242a4a561c5c94fe121e923251db865ec1b3c8d9f4368236891b468cf6033e033ec19fa0cff0685034dc1ab60d6b069f836181a6c0d6a0347096e5092c092e074b216d84aec24170314266a10e488daa07170393c82541001121ca5a1421e021e822f4328d0c508c5246190308813ce23f1039a23999187e0c2e0615878c066141c791c7e8daa06d7838b81c16951e14f8a57252cea29183fc429f14aec0f8f0783014800a3c0b6e0adca1eb91edca57c094a896291b540e2e12a3a96201c1694ef18a508024382257592a3a1c111c168daa06d78393c1c7e06284811840d81e6c962a1e9521964fa7030881e6c896f0b151dc285230a7c82bd22bcd158c82ea1004890f453e2328d4a668942129d895211c5c8e3346d501b681bc40dfe038201c780e480db3031421fc10b6c19a8432822938149e0528052903b8c12440cb6065d031cc15468f4e494a812c00af48ac60cb5a208d311c8997137525460fe11268100505b612a0018a14a7e90cf4ef686d487bea41783142433d0e4c8db24a230ca3432e01fe10b6c250f03142945d4a4e200a1004890e4651a12390930250e432e01fe10b6c250f03142945d1c5c8e3346d501b681b8e07040392036cc0ca0929502bd22bcd158c0b5f0411a21584854433d0e48872646d5036c80da80706094a9316928105d48487a17511946a482125da16d8497e8a4f029403b8c196c24f4438f238fd1b540daf036a038b81c8c0e0b07258529c193e8c8a42fd04a54579c18a118a48c320611093851c5c8e3346d501b680e080db3094a84c500af487bc42ac01688088811b60b0510cf4392239290e4c8daa036b036c80da806fc071d837980e0c24c203de246d8499e0f0e505523fa82ea292701e4c89bc0615840b40bc48f3a42fc02fcc09e48a2b04c50f5f82ea21580185482ce482e06284cd4276fc3924328d1f1e0f061244818a118a48c221255a1c611b5e0e52066121858185c0fca50d30f3688f42393d1ca48daa06d7836b84918240b524a03f29236c249c079b230b818568266174ea43a11e72223c15ee09ce4581a2f2c99dc2e9d47f29ff705ef03cd90bb88972044389ce890e117d830b030a904cc1c791c7e8daa06d781b501b9c10c248a9090f453e2328d19740cb31230a90310e3c8e3e471fa1c811b5406d606d7836c80da80dce0717037ec0de40e02090e024bd415409ba44dda14f048ca0a663dcb080242ea225f412fc48aa3b78240b522e2903121a21c7a488609bc122903cd93e9c240c471fa36bc16dc1295413905b6120b818a118640c3f0cd421c911b540e2e07278408c480e0f224791a26282794328d09c0243503f8216d8242a24170314219c9219446d8111e0b3f02c1256b4efec393d1b54071e48190a7c42ea21fc10b6c2407120b818a1187419a84392239291c968daa036b036bc0df00e2e037d037ec0e000a070cd80178915468bc6053328f25068c42c428a6911b3f670ba744c5058a8134e8a0305e5828890be01772187c18a20f2085b6090a88354b62c320c193e872447252392d1b5406d606d7838b81c760e3f092c03149293018620ba88e4f4729236a81b5e071e038c042a462941001121c843c043d84e6853da32891aac06cc11bb8a8e85d3a36790da08cf6067d834ac1b0c23ce426b226b90e6884c626790972135d0ba746512331818bc8462135c8972020022e9d135c84d6425c0131813168ee619f40d2e06c3026b912e48eda0800880244b7012e01434840a447501080411c1001174e89ae426b212e012e4098f04c7084d42ee430fc4f7c585053dc2e9d426c177220a016721bb40df302610a1b82002243914f68ba7465123ffc466ca13a11a008df512c60966072f03a5c10161dbc423e034ad0d2c8d2e4697a33d80cf80cfb067e834481a2e0d2206cf01a700d900d5706bf8366c0c948c96462f832c918fc066c066b823c8151c8ba242e9214b016fe048e46130252d08b8272e0ebc8de210d647c2174e8d7d50938d7f83e623738336064a84f1045e89db048e830b0cd3820022439174ea36350e78135943948bea021e021e845b8192a14f68ca24659214e014b42a3a0800890e45d3a3289428405dc44d7213591b0686c246c3225bc19ec067c067d81a281b2e0d2a069f81b400c948c9650eea317c16ac0cb2447d819b019ac0c7e10c7a21e810f6080a04f3899385d3a2ed8176e0e8f03b3017604284211504d7225bd0c7c1001174e8ca2514588c45176c062a062b83a3c0ecc0bab02ec07f3d42840d97436623669135c84d6467b019f019f6067a068b834181a4e0d7603430355c1afe2221511202e0816fe040a42240211822f41001121c8a7b45d3a328945c6881202320232c08cc0806116ca365d0d988d9b467b019f019fa0d8306cf0369c1a4e06a40357035d81a5e06b204d72135945b40b5b45ad22f4c0b800b7f02ee212f11964855e45f582fa817ce0a124573a29f40b9c337a0800890e516ba10f010f40402116ca366919f6842218c4786e192c8c62449b0ba7513708b3919ec0d2b06cb813590c948bea442b0ca2433d0345c1ae40d8306cf08aa045880c9651469f66820022e9d0d988d9a46cda19f019f60cfd0683035d80d0c0d2f04d7213594558040a426402118440005dc463102f4c0b5c9ff008bd0400420b020bc169c16b20800890e453da2e9d19448b8202e00123919648a6f1146a1b311b348d9b433e033ec19fa0d4f06ab834bc151c89ae426b214b909740973109785dc8325231f510ac29ed194487800ede234ad0d2c8d2e4697a33d80cf80cfb067e836781a9e0d5706bf8366c0c948c96462f818c91174243914f68b8202e007f2c091c920d4537a0e082002243914f68ba7465122a98155407d4020201758449a8d974366236691b368cf6033e033ec19fa0d1706cf0349c1aec0d570697826b90978863205ada2d5d12660a0b02e02202853da32890c948c96462f818c8447404bc04d7234ad0d2c8d2e467b019f019f60d9e06a78355c1afe88ba14f68ca246932349d0d288cf6033e033ec1b3c0d5606bf01aa01964866c066b82a3917448b820a5d0bd304bb02b991096102a0800841604178b5b82002243914f68ba245ad22d5d105c04bc42360282c091c894a151d090e453da2e9d19448c9650eea318818be063205c1017711b068d86467b033ec1a9c06aa068d01b40ef0c12393bbc32ca121c8ba745bf887751b2e86cc46cda1b393ee88cf6033e033f419fe0b3f033d0345c1ace0d83034401ad81aec0d2f068b0788c15ee05dc44d7212e818c40bd305e7825d80b5c8b03449908db85d3a32890c948c9646310317c0bb88d8346c3233d819f60d7d03680465c5d1434bd438c8cfd062f8366c64b42e9d09aca13645f51f048651234ad1a5e8cf6067e836781b360cb2463e864a82b40ae78449822ac411c30f8673c2d1901a4373922620dcf4374236bc0db40718039521988f7604098434a90c246e721ba11b5406da038f01ca892c4168893dc29f13dd80aa34813037f91c048daa06d90393c0e40496216fe0b43174d0b463de9102624b10472104706d446d9a36a80db4071e07198409862941001121c8a7b45d3a3289428409ae426b212e042d08cf60355035f41b2e1fcf0325232590bb88c5f0361236190d88867c067d833fc1a460d1a0368033f81964840a43360335c08480846054722e8912960937091d040045d3a32890cf40d7b06c1810290bb8884b03150315c0ca81fcf4366236691b36867c067d833f40d1006ae06bb035fc0d64214550a601579168c2b9e121c8b7f05d322e89418e8b3f02440b9685aba2d6d1704236e174e8d2b4697a33d819fa0d8306cd87f3c2ee4318812e40c96503c09ae9099040083622102919fe33fa135c84d6425c01320205417d057342e9d0f8007c409a321aa91aae8cf6067d8360c1a5c0d9a02ee2135917d4192a121c8ba74651216e816ec0fe207f502e890bb89f801afb0ba7507ca33d80d140d970fe7817711b0c86c4467d833fd07dc2e9d1ffe779e0d0c117a1a7e279a121c8a7b467ba33e90cf80cfb069f83468091c8452029b04f4868d033f8f11c2e9d0cf40d1706c18788d0bb88d164fe7a33fc3674175119a6863a20a10b47061f0c4b8fdf85d482cc20dc820527c0c64b4243914f68d17069f012390a6c045213cf0ca246cf0369c19bc32ca121e8b9a02c622c6d127c2e3a1e0e0ed3252b0ed6074f1295867d8cfa85370cb287ff9deb831004f884ef09cb833d233f919ec0cff069581b1105c414e86614365d0d988cf6033e035c80d100d760ffa8236c5ad4243d0b188b1b449f20b682b60823824f1d7b853da27ecee24328d17340cce171d05e245f90aee840121751155c07d61035a762133be1c22243849f6113412821946889a02e30824466141fa13b480b6e3acd0e5246d7836b8252a1120227f112022a713144822048682ea2328d187c0c3b3b170856167704ec4ff48c5285b50fb38ec1081f90dac06f4037b1f8c848723289123609130653a067853da397c0e980772077b83bad40ea3b5a10c4102a14e624be14f88ca346ff838f8154686720c4d10ec1a5f0e42436d0dc2828e02da818040a7b44ad206e8601029ed13f60b460219205f84012175115560aae1637134646ab235690cf80cff035e03608170e2e9a08008ba748ed82b9d0ae88aa7102a2258c105e0bd30fe21fc8820022e9d407c89ae5024a20ac0d2c8bae033e01ab855fc1b80463429ed13f60b460219026b923b60d2e4573a15d119f606863f910b460219029ed180409fb355d0b47061d8c4e844d1d6c82d3022582c74476c15ce9fc80ae904ec4807a43906f5c29f121841e9a0cba226ed1bc686f24fff21b581b5e06f603800275909ec2a8e1bc40deb038f026ed13ac9fd20f4d226fd1b5c8daf1bd505d444be017891c5c8daa038f02d1c6294328d0da88dae46d5036bc0e3c0e52080e062686852343919ec0cfd068b81b002450174a27ec1c7a1b5437ae1bc48de346d501b581bce06f604df89d6861782d2c62942e9d19448c57169d0883091d0943091d090e449904488343035fc8e9c243d125e88af3fbd127f1c7d090e45d321749126c11d042242345d19ec1a0a174c9fcb0ba5090f453e217510da80dce06f7038b8125e922e02f1229d80c3c27ce1bc40deb0e9089b785d3a32890c540c5619270b8202e01f34857e8ba6820027bd008c09fc011850abf4685a19f0357418e02f74211cfce47ecc2f147eec15ce9fa10ae906b046b1a33d819f60d1706bf9f9484590266c4f9c38b90e308daa06d781c781ca4100f189f0a7c437c01bf0145c8a2f451d8a0684f9a22c8411c2e9d1f460fab0bb90400447da23e9105c084a0815082b08150936174d05d44627a3139201e86083b150620189f1f75174d0de706f7026f84f94243d14f884ae04af892f84df84ec820022d0cf7d420d827547de4401412a0673c29ed09f8096f343f1f7e172d0d7d4f9e233d86c1c1408507c1680159e2b9e157e2b9a0d308cff1acd0428099d0a7c452f811d050dc48182e94365d3e88366a19448b7f05d3235f51afe8cf6067d836781b34064a464b231f418be32ca121694a12091100f20950dc706e783948120c900f0661211e80a74092f452f9eec8717238cd1b5406da2b4505d44651a3078183e313a1004886f2b6d06d446d7236cd1b540daf036d01c781ca40e33204704f211550cf6067d835fc174c85d242e102e0cf9a428dc635c1001174e8d7d46bfa33d819f6067a06b19efd8487232891a2e0d9e21fb1caf0da9090e446121181088804a4091d1e9a436a236ad1b5c8daa036b036bc1bfc071e06f78373c1ca410c20807818803c80189a1cfe0ef203af07b3c0f980a7b45d3a7c05150c1eed02ee22fec3e140ae742ba21568f84c7af465141001174e8ad202fa010290c94867a467b0d97820022e9d3de811db0f7b0177117f60ae742ba22b480ab4102a15660bfe0ae9067a467d233d819f60d0a06be834688ea42accf61429f11c5c871846d5036bc1bfc0dcf08610aa3820022e9d16fe0ab2087922e990aa80af746bea33d86b3c1751194685ea03330c778727a1ca91b5406da06e381ba021841212121c8ca246c1a361919ec0cfb06be834680da00ba642e921708170643f614f68ca2433b02ff80ae886b046b1a1ac919ec0cfb067e836781afe0d9b05d3217490c948b83232f1de214f709fb14f71d7010050ba746cf27a5436842009121e9ea10411a1068106e048448cd22478a4242009121e8a7c44278682509088a7621430802421c1d6e84012219c10dc208e19ec0cfb0695836183c8c1772168c05a20fb10802453e21751194690b10314279610e488e4a4725a39391b5406d606d781b680da80dce06ef8379c1bdc072c06e9838ec0e0006e608610781810469e40021c01068106609be024227985151e066804f7a27c919848618459702ee819ce8514133d090f453e2328d154699b6053b824bd19848ccf094105d44651a790d3c8a8e2e4717a1c610bd4066606d501b581b5e0dfe071d037bc1b9e061848611e4083001ddc853e22918328429f119468a462131090f453e2328d185c0cc2453b82a8d14c409d20497a22cc4f942228d7f416883f041688789c730438f47860a7a417511c9e8e5246d5036bc0e3c07180814862886d726680807c1c901ca40e333c3b04004487223ed11f4846a046b1dc6853e2148890cc18c825e417a82f1429d84f9c1001121c8d7d4360233d819fa067a068b8343811848460444301110114c08a3024723b881ede102a10048a7c4651a10a0109c1a09427c229dc3a3c26fa3bba2e9e16fc12820800890e46c1a36190d888cf6067d833fc1a140d1a067f01181091c845008150daa0e491de30a110d2b06c58687c180626ba0bb88c0346c1a33d86c5c19f0352414a84e5412391964852e05378a8e8ee08abe825d09ae825d0775d134e8a1e0a050ba7425d014210bc826ba0800890e4651232c932f60d9e46d1a102919ec0cff068501a38399e1182081488ee091d0ba74d8b89ae84de89ca85e982f284d7436a81c5c0e4f23d1040045d3a12c8ed442e9d09ac89a745e584bc82ea216c116c485ea0473863c853da27ec78bc29ed13f61daa1b048cff1ab5046044519a10820022e9d12c609a70ed505d44651a307c0fb88b4b094aa761c62741880168e313a1004890f4651a21f408800e8b0749839e919848b4b02b00393d16368daa0e110def436b07288661217892b76394a338c2c6e0e3c8daa0da9083302422213c411c29f1187e0a77031322a8d0e408db21c050b47163d0802453e2328d0850084e0d04a27b9187e09be45318cc28214021384f7421a8411c1858cd0c2e28250436a81c5c49ba14f8890a42a7090782ea2328d183c0c1f03f421f8926288b4b0705a53bc62741c111b540e2e07278403c93742be83952754e0e5486da0dd11d4b4e92874d53a4c0f1247bb074cd10d4751239ca8fb343f6075143a100f7d39c9043a1e2d080242ea239e81d6c0f92077581f701f780f124605018200870400e080088c2442108bf87ff873387dd429f10ba88e7a075b03e481dd607dc07de03c491f648c0a052181820e584305c78b43ffc0fe8878c460b8fb68313227ac4eb41899185c330a0b648b624667063c82ea2458d1376899625150a7c4651a38b91c5e871846d501b581b5e0deb06f78394829f60cc2461f96528401229f10ba88410041101d900ed00ebb474f23a8d1486146946e3a1b911b968daa036b036c81c5c1a2446f30158822c689960bc505d4436a236b91b668daa06d781b680e3c0e5207198403ca5143ffc3f7429f10e800f164521810e829488fdb07cd03bcc1fbe730212f6208e121c8d9746cd233d819f60d1703430230908c084440228048e87ff83a381d960f8703fa01e39182672f614f68ca2453e8295c0a248c7e19650daa1bdd05a40a7d0471498b429f10ba88fff07fd83bfc1f4e0ff303c723f491f748a43021d01818238a178a1b54378a0800840a4433219e919ec340e14f684d0028e06ca509c00fde05d3a6d843774888602220700838aa9c6b425d0721539220460468521a1919ec0cfb06c1834b8d8e41001121c8ba7442301140091c8d17468d233d819f60d2b06c314f182002243914f68ba74205219e919ee8cfe467b019f019fe0d0a069581aa81b2e0684036201181115485dc44a382ff0151c84d6428302fa864941001174e9c490230271580814867a467ba33f919ec067c067f8343c1a560d4706cb834a80d88046e0d0f86ef42ee4713848741001121c9c1402052710c389204604d21211401a56848e467b0d17868521a1919ec0cfb0d1f234b8d5641001121c8ba746512707c257804604247234291a168686467b019f019f60d2206b3836581a4e06b606970366815ee04bc45d502ffc17a40bcf05e98135919248afe44c7010900c808b9b0336094b820022439108c045002472345d19ec0d260695812f117fe135a121c8a7b433d233e919ec0cfb0685035380d540d7d068d01181091c84a404a382e8d151c8b830a5d090e442d86921116e067a467ba33e919f88cfe495e033d80cf80cfb067e833fc091c8d0f06958351c0d540d9706898348c1a540d5f06c501b401a8c06c4023702b4c0f548a7b45d3a3289377a05dc45fe06f2d13441bd30649231fc18fa050206592295c509429ed194486460283018c017dc8a8e466d8cb2853da2e9d194484d444c782fa80a0408f206492283d0c600a7d0659217284a5c2e9d175404ba3717090e453da2e9d19449b7c442d8217c3490867a467ba33e919fc8cf6033e033ec19fe0d0a0687834ac1a8e0d4e03550356c1ad60d7d06c78365c0d080d2a035a01b400d8808bf457b822a9091004a404a3811b817468a8e45c1832c90a5c9b820dc2a2ea817fe0c63026a2284d19248a1f13270fff055f0309c2c042e9d134c1b6302830177118fa324a08008ba74461234291a168686467b019f019f6067a06b38360c0d6c06ca06970366815ee1b194db18177117f804d642640102912e66ce6174e8bcf2fe1040045d3a328936561b2c0d94023091a148d0b4343233d80cf80cfb033d035bc1b060d96069381ad80d940d2e06cd06c65367204bc420522ea817fe0bd205e782f4c114604d6464921609131c084b032022e6c19ac165a08008ba74651225d8105e05dc45fe0135917d40c924635a19881706160a3586243a0800888635df1b1136050ba74461234290d0c8cf6067d819e81b060d2e0d8b26c65097405dc45fe0132026b42e9d355c9a1f34f304004205268c512e60bff355d0a7b45d3a32890c54062c0799a3d69348c088a0295068780a10927b46a3a594cd2446bc00f2c888a03d52243914f6852a04b78687824f688bf442d8692119ee997b433e0251c0d0822aa35561e5a08881ad20d74a228c081499b13421040044872328926d612bc0230212391a148b93067b02e8d0cf40d2206b78367815f80b83020522cad0b288cb244250336ca7f42439174e885b0d24222dc19ee936b095e019f0091c8d5f035c02e4c17468afc26ef085f0d24219e919ee8cfa467b019f019f60d0a068f0356c1ad60d7d06c7835f01a3406b40368022fd114c19f9091d08c24b2509ae85ff89ae82002243914f68ba746512222834a4136b095e022fd1a148d0b43432343919ec067c067d833f40cf40d120699035bc1b060d9e034001a200d380d2e035606920137a1a6e065922e48174685c20247229bc33088a8e42950237834f0850e04792212808480596426b230cc17fe177208008ba74d35a3d2d186608ef02ee210291576097210650a7b430902968273429ed19449a5209b5822fd1a148d0b467b019f01a640d6f06cf0369c0d3809bd065922e4816568ba3457d840c009cc8f4b453e831f866f41001121c93a414f70f1e4d231a458a761a49840121078107c286e114e691e256810022a24568233703cce1e8e999644c507b682002216c134e884608c10400448722e9d0cf40d1706c181029091c85dc442d8114009905932187e330a08008ba74d08234290d0c8cf6067d819e81b060d2e02052177112e6687e1004890f446702348123e4a32342a2e9e1a148d0b467b019f01a64069c342d0d9e1965088a272d09bd09c909ae45f189a783681232846b849c853189d682002243911848460444301110114c404e1004884e021409f38401229f119468620061f026fc198485c40531853ed27a209d64419898685d3a32891ffe05c2022202e8d117e99eb057b82bfd16048bce0613a19485cb429ed174e8ca245c902c8c19648aff45812296c179c12b209390daa1c5d10e4201f0ca245d321749240219d742e5046b0ce5424391944848e45c3024dc126c0cb2445fa33680cdc08aa427921348cbdc2439091004a4022408bf8629238490dac38fa11848460444314c8867b0367891941880a42c252d14de32ca14f689fb04fd0784878f225bc7ad4243d14f884a604a78aa388290d3e8b298d0a82ea2328d0c700c6e203b090f453e224e8127e2a8e19468650464fa433d18dc0cdf038c233091b5e394a14f689fa04fb8f22839221c991b540db2036a038b8cc2c29ed174e8ca24315031580c580f4743db23d691e6685340519014a81444850846a5a33d86a3c379893ec24391a2e0d220a7f048e86872589d19fa0ceb03560a8e853da19e919f48cf6067d81aa80da0583a185e0626438f238fd1b540daf036a038b80de449f608008a7b453e22e9d19448f0e451b05e281ebe982a0ca5a27f413fe17b7479d23c9911a605340b15214a812de1635442d8217c2cc2840a445d819e92f9e8cf602f301988b1cc29ed317898fe0c98a64c81e4c852a0401264f8104686d446d501c78c0ac60550e3c8e3f46d5036bc1bdc0e0b0c2184c501e748f7645a316618c3498818401229ed14f885d443de21688321284e00c32a61b130d20daa036b01b500db80dee0717037fc1c140e4a0411a178915468650464fa610c0bf40bf6047e02d7c1e748af20216214d013140f76444f810c808c0905229fb0802453da3c990a541661079d261591b5406d406f70610c411c5e78318e85d44c6b0433d1c948726436b036c81bb60e36038304c501eec8b4602190639c13040c3b02f1218e0158e0c2a0bdd0ba74b0e230bc110409d64461225b8130c8d0a434322f1819ec0cfb06c1834b80bb8898f134f0e2e46d5037680e080724098a019411eec863802190261831928c2f13ad0f264b15178b82ea21ef10b44188d053da433d1c9486d60c3603c990a545e3210048a7b4c17262152f3c188e0867a1c911c948e4b4393239391b5406d606d7836c80db40dee070d0376c0e200e3f038301b98121488520215027b8169e0f3a4c4c01ef130d805a20793214a8b30c4c501eec84320b1503c992c388c2f062922c3c16242d8a0ba88e2e4717a36a80dac072407238327d0bf0322a30c20f264c34861e9185e0626471f21b581bb606f604c309d6840122e6830ca8daa0707038581c54057c0c3621b580dc8090a442902158b26c36f01bb606f630c506380615819412b74189a1b760dda06f581138b0e429ed09c0052a0c2801ef10b441661079d2610d1bdc8daa071d01c780e4806264328218e030c461011b540dee0c2183ce92c549661421902cf81eec8628498a2499071fc200913e4885313df080246e38387c0e3c090a4313218a110a40b0e059f0162016c4966105a7a3ce91c3689f2436b0def84012208d0da897d41b57080242ea22058082408e60bcb05edc2f4a8c220be186004302284e00be7a22280f78981446d5038b80bc48c3b05a3862886db037681c745d221e4c8c2f0beb05f40100485d442f125fdd107c04ea46f5a1bd91b5406d6037101b90bc8420090ba88882041d05f3c1e4c8c2f0beb017892fa017ef4392239291b5406d6070d02d3c94642f4c2c041751193e85fa05fb05fa11b540e1f2fbd0b9a06de837b81c1c0e160715027bc0af805cc022d059e86e38389c1214919a447ba2d3d1b8c86d61c370e2e4717a36a80dac0dc706e31790882805d48200225bc20608d37434e233d80cf8067a034b0102910b6098e134f05d4431c02b2818540bd70615819411c9486d606db836f0113c20fe14f68a7c44fe827fc153e0f3a4793212190a54162a46e5a598508640db202d103dd90e0c13140f790802431325e601e4c979e0276210704eb437ad0dec8daa036b038b81c94433e14f6852a2f1f071e471fa36a81b5e06e206e5023dc4854189918a48b3e0b308188079d429f10ba8850e0b6c22a7c2e4a88e60bb00529d0e488e4a4725a39391b5406d606d781b680df80e1a06db8376c0dec0710038a038ec1c7e06e6048522d3c2e561764031325d980bc4864205f98a2b831c02b28b1645d842e9086382c1b174b100508024717238c91b540db206db037681bd60e1f0713838e80e3c0724070f019410c5c063805a785cac2e8a97484275230bc107c466a1306061842b2083f853da2e9d0c4c8c52427602cf828980f2644c183dd90a54096f041fa10c82cd0055802b205c09135c87bc45f182c7c0c40127b479d2262ca5e4200910740b6248cd22c48162e314a100496fe4717238bd1c668daa036b01b681b760dc706ed037ac0e08072406fd036cc0ca088234317018e011ec09860485228a916be04c4042b82bc81eec84320b8103c99291089d64617844e853da14a812de1668134f080242ea2529d0e488e4a4725a36a80dac0daf036a01bf01c340dbc037b01c400e280e3f0411a23d80a2c8a2a45fb013100bc48b4f031c0583418a48b3e02d202d1c1eec87bc4227010c809d80f2644b790e0840125b3c294e87244727236a80db406d4037316c88401238b91c668daa036d0371c1b66090b4243223d88dbc58f02d848e932b630a7b453e2175119469655430603078183e0744074583b181df60f8207d103f8c1fec0bbb05df032dc28e40650464fa25680c5c0c7303d625a640c4c8c4b427d027f413fe0500054902a5c1e8c8f32478da14a812de0a362d25071e471fa36a81b5e0e4606e50574064542009121e8b3e0b3083da92ba08dc74372236a80dac06d406e70377c0df006fc070d036dc1ba60ddb038802818169e09830b34059b8104684ce0473028a908f4092f4b38220e8127c2d8a107e8b5e094108f60515213100b4809a7421907dc8695a1a5919ec067c06a181a900a04142208008a7b429a058a910b6085f0989810292464067a4547233d835541d00aebc102919ec19ea14ee27ca0ca08c9f46370320c661417302cf41181134e8686467d8d2e86cf24b6519ec08860685053202304393d1ca48daa06d781c900e30529e14f88a9f03a0160986a38364c0c68142a212a435214f6850a46a3a1a9119ec067c06cf03558b0742d1c92c423f0169e16ca14f6898a029a1618853da32891a148d0e467b033f41b3c06ac0919032c914d62a3a0ba884ea427622f5c4c3429ed0a54096f04d3a34ad1a5c8cf6067d836781aae1232151d05d445cd030a817ac52320ba88ca34ad8851c821848dce46e7a1ba11b540daf036d01c780e30072a086da3078183e189a1ffe0ffb074703e1c1fe614720af78575d2bbe430a10048a7c4651a2a8819dc067806612393d1ca4872a46d5036bc0db40dc706d701ba0961c373d0dd08daf036d01c60a26c38b922f48daa22d1118e25630fff07e9230583c543ffc1d3c8c161d97090f4485a121911ec047a0471846fc497c20090ba88dc746e5a36a81b6406d406f30458d13768997026612348523014803d7436bc38c453bc725c29f1148c0a430f2104341047090f4651a29380a5051260ba88ca3462d051c832841001097009ce469da1a7919fa0cff0348035b80938882e0b050de206d9922182002243914f68ba7465122dac2a9015734443011102aec8cf60681834280da4046044332108810861579024721a311a348d1b4347219f019f60cfd067f834fc1b0c0d3606d1826f013c689e6453e829b827a0500614f68b93029b148b833d0345c1a44547a0800890e453da2e9d194488bf46852342d0d0c8cf6033e033ec0cf40d170699034f81b060d9e068f81ad81b4c0d9a04de054a90a6c0a7d053f029b827a0048e424e232c924ec05dc461b0279913240bea05f1810291924882e03310582820022439174e8ca24445022fd1a148d0b467b019f01a2e0d22069f035781ade0d9e06d38347c1a4e069c035b0369825500ba345c18170827a00cb24247230dc95742e9d194494fd44f3a2f9c186e05dc46592308c17060ba345910b0282002243914f6888a0443011100814848e45c9814d81296842429fb04004487229ed1afa86c0467b033f40cf40d1706910343808c088bf4443011100814848e442182e4c0a6c252e1726252e1a640d3e28ab14f814f90704486892cb86170298c276410291316278e0ba48b9329dd0bff27fb05dc45fe04d686d78e3f85d3247a42e94229c26d612bc0a6aa216c08c08d0a4685a33d80cf80d120691034f81b3c14ce43440347c0d380b9b05c984d81172413f5268304004a3c0533919ec0d0a02302217c9ba434f81abc0d6f06cf0369c2464502e0800890e4229022880814867a467d233d819f60d0a068d052a046141001174e8d0a4685a1a1919ec067c067d819e81ace0d83035b034b808148af702ee2221812ec058045e389ae8222048e82ea2327d28f419420fe085b41f9710540c4d080242432242d08e008f6104705a408f422bcd0ad8454e17340562031c019410e488e4a46d501b581c340710038a02d3c171e16c228b6252e121c946514f70dda06f58261827541690314417511c9e872846d501b580e480dc6064fa194111ee8638032105e285cd82e481726136049fa84c4ca16c20090e488e4e46d501b680da80dce037304308961c2009121e88ce0467890a8247251850b840cea1747090e4247246d808880ba3496c92328691a1a490cf80cfd0699835081378278e1904339e0e3c8e3f46d5036bc1c9e0e4b21b7072a21b708e6233b0f7d26550db20e4d0f4e46398239c0ca0850c472521b5837d42e9d194488bf46852342d19ec067c069f0359c1b0606b6057b82bfd16048bce030901771196484c6030d019b827a42439174e8ca2445384dac117e92bc06852342d19ec067c069f035781ade0da7068f81a700d5c06b606d30502d17360b9205c984fec1964848e424e21848199689ce42c122d4c0bd04cee19448ba345c184f4019648c37066f213d10b2c85f627fd0c360659249d82ee4262c2b542ff02ee413c05474243914f68ca24296029688d9436a839641001121c8a7b45d3a3289111e088e02472345d0d188d1a4347233d80cf80cfb067f8356c1ad606d206c5033e81b0c0da30205232c913160a5a0309049591996927602c802c880c8c0c8e05f705dc863b0cd3853da14d814dc46da0800890e453da328908a408a20978a4ed519ec0d0a0355049ed10be040a467ba33e90cf80cfb06be03468172c848e4337014b054741001121c8a7b4651219e81a2e0d7b020521239172c885f0296019b824f68a8e4687233f43564228c114c13920970a33d80cf40d17069901029091c89bd042f812e00a58127b42722342d0cf81a7208008ca245cd82e48164c0592059184e08196490f74368233d819f60d0a067d04acc93dc29ed14b406120581235ad1adc8cf6067f834c80d3c09bd09cd0b2b42ca22f982b54102919ee8cfa433e033ec1a260d23069f81b40992410011afa86c0467b033f40cf40d0e045fa1181110c085b0815090e453da2e9d19448b9b05c982e48091c8444045fa4b641a148d0b4659233d80cf80a5b0699034f81b060da6093b026f00bb88c36026309e68487229ed1944852405250a8e8487229ed2672328a151c8a5a170f09720bb904b8157d05a21f95132445cd82e4c1724048e4659214b00938861204e7240c00970237e0970102a0a58088709cd0ebe098aa16d01f9692cb02d213168487229ed19448ba345c1817081964848e4537030dc09e8894b481c8262c47944b3c2ea44c343f842d2c920c10010da092d9467d8110819f4102a194685a409820454c227e112b0328242f8212e312e0ad811204579a36bc0e0c870c038b038fc1ca40db206e581c98121690be082d24254625c328919940664139d0400448721148114412e1467b019e81a2e040a42472217c0b84127b45d1a343919fa1b020800890e4685035f411848ba3442f81708809c10011b3c86d0467b033ec1a140cfa045fa230911444ace0af48af342b102b5c2f1420090e08870646d5036c80da80dce06e5846488dc41c110e0c8daa06d90393c0e4c436e08008d17468d233d819f60d0a067d0118110b6085f08150b52157d11cd08d184a58401413d10b2c8cde44a5a109017d415aa121c8a7b465122e6c17260b920247232c914b6049c4309049d8139c85824665a1060141c25de20861c9a235646e221a6200a24fc1c7a1c9e0e3f204705a424c30fff06c703668180c19220e2007142335097c0bc50bda0bc5090e49380ca282ea22cdd16748bf708278178915842c6e0dac1bda1b54385a22c6922e13770a7b4445027e846141468320411104614308c18bc332e08008ba745550b4e8561882382e002e088d941c111c168daa06d78393c1c7e49620af4919605630823822c082386d78e0b853e2140078b445f51b540e160727841291c7e8daf03790382c92743149209e18a2174e86120665a2c0915fc8c5f02f40223855f4175122c689bb4920248e017e6057845ed85e2853da27e88e8429f112be044a118d05600af5080248b1a26ed24700578459da20f810a6208e100485d4456b815b00bc4897f10470a7b4651233a819d632ca100485d444be025ec0bc4899a10470d0a4687233d819fa0d9e0360048045d34200922c689bb44cb825f4411c200910e6043610470ca3432824450212e189a0b6c474a174e8fff06b18363815ce8ae345e5060285d3a3289175e05d819650f12460b0fbd84b785088487223ed11f4893304a3048e84872328917260b92024722e1865941b511b5c8db346d5036bc0db4071e0729038cc82543038180e178a10049026443910028800082384fd8f0f82290221c24742e488db41690825429ed194491d045c3034291a1c8cf6067e836780d580cb243370a8e83582358d19ec0cfb068b81a181afe0ba648e805d286d9a40508e6c243908c091c7118506d446d7236a81b5e0724072910db8252024d824741c61231c8daf06e790c286d501c9064fc20091b9c8dcf46d5036bc1b8e0dae024322398411c2439194485c205c1812391964868e467f8da38449092f84ad0a7b85c18cb288d18242d232488f306e7242a01b54072421b70dc74373236a80db40e4f072710db85a582b18169e0ca345cd10cb86630335c6594175115e6857a456d10e18487a242d090c88f3214308024487a38b90e308e3346d5036bc0db40dc706e7836cc12168486447182398125e88f3104705d446f101c788b7420091c5c8e3346d501b681b8e0de206d9812191376883b104704321e1f0c5243142458d13768bd705f985e284012371c1bc4090b4215029f10a0026ea1b540daf06e381c101b9e0af3486102158485c2bcd0af48628462922fc817ac178a1004871e471fa36a81b5e06d406e7037281c1644d210048e2e438c238cd1b540daf036d0371c0e080dcf06d9913484012393d1ca4872a46d5036bc0db40dc70382036b80dd0057a4411a4308890c36a838f4285d21d08a07464302e5c673c20090e4887264727236a81b6406da036a01c180dcc411e083c121a10048dca07058242d10ac2bce0e3c8e3f46d5036bc1c5c0e4f072590be836a236b91b668daa06d781b680e480e52071990be8487232890d608d63467b033ec1a2e0d9e06bf843ec174c85d245c101700091c85ca1965090e453da255c0958123a19448d6f06cf02c9d172432ca16fe0ba6457f2414c6bf433d86cf41ac919fa366e1aec867c1afd0cfb1aff08024487a11c811c4431a1b54393e198486360bc505620bc509a74445034b911848cfb0d0d05d44651a1941193e8c6e031c042446614433c313421ac10e4208e1b540dce218505d443282327d0c70426616c485b246670b8f8547214d8247424bd10468dcf46d78dae8487a29f112b6095e125f10a019470ca3471721c611b540daf038f01c901ca4062643282327d18dc427a1946871e471fa36a81b5e0e2e07278392c84c430a82f14243d1c9e872a46d501b681b8e06e8212108e3125f0c9f484e8337c661417510ca08c9f431b017e02f141941212a0666198505d443282327d0bd40c820bc5092f4471848686e72373d1b540daf038f01c602082314a100485d44651a214811ec08f30215041bc0c50871e471fa36a81b5e0e160715038b81c6e0e0b059da41690af086700561017f02f14243d14f88ca3461f0188019848616062921c790e408daa06d9037381bf80e020497a29e80a642a8e0cf80d760b5905c01965080245cd0214811e6085602e60b3b861585e2833e06b6867b0d0a833e0d0b861d85e282ea2328d18540616203b05a016550c5248208628823d092f8411a1219083c15ea1b968db20e0d08e2125f0c3b02ea2328d0bc48614061f0cc2861f01858661429ed0a68098a09e905d44651a1878187e05e2430a0cc2853da14a812de273a0ba88c524314230ac0c3c178a14f689f6203705d44607818102f14175119468c524314230ac185c05e2461d0cc2853da14d01314278e100485d444bd825f0801c1b68719c1029091c8cfa467d8d1a853e2328d19de0cf21985080242ea226ed1374897b04be01328132c05e24411a38cd0db436ce

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19743 23838 == neg 8 ||| pos 43 ||| neg 48 ||| neg 76 ||| neg 103 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 43 ||| neg 48 ||| neg 76 ||| neg 103 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19743 23838 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 43 ||| neg 48 ||| neg 76 ||| neg 103 ||| pos 107)) (b8 : f 8 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b76 : f 76 = true) (b103 : f 103 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 86, 97, 153, 207, 214] := by
    by_contra hno
    have : (neg 8 ||| pos 43 ||| neg 48 ||| neg 76 ||| neg 103 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b43 b48 b76 b103 b107

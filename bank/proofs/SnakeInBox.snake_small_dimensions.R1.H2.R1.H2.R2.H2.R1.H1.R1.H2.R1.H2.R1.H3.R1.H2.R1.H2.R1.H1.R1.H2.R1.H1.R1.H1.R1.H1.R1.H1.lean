import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 26939175854089) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059465) (leaf 114909770817673))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118209782145159) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 88520954929301) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 88520954929289) (leaf 119307280507017)))) (.fork (.fork (leaf 88520954912905) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127548389367904913555996806)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57728185999397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 92919941079177)) (.fork (leaf 128104984289447) (.fork (leaf 101716168335497) (leaf 128104984289417)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460010125) (leaf 130304812884133)))))) (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (leaf 134702322573477) (.fork (leaf 103915996881045) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 65424767508503))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983))))) (.fork (.fork (.fork (leaf 135801968418967) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356146207))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 127008023060679) (.fork (leaf 127007083520135) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013))) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 121510062301381)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306960662733))) (.fork (leaf 121510062301325) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61029271330887) (leaf 52232104501263)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 53331750412305)) (.fork (leaf 53331750363153) (.fork (leaf 132505178579145) (leaf 132505178579089)))) (.fork (.fork (leaf 140243660158007591654981776) (.fork (leaf 140244250521373594038632592) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 121510599237829)))))) (.fork (.fork (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 52232641470535) (.fork (leaf 47834326425623) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 122609976631447)))) (.fork (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 122609976533143))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))))) (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538582734) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 70925010329693))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192074449))) (.fork (leaf 132507191877809) (.fork (leaf 132507057660081) (leaf 132506789224625))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 66528305913909)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511255) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528306077753)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 136905775554793) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 140204578889967))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4211043) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4506021) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4555191))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4522453))) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4538839) (.fork (leaf 4424153) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4506087) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 11677687854)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1493058e8cb2453d216470f238251c3a8e096b0eb585dac39d61e6b054d82d1c3d8e0b9b047d855ec3936174112f482b4c47d23019043082f8410221ec104e087704171216e90f16874b410be179f0b71828244b9215290f11824343aea1da9052682c543d9a14b2980cc29243f1208490bb8873c42a52179f0504858b410bd23e9852487f943dd215e90a94497a612861d9e9cf4c5dc42a5129e984ce87c4c2e2608bd1774c7f7413c630089374c300414921fe50a49856045ad21ee90af485e542a520a9b0f4d8566c12d6176b0e758561c2c8e16070a638ec2246d332091eb4cf42429252d698bf285ba418021fe50a498a62410c216e10af085a843d420aa10f1687cb43a5a085f0f6f85e7c2f6638291f148b6a418463fa98ac382e1c12d6176b05a38251c67531f130b898f6a61746394896d4c7f94133a1493058e85d0c60220c2f05618730c3fba1fa30f898591c3c8e09470ea3825ac3ad6176b0e75831ec168e17eb0f3d82b1c2af60b870e4d859d415a6092305c48243411e216ed0aea858cc39ea0b650ea84f8a629260c070b03825ac2ed615870b2387d1c18461f130b8982e8c6a1138298a498cb246b92174312e48c044180e16070617825ac2ed60ac30b2387d1c619135c990648788a4b93099d0ba18c044185e1cc31d6087f74168e1fa304b58591c3e2532c98a498561c170e096b0bb58301c168e094713044c32654121f129064c524c163a294906038581c12d6176b04bd8591c3e8e090d0b898250c729316e305694a526133a14931fc48f12412d60b0705a382b4c54930a430fee8278c15f93c4984ce82c7412f61647048685c4c2c86204984f187f727f13099d058e85b8c4412164704a3825ac2ed60b070abd82bf4121a16430fee4a6265012228898c4c58343b3d2189852482d1c298e096b0e7585c6c2b3620089944c23c42a5122898a4987e242e36089b0e4d825ac2ed61ceb060382d1c170e1d4719808ec267c120c230f9687b7c7a13171312848d4263a660ad29284c26743e2617130ed18842616fa1fdc9f04c524c3e5a1edf1304c7c4c741322091504c5f4c15a532098f9687b7a4413099d0f8985c4c117a2409857187f72701324610ecf4a0263c1230098f168217a401315290478821225fe3089305e585eac119a1fed05294cfc615fa1fdc91f8c7f94168e17470fa38231c298e096b0eb585dac11d61ceb0b8d8556c29761587042d8776c127608bb040387a1c2fb61607056d8566c476209230511872cc2b6617b3044a85d0c3dbe0c0d0600829242fca099d1b5887e242b1224510516859c42a520ba919e887da411a215a10fe8877d416720c2f0b6185b2c151e0a0505be82dcc2b8a1f8b1760825ba47631fe51e488788c396615b30bd9822543dbe0c0d1aa88a2c46d630bf10b048782412de085f0fb185fb4125a1ccd1258c2a747163345105e54a2c618020a490bf287e242b120a2d0b388ab442a520ba919e887da411a215a10fe882ce4185e0a8f050287d0c546208730e79873843e612a3186248224c3c1614cb0bd587b242bea0a530bf6873b410be169d0b56858ac2f3e0a730ee585a3267a30c49058e82fb4123a0a9d0b56828ac2c56179f0439829cc3c161dcb0f64853b42d192ad186248224c3a521f710478872bc2f3e1ea304c68572c3b96087305398782c2f56162b0f6482a742d3a161d16a8c23b414a5355186008292440a215290e948914413421e090ed08217c3ff217ed0496830bc153a3d611a28c21cc145524518fc485624145a167116c848146133a0ba91288830bc3fa21ff90bfc85b6429723d918f2187f725b230c490e9487dc411e21caf0bcf87a8c131a15cb04398782c29961ec90efa821a413e93c9184ce85d0c138625e10ac489044181a33e10ff282ea44a220c2f1a6087f4413ca14b90afc85d646a231ce1054749446189217e50502827443bea14cb0e65821cc14e61cf3048585cc43d920b9105a78750c3b3d241186068c04477c20c2e9808c5f9413a20a050f98877d457821cf29df0c8f8413392be18439873ca67c3296111f0c730c7bc31fdd0b218767a6bc30a7305794978618020c49052485f9417e21e0904048768410be1529059c874a4151e09050f168283439c21eb50b258252c10e61e730f0582f2c2de61ec90a66821a43e612361845e879127ac30c490f058532c3d9215d10efa4a58614921fe504ce8524c2a521ea90fb887e54190a1f330b6182f9416fa1f7d04e249186133a14930b218250c46812061860082924168e14c704b5873ac1836159b0b5887ac4134221209ad0c30043f0e3a210e75826843c3616b09f50c30041492158705c387e1c12d6176b0e75879ac1536089b0f0d8f48271430c01052482d1c3e8e14c704b585dac39d60c1b0b8d82dac2b363d218b5887ac42e820bc10fc8856243cd215289090c77442b1216a90a944d886101a1df49310c20743d913a2185248561c170e1f8704b585dac39d60a9b044d8786c2b1216b10f5885aa43ba2152893e0c30242a513bc185158af0610e614ca99e0c5d0410920c21063a4b70618020bc10fe08212418ea149b047587eea7d831c9b0fc44bb062fca14e50f2c853e27583099d0a498730c15861fdd052182b4a6983099d04918788c3c8630c18e6187f72418317e506028c9025e83099d0a498248c3c461e430aa188d063fba3d418a6182b4a5a830a490ff28286c3d360abb05c385ac43d6209230628821e42a521d690fca4c9062fca14e50f2c82de258830801062482a3c3b1e33809420c3004133a0a990b4c8e0025f031ceb04834de0610020c4905f78547c670309810f64859cc5b031e730a854d60618da087f19804e60614921fe50a498556c3ab60b5b04b5875ac2ed60a9b0aed82d1c3db60a1b055d8d40466021f9504f2857942a520ad306288550c156216f90f3c4cc063fca14930ad982ecc15a53501852487f9429261d6505b282c542a520ad30be882b0c3ff13a018600826742e720b39054c85a642eb21f591c00c7f74500317410483873ac29d5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc070b038241c12d6176b0e7585c6c3b761e9b0a758d13618ea174111f48d432509b17ed11068ef0415393f8d8bf28224c156616b30f598294c3dbe17ab0fd5821cc14e6164b0ae585f2c691a1d470e758726c751a08610f5a4ea363f12084905f8859c4299a1f1d0b464d2363e261713055182d8c151a1f1d04664fc36180216470aa38751c12d608eb0e75879ac3f761c9b19e04d436184208489286c3004113617bb1886c7e24174208749f06c561c170e096b0bb58301c168e09471eb4488362fda09f49e06c79ac16d614eb04b585dac39d616470fa38241c7ad12ff5855985acc14a617ab04398592c3d6923f58f3582dac29d6096b0bb5873ac2c8e1f4704838f4927deb0c4904498592c129608730f398782c2f561e2b1fba85a74153a38f58a76823b461eb1ec90b0e8294a7eeb0c490bf2853a439d21ec89dbac5f94133a37350f0487e242e36089b0a4d8726c12d6176b0475873ac3af616fb060382d1c170e175b0ea385c347a4a1edf0f598ced463ca2bb51bd282a3c2e720b3913dac72f439b21fdc95daca6d43fc933b58a4985d0c49ca0ad30b6987f94436a29b58f828c6d66f4a0a8e90dac30042fca28b504398592c145616b505fe82a3c2dd20b39054e85e8417da17cc945ac224c299617ab04fa8bcd6183a0a529b9ac5f94604a2a251a928f4943dbe1eb3184a88d5456aa17431c048f8d4631209229f1ac3004149217e50ff28524c3a0a0bc306178767c2dd234d505698b7542e821e6b05b5825ac2ed6171b0f4d87e2410920a090b388ab442a512dd585248b7042daa0c750edd82eec3f76096b0eb5823ac15361e7b0a4d82bd43f1215ed166ac28242a5134d58449878cc13a21df50a658732c10e60a73051587eac5aa2169c95aac91547caa1d9e91aac30041492158705c3825ac2ed61e6b054d8226c5b893e558600858341046158705c3825ac2ed61e6b0bdd85d042daa0c74922ac7f94133a14931d4a874143e0a17c30ecf8250c2c860ad30fee82f8c166a08750edd87eec12d608eb0f2d82c1c29360afd0fc4824243db13a9584ce8767c2c1a16430f1187f74170e0b350bb585eec10e9309586008267429263f250b8d87c6c1136149b04b5875ac2ed608eb0f3582f6c3c7615bb0ebd85bec3ff61687052387b1c188e0ac7055d82e1c2eb617410b868e69468ca22e5137282b4c63ca25e51bd282a3c2e720b390acc87f7417c61cfd04164d79610e617aa92f2c26744d4a0be31ef04c7962fca1fe5061187c142a4a0a8e9372c5f943fca25e913b28308a45cb1493127282b4c4bd230e49272c524c3a6617330fe64c3962fca1fe50a4982b4c72ca27658f8287254151e163305fe85ba43eda16b5185285a7272cb1fe504ce89e94162a15651ad283214105a0b7d06098de942d860ac505ac82a3a68cb1fe504ce8de94151e1f050b9c87a642d7a15629bd2c54942fc927a5852487f94163a1f951ad285f342ed21d1c9ad2c26742efa1f349cd2cdc942fc929a5854685a74434b1dcb1f52c29cc2c552ea585398772a6d4b1d750ed449a962fca1fe50f8285c54151e14b305fe85ba417da16b5054e8c29612961e730f154fc962fca1f891b92c24244e4b0c2504b74ec9618020a490a7887dc460b13d2584ce8a41429253525860082924168e1f470a63825ac2ed61ceb0b8d82dac2b362dc49512c3004149216470ea3825ac39d61e6b054d8726c5b893025860082924180e16070483825ac2ed61ceb0b8d87a6c29d62dc58fc4821242e820a091cf44a716145a2e7918628a3144d8a3e389b62c25ac168d26c598048524c6f322cc50f968cea43dbd2cc58ea38f564498b1ceb0f048fb02518b08611fa24c3163fca1d95133c4fd16180217e50a498e4142bc216e10e5085a843d420aa10f1687cb43a5a16e9042f87b7c2f3e3e7916228301c2c0e096b0bb58591c3e8e33a89622c29243fca14931e828591c3c8e09470ea3825ac3ad6176b0e7582a6c3f360b0705a382b1c2af61c9b05c4823c42a523c8505698ca142e862679180887414185d328584ce8a92449093c858ff2877943c3a1f689242c7f9429260b1d04118308c2e2a1c950fb487874121a0ad30b7688c16174616329e82c26743e2617130fd188122720b26051f1c4a4163e2617130b718278c5c0b0ad30ed187f724c0b1fe5133c87254480a2c0519044f0163daa1fdc9602cb3e44ef236f89202c3004149216470f238751c12d61d6b0e75879ac15360b9b0e4d85d043d821cf105c4878b410be0a090a94876a43dda1d9e977cc79cc2de536f984ce8524c3e26171305d187e8c79f3240905694b3e6133a0b470fa3825ac2ed616470b0387c4c2e261fa3177449de629260c0704b58591c3e26171305d182b4c2dc630089cbcc80e4184529798a4982e8c1866154c9f3ccfea429252e79993c87f926cf315e1113c499e63fca26e91e3c8c9e62f663208913cc20442e813c798a498fee4180e160704b585dac2c8e1f471cdc4fee6292632591b1c821846d720c230ac382e1c12d6176b05a38251c73731e2d0f96874b410be1edf19d485e7a6d730c010bf28267429261743189c825ac3cd60b470ba0857043b821f2d0e9685ba460221edf0bcf830bc7ad20ac30e618791c15a61fdd0eb58298c3a0e09bc989cc591c5c723e398e9685e7a5c73203919044d8e64fb20c2314ec8217c125a162d0f6f85e7c407216471eac8a0e612d60a9b11f4480e6133a1f130b8987e8c421127d986008561c170e096b0bb5879ac1536089b0ba088fa4603129d99e6c88fa41536159b04b5873ac2c8e14c711b44ab66149a1e4d0fe9877b279b30c01172c85e7c165a1edf1eac8f5a4168e1f470a63825ac2ed61ceb0b8d82dac2b363e589eacc30042c8e1d4704b5873ac3cd60a9b0e4d8f96660321740972ccde6444b21c9b0e758751c46d132599acc8c82244b30c01052487e2410920a090478873c460b315290ba087a6c5f33176b05b54de66168e218904b5828246733171b0fc448e662e863ac11808830ba6b330c01052485f943fca) (ReplayFast.packedGroup 6 0x8730f39873cc2ce61f3114a9c298448a531538400828ac125608730ab987ecc169614cb0f79829d43e6215f50a908914e3ac209809c29c9b0c617a239306004814e1126149305f68307414a616d305698ce4e2dc614b291c9ccaf461053d939b3c830025b2723e91ac9cbc7444b1259384ce8bc4c6225299385a382e1c5e812193847585d6a7d2708fb0bfd8d7726d2716bd0fee49a4e1892341304494aa4e3ad61eda9949c9ab456c617389e49c20042fca098105688e24e3a621f310f0285e4241270c250e714fc4e166a1fdc9789c5eec10f6176b0e7582e1c3eb6326c9189cc78c170d3d1385f18530c29653513840087a743caa0b0c9489c23b46c2531138e56831d418021cad1ff14d84e189208930a7687b243a160c1d05b9829ac14a534138476853b46bf9381384b585dac168e0b8710f14ff8e513a2fe384ea85d026fc7176b0bdd49f8e3e6208b10e6882e443b222c409ef1c5eac14d6087305b9873cc3a163ec298f1c5dac16b521e38491891843c452ee38ff2877a414a21eb09d71c2b5418e92ae38fee8cb8e2b3217409171c5f9411260ab30b598294a49c70a490aad85d6c12d608eb054d8526c47d21529050487e2256c70c0104ce85a6415322d638fee873642e8125638e7987bcc10e615730bd5824ac5e46169c9b31c30044d5a1739046c8c98e3d3217409131c300418221de10ba04d18e29261f131e068e824184530638ad68c70a40c71e9d0fff8252c3e5615b50f5a858f42ff933a38f4e8224c10ba0c5d05294d68e10021e9d062a8269c2d2e155f0a6f8f48a5d47232316114da8e3cd6096b0f754ea8e2fca1f09041287fc2454709250bf24f28e2fca164b04a5821cc3ce61e0b0b79878ac7786169c9791c312411260a1d060e8ac8e3d921ced052948c8e2a2a17e49e91c5f9411262dbd17fa8b08a724716030ffe87f7262470c4904498782c2f561ec90529853b42d4629a49911c8694151922238b688f08e17221ec89611c5f943d6a164b04a5821cc3ce61e0b0b79878ac2d3a0a9d1de1c78547d852bc38b258252c478708730f398782c2de61e2b1ce1c5a7453873ec3054e4c70e29d62f8113614fb0e18921f311661822c24d871e6b05b5825ac2ed616470fa38dbe2598708691a61c7ca43d9124c39cee8bd0c51871607160e8830e2ed61e9b11f44bd0e3fca3b3d1ade8b6f42c622f0311418c50c3e0a0a8f1bd287b7c617a37bc98a1c300418920a491bde85c6c3e36089b0a4d8c2f412d61d6b0bb5823ac3dbe1e6b063d82d1c3cf608fb0623855ec170e175b0ba0859d47cfa1cf1050e85fb410be0a090a94874a43d921e0b0439828ac2d3a1f6d18fe4aa0e12d616470b8948a0e18020a9b0f4d825ac2ed6171b05b58c20e10921cf10ba04fc0e12d60a9a9781c30043f12171b0f8d8226c293630bd04b5875ac2ed608eb0f6f879ac3fd60a9b0fcd831ec168e1e7b047d8311c2af60b870bad85d0439e21fe50b3a8f9f4143a17ed060e8217c71fa0873051585a743eda37a518fe87c14151d35fd8f648294c3a160b7305354c7f618020b1d045a8de94121a0a8f0eea85ce42a9a1e990be08566439ea25e904b14e3f618920a4904498524c3ffe1e0b0a65872ac2f561ec90529874a42da6152905698f21411a20c310efa855e411853e7d8ff28524c3ffe0a9d0515821cc29961cab04fa857d42e8609d106178230c3a0a1e330611897a415a537bd8fc48896417e2085f0bf682a74716214cc96dec5ba42fc935bd995e87b7c2fca37a505478c6b412d60a9b178e8526c11d6175b101e4caf6617a1f89178e82024153621891c5ec25ac2c8e36f8985ec5c6c3936096b0e7582d1c3a8e36f89d9ec30043fca1d9511f482a6c3d36159b04b585dac39d6155b0b2382dac298e36f90f6f8bf74707a1740991ec3004133a26ad0bd087364780a1fb49c1ec5f946f4a0a8f101ec9ab411b2272497eec5f946f4a0a8f11e685ce257bb160d04ea87ed46bba09cd0f864d77629260b1d156c4e7763fca28dd0eca88fa415361e9b0acd825ac2ed61ceb0b238581c298e21ed1b7c82a3c6f4a1ede946ec30042fca16e9160e8b6747cba096b0b8d8591c10921cf1057885d04395e0b6b0bb587d1c6df21e250f6f4f97618021e6b05a385d0439e20849044d8526c3936176b0475873ac170e175b0ea38dbe43dbe31b51bcec7f94133a1f05135685ce43c46159912364b6763fca2b1d04b582a6c168e2f1d044d8726c2ed61ceb05c38751c6df21edf14768de94151e1f05049188e643c45289d84ce821d418ea17351e024bc7614921f8904248202465112b1d8b8d8591c635a1f89054782fc4101216090f048862412de085f1b7c87b7c39c21f630f5a873342c96087305e54b07618020a4906038581c120e096b0bb5873ac2e361e9b0a7587e24109208f10e788f7b62a5208090ba04d7b6111a3ef50f5a821846e5931ed851987d9243db099d0aad8561c64d936ed86008301c120e096b0e7585c6c2ab614eb042485ce471db08210ba04a3b656da0c070b03825ac2ed61e9b11f48c6b46a212b6d8ff282674555a1ce1054787c1447e231ad04b582a6c70da089b0a4d85dac11d60b870bad8c9b612461e23135685ce4397a246d8fbe87f7270db0c01052487e24109208090ed0859c42a5226ad156882d6c2eb61edf0bb5823ac170e15471eb48788a635b0c010b8d8556c3f121da11356c7f943e0a0b389556c7f94133a1d9511f482a6c39c2096b05478556c2b0e1739059c89ed41245372d860087f94133a2dcd042f8edd411d215e90eca88fa415361e9b0acd8738412d6176b0e7582a3c1236171b0aad8591c16d616070a6385ce416723d250f6f8cf342e8236b10e6c85e243fba09990ef84cf362fca23cd8f4c87894395d2dcd8bf285ba4189217ed054e828ac10e60bf30a6582f2c2bea14cd046685ea43a8a17f09e66c25ac2ed6171b0edd87a6c10ea23e905d087e227e9b0875063a8788c1246177d0a5e87f72669b0c010ac382e1c12d6176b0f3582a6c113617bb1a26485361802))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37fa99a3c750c1846158705c3825ac2ed61e6b060382d6c6525214786008fc1c12d61e6b0b7587fac2bb61d7b060385d044c0e2b870ec382e1c3ad6176b052d82d6c128e17390f898ee1e3f460a5895c3c7f94133a0c230f118590c12ea1d750fee828c439b226ad0ead82d6c2eb61d6b0bb5823ac11f60abb0aa387e542e263d05047e87c343f42088905264fc1e133a0c5b0aad8561c2e720c231983c72f414b123078bf282894191d2d078ea1829e26a0f0b1d0491826f43daa090c9883c2fac18b616db05a88c0aa6c0f37e305c34981e180217f90ad0877e2640f099d0fd185f542c861cbd0f2187c4c3c8e1d6b057585fac3ea216209bfdc561c170e096b0bb58746c180e089b04a38f414161217889cfdc956c43f609e71f85487ee2fca1fe504ce8524c4af61d8305c18239c39ba1553157987c4c2e260c630bd78ddec18461f05051287e3a6ef7158705c3825ac2ed60a9b05238226c5b26278b0509495ee18020a490bf28912c192216910f48821043b9217c914dd8529c60f630bd042482bc42f8a1f269c3dc260410e61fb2983dc524c180e0a070b03825ac3ad6176b0b8d8591c16361f470fc487c4c2e263da905844a6ee29262ddb115d8301c12d61647135dc7c4c2e260ba30f7182b4a457717e50ff28c2f447e61f8904248591c3c8e0947048482bc412d61d6b0bb587c9c3cb60bdb0f1d87fec3d8e1edb0b9d82aec190a263b0f82828943c4d363b8b1982b4a4c77323b0fd34e8ee158614c304ec4c8ee3fca099d0a4982c7443b60ad30f7287b8c2a3a1f950b62852cc3eca1f7d123082b0c3fba09d90b4c859e25bb70b470fa3825ac2ed616470b0388fca43b71fe504ce82e8c128616ed0f898f8a42c8e1e47185e8ddcc12d61d6b04248308c17b61e3b0f3d82b1c15e21cf50b19832142baa0b150fee87df416fa16c492adc300414921fe504ce87c54152a1d950f74857a457960c91054885a4411ce09e70ec08210474d61e2718758ddcc4a3616470f238551c12d61d6b04758796c17b61e3b0ebd82d1c14b608fb056385d6c2e7226ad1c4d853643fba1fa30f5e82664190a312b0f6287b8c47d5389b84ce82a1455662b1b1c758308c397a0a590ea187e9a56371493150d82b4c174616330b7687e9a4a37099d0f8985c4c6df21fa305a387f7412d614fd0aad89ab2543714930b238791c2a8e096b0eb5823ac17b60b47052d87b6c2eb60a85056985ce45566290b05218296247d7099d0a4988fcc2c8e154704b5823ac2d0e0b470bad82b4c4d5a0b590a6c8efcc3fb932eb8f4e87b2c2a561d0d0bae824d45fe138eb85618530c3bb130eb84ce8524c180e0a070b03825ac3ad6176b0aad8591c12b61ddb0fa389ab43e2617130a7e82e8c15a61ee30e9985fe43bb13a6b8bf282f6450d60c0704b58591c3e260c631c35c28943e4d286b8a4982c74617a37731be58591c3c8e096b0eb58796c17b61e3b0ebd87fec168e1ec704dd823ec2ff60ac71d158529c5c5616530f7189cac121208890f868fcac3bda3e930b2687e8c7b661fd49f95c2c746656151d0a5949cae2f121ec50578832126657099d05618530c3fba09d90fd1857542b8a312b8484822247c571f0d0f264b8ae2926242b0569498ae121a09229d15c7f142fc92a2b84ce8308c29861fdd0fd1857541379242b85d187e9c12862c329815c267418f21e790e5e831626f9717e511f98ef2e3f8a14a695e5c267429263f0b157988fa415361e9b0acd825ac2ed61ceb0ac38581c298e36f90ec182e0c184532cb8fff857fc39ce149f0a7f8abcc4196244b10a588fa241970c010ff28524c2f2a09b30ed982b4c168e1f470a63825ac2ed61ceb0b8d82dac2b3622d290a5c7a6c2b36176b0e758581c62e53a4b86038dbb412d631ac9125c25ac2ed60c0704a388fca48972c1d1c294e12e3ffe1f3f05818263a40971fff0f0b82c0c11ad378b960e87f724f170a490fc4821242c120c09047888a0c2a51358b8600826742e36149b04b5823ac3cd6175b135685ce4751708d90a6c8ab8a651716a50452829ba7917176b0b034b22e18ee1de30e7b4922e3dc217409c45c292429260ba50fd28eaca7e17099d0a4987c8c2d6e2af30f894ac2e18c61f129985c556c29d636629e85c30ec2a892d0b8ff285e546f3233009c85c24247c15290b8ff28550c16ca1e789f05c7f943fc61ee50f6287e543cca0c849905c524c180e16071f14825ac2ed616470fa385c4c3e2616e315044bfce121215c49bf9c26743eba3bf38a498594c14863c7291f9c26742e262ef30f894d7ce7b220c2292f9c300410921f890bb8887ce2c1217409f79c80e43c452ef38fd18dbce2bc61fdc9379c2b4c16ca1f949579c30042c8e1d4704b5873ac3cd60a9b0e4d88fa445a530f38600829243f6208710bc44ddce2b0e0b8704b585dac168e09471b7c4f5ce1536159b04b5873ac2c8e14c71e924c5ce298e36f890b9c267418ea08750f6a8fc4a4ce70c490e7687ca461a62be10b984f1ce2d860c229639cc54c39393473854d88a0c70e7096b0f048ce6260e71cf115ee85e227f6738531e8288fa47e0616469dd9c292429261d6d05b682f327b670a490b14878a43f4e160d10f14a6ce11d6154698d9c5f94124a15250512858dc2b3e3ab38a578aace18c60af10f898591459671e471a59c75ac187524b3862485f9411260a650b328d7f27e67096b0f634bcce2cc616329b99c2bcc14e61d8a9d99c20043f660b0b05a58532c13020c69053a87c842be929338f4e8727461a60bf50afa8db4c18fa3a338b8c85d7254671d4712628a89244670ad305318b0ce2dda16329a19c27b42c6524338f398282a706717510ed44a0ce14ca0b910edc480ce3d3a08930f418260c17e927d38b068eb8a77a70c490bf287a743ffe1d61058c876446da60aed053285ca4177216c1049e8210a6da708930ee98574c17712ad38f79855cc125522d3978e8c20a79a71dbb0fdd825ac11d60b470aa38dbe261a7089305a58532c2f560a75052987d0c17e92b5384008782c2a16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21ef8a9482b4c2dc61e1d0a5949bbe66021f949d77c21cc2a552aef84008730439a922ef8406858d42b692cef8bf2874942a4a0bd69c77c5a8413b128ef8ff2825942de215449fb7c7e244be627c09bb7c5c6c3d361f470ac48cc0415a60c090f72854a412ca3eae9cb7c301c120e096b0e758cc2a7cdf099d0a498760c17060a229d37cd6847d412a6f860085f844915226f8f3582dac29d6096b0bb5873ac2b0e1f4704838bd027f5f1e250ad14bebe189208930f0585eac61e92baf841d89cbc475f1e630aa24f6be126a15b496d7c7ecc2ce625af8439879cc39e60a2b0a858e70a7d5f1fe506038581c12d6176b0a5d87a6c455f23e90fca4f2be3a4a0bc69657c28ac10e60b4a9257c2d1c298e096b0e7585c6c2b362f2f91f482e226e5f1e7304a549cbe133a155b041d854e4188a1f5905ac87f74150a1e071497c23ac3fb5312f8600826742b8209c10a9c87d6416b21fdd054288d82445f08ad0f9687ada585f3b8f0f1d4d0be120a17e49217c542c3d91382f96bb83002505f0c0104e0877042a993fcf860087f845ced37cf860085b8417c2174095e7c25ac12f6090c91e7c7f942d4a1f1296e7c7f94292616a513044e73e532e174094e7ce75c2b0d31cf85b58873e45ce33009f67c591c3e8e09070ff282a9468c52acf86038581c12d6176b0b2387d1c79ad24cf845e87f72719f1fe51ec985a9447e920cf8b4e82a74143a29129ba7c7cc43da20ad1144b85a7452260a9c9ea7c30043fca14930b5087284532e0bf90af288cdc29712e4f8f648d93e3da20a1d10194e93e10020c490a95874ac165608730f3982dcc39e6150b0eb987cc43d9214d104c04de3e55a61d3093c7c5bec771f096b0b234ae3e2fca360f05eb858942e1d2d8f8f0e82b0c6725258f8ff282a9460c6226298c7c73cc15e60873053987a2c3b1608b904dc4aa3e14921fe504ce852e4761e17f90efc820c42cd21f590b1c827243fba1f95052187d92761f1fe504ce8524c2bca09e50569820c41486263705fc4a43e128a1545059282a127c1f08370a56829ba6c1f17e5051282494106d2a0f8fa287912641f0ad104c04883e15a21f309e07c524c186617d306264903e2fca09050ec74a03e2fca090504db4803e14921fe5045282bc43f2a0b8904b28b35267ef0ad30fee8f7de79161f4696fbca45c29e935f78b63855342ed614fa94fbc7b0463ef0b89055085d027def1fe505618579418461f950bc3823ac2d7522f78b3a873d279ef0c010ff28524c2d421ca114cb857e4158614b905b282b4a6eef0c0104ce877042baa17410fee8730c532d2d778b50872842bf125778ec6873d272ef1fe50b768298c2eca0b651b3b4b9de13c217409b3bc553439ea1cf10ea84a9de29261d430b21828cc12ea1f6504b18af9a70ef176b055d87e5260ef1ceb0a63481de476e30c09fdbc31cc2ce60a730f398732c3e960a7504fa48ede29261643061182b0c446525b78f76876a2736f1fe50bc4826543b1121b78ff285c94121217889b5bc2924133a1df90bfc853f410620b690504830b2696f1fe50e5289d5a716f1e090be64a2de2fca0c651f6b482de3ad60ac69f9bc30045186323d1c9b49cde298e1ceb0acd4acde18460af9053c48cde2a860ad29e9bc2b0c18452d37842487e2411e22cd49c9bc5d04526f1e6b05b5825ac2ed6171b0f4d8b64a4c6f1f590fee4e8de3fca155b0bad8938c12d608eb0af4879ac1536149b18ab4c0de133a1e6b05b5853ac12d6176b0e758561c3e8e090719808d7ca5baf0bdb0f1d83214158939d784b58576a53af155b04b5878ea43af08730f054fb5e10021cf3182b821cc3e322216956bc300418420a210aa24f35e29261f130b8985e8c729138d794a98200251af0a850b224c35e10020c490b888749c5d8208a693abc76ec3f76096b0475879ac1536149b11f48c55a4aaf17650b194e55e572e149294abc2b0c15a531578600829243f1208490504878242a5217710ba04c95e29261f130b898768c729134578b238a0e4546538578a5c857e250af09ed0a944c15e39e60af30439829cc3d161d8b045c87ae2572f1d330b9982f32472f086b11714f65e3fca0aa50b9c8f5a4732f29b30bad4a65e18021ca10b5087fe27d2f096b06034ba5e6d8a33009b4bc26044d2f1fb30b398aa5e10e61e7305158542c10d6349791718925e4c2e169c9c4bc5e442e6128978400831241456092b0439855cc3f661e0b0f79826043d92159104584b45e75461fed054e4945e2fda1ff09c8bc2bd4522f09230f3d875ac3b0d3e17854e87c2448661e2a930bcbc8c15393a179b628591a542f08730bd588b8a442f1fb304c04f05e12560a9c960bc5f94120a1e050e874e05e14921fe50534825a43f293fe795f082e2a5fcf099d0a4987e8c1746234095f3c29243fca25e70aa687aa429521f9492f3c29243fca0aa90ad487e5243cf14930f8985c4c40720ba30e998581c15a622e78bb587d1a79cf17e50f02828143c9d24e78b618e39e292617330e99830b241cf1f13101c8318c3f460c0704b58316c2ab60a590b9c4f59e2c6230671ab3cb99c4acf16470aa3825ac11d61e6b06038ac9a5ccf099d0a4985c4c40721d331933c2df4180e0a0704b5875ac2ab61e871433ce8042d85306791d38301c12d60c5b0aad8591c2e721f1306318ee1a474f099d058e880e4128e15470bb5823ac2af60b870bad87eec2e7226ad191e87df43fba1cbd13154f29e2fca16ef0be2821ba494f0a490a49855b416da0c4c9053c80e42c8e154704b5823ac3cd62b278bad8ca4a664f3827040f48c9e133a2e270f238551c3ad608eb054385d6c424f0b430e5e85ce25c4f1f130b8988fcc7a0a1fa3050982d0c39b20a871356875ac3ab53827860082674668e21470ac0873c43baa274706118788c2c861d75196387f74180e1e0704b5823ac2e361f7b0b2385dec2f120a4d0b89857343e1932c784ce8a31c12d6155b0b2389ab429fa17129463c5f943c762f471fa3c5f143cdd2f478a6c8578c2d8927478ac382e1c4496) (ReplayFast.packedGroup 6 0x1f7b0ac3825e4149a0b7504915b44629260a9b046d85bec168e23e905698e55c7dee0c230e5c944463b0e61119549829e2822316ed0b318d7dc5e656e11860082924133a5de10fd8831c410520a293508c311410760c3b051d825ac3ad6176b046d8301c168e1d8704ed85b1c3fba0a7911db872e2d0231fe504ce8524c3e461ca304f3831bc3cca1c990522820ec18760a3b04b5875ac2ed608db0ead8761c13b61539053c8acdc39715de18bf28267490c276e10b4c872643fba1caf0b938745c106e08af0ad78f83c83c30c0705749618412d6158704915db862fca54e10e5785c9c3a2e08370457856bc7c1e52e185749618412460b873a7085dac16b61738ba70c2184cb8154e18600829243fca1e6533b09ad841922084104bc87b6c3ad609eb0ead8761c2e7209230f0682442cec3099d04a887bc4c6420978b5b0c30049ac2096b0f758556c2db615390b9c8d87c77fd4d618600826743cd60c070ba087f742baa1e6304de8741c3ad61d5b0a9c85a842e715e61852485f94133a14930636855b42eda09670b2b8247c2cbe1f370574852b4b0c209230ac38761c12d61d6b0603879ec3fba15d50fba561863fea68618a709170290c30a490ff282674292675a10ab682db43ace16bf0ed785ab43cca1c990578984847f9e17390aad8756c12d61d6b0603823ec3fba15d505265d686133a61a10b4c872643fba1f2704d78a1042d5a09e1146158686133a1493279087c9c135e16ad27e08ff3c13c21e6b0ab582dac3ed614eb181b825ac3ad6176b0475873ac2ab614bb0a838256c12761e9b0fa387f6c120e153911f487f742baa09bd053182b4c721638eaa790c300414921fe504ce8799415e2371f2a90832442d221e793190c5b6c13b6096b0bb58301c147623af0fee55486c2423fcf0b9c8756c8f821d6b3ce082b1ca24316ed1799584863cd60b6b04b585dacff816e218ff285e9c17be1d970eef8207c173e163f0fd385f7c2eee0b970b578767c3fde1e650e4c87cb4ef8216ad057893f047f9e1e6b05b5889bc606e096b0bb58570cff8316db15d78736ca7814fc19d1b85ce2ef8317e52be0c54dc15d255c0a3e0c556c3ab6096b0eb58236c3db653c18e5c829e2c783083b061d825ac3ad61e6b0ead8a9bc2e7155c18a7099706141a45c1988f93302f383099d0a498aebc12d60c0705a387f7415a61e431e9b57b063a86160d049153b062c1a0ad50ea18e45acd831fe504ce8790c3a860b9f0eef878fc2bbe1fdd0bd982a94b9830aad19055b3062b221ec8a660c5f943d3a1fff18bf946043d6a17bd2ca09b104a6821cf30b7987bcc10e61e730ab987494124a17ab0f95824ac2ffa169d054e87674173a2f22a9a0c2004189217e50f0a87cc4116208c10ac887b242f5208691f0b5e506143a0a9caca0db104100217e50f4e87ffcf882169d0515878ac125608730f39855cc3f661f2b0f7988a8c3c2a1d250f9885ff42e421f9d04c05f1062fca092524205b1062fca1e0b0439873cc14560a9d0f0a87bd43e6168418f7a8e24a90830801062485f943d3a1fff0f0a874942c4a2daf2cc0879cc3be60a0b0f9585ff43b3a0b9d0fce826043e4217210f8487cc42e521cf30f7982dc410e615731cbf8f05ab30316f30f158a70a930309111b5185d02a3031e9d0b1e872d47bfe0801062485f947ffe75010f028b6bc3e6208b105c893c042d3a0a9d1f618f78c10d21e0b04858542c10e60a730f398202c189617f30e6a87494124a08ed06468818c67461f090e908b45a9e030801062485f943d3a1fff0515878ac10e61e730f0587cac3d9222a30a68826042cba1d250bfe5d40610020c490bf287a743c2a1d2504928b6bc3e6208b12600928042c561e2b0539879cc29e620630bc885974165209810e9087c2294030c490b4e82a743e523ec30bc88782c10e608f2a600c302c14160a730f39853cc14961e2b0bc88735429da169ca800c5a7472fe0a9ca000c32342d393fff840085f9429821e1504584effe2d42091095ffc556c2db62b370a9c4f7fe10020c490bf287a7439e60af30b7987bcc10e60a730f39855cc3a4a0825049282fcc3c160a4b0505824ac40c6169d054e8217418ba165d05de8e5fc39aa2aef050087c243f521ff10f64873b465d5397f8a76823b45f5d317f8400831242fca15b50eda8a8fc6b7e1f550a6a8ccfc39e60af30b7987bcc10e60a730f39855cc2c4a1fb30af98282c125609810b4e87c843e12172905b84d6fe100217e51a9f8ccfc39e616f30f79821cc3ce615730f0a820943f660bf30505824ac153a20bf04c089d7c3e421f08905fc200418920a010e6087c243f521f4d0ff84ccfe2fca1e151e9fc20045b5e263e9a9fc20042fca1e0b0a85821cc3ce61cf30b39878544c7f1f3111cf822c2547f0801062485f943d3a08930afb8303c12020b010fce8817c3c2a0825196f8782c12161d0b0439829cc16e61cf30625828ac2fe60a6b0f98873542d3a0a9d0646823b410d22d1705294cb7e1892355f13af858ac12560a730ab98292c3de62aef0f98879c46ebf1ed10f6449d7e2d3a0a9d06468fb0c39aa0af305398292a6abf0c490f848a97c2d3a0a9d1f6187ea43e9a1cf31d51821cc17e52a5f8624828ac125608730ab982fcc3de61f310bd4828d43fe1205f84058282c10e61e730f0585eac3c56249699cfc53b44c41239f8b908fc7a7b3f0a490ff28524c162a09e50af2854a415a61eed11824ba7e180e160704b585dac2b0e1f4719808588a793f1fe505ed878ec2b8a1dc5059283212613f1d9904a8825e27e3f14c104c04bc7e3e52169c9b8fc7f94133a15870ec3825ac3ad60bdb0603830ec3fba0b990f318a43a623f094b1e51879cc3c560a9c9b0fc59443a8609789d0fc236c2bb614b90bfc4887e14921fe504f4877a42a51241f8ff28306c2c36096b047582d1c2d7626ee9bf7c570418f127ef9c778300277df15690a594afbe7d2e1f0699f7ca73c3ff123ef846d8576c70ad2def85ed878ec190a16c49cf7c54a42eca0ad298f7c2b943f29)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010524832442d221e2904f3879e4660236c50b6d595a618020a490fd8831c4145216d7058b8cc04188a0b4704b5820eabcd30c0104ce8524c90d258690f918728c18de0a45041d830ec147663c104b5875ac2ed61e6b04f58756c13b615390b9c825e47f9e77c8ac34dbea43b5e3300a434c2d1c3e8e096b0bb58556cb9520b6b34c45bea6180245a90578984847f9e17390aad8756c2eb6096b0eb5823ac17b61edb061d8526c12f20c450ac48254443e60a84a2d4c5f94b952096b05a38cc046b0209670b2b8247c2cbe1f37057496184e9c217390ead82d6c8f821d6b0bb587b6c170e097905118254439864d60ae54c30043dd6155b0b6d9ff22a95314930bd382f7c3b2e081f05cf858fc3f4e17df05cb85abc3b3e1fef0569872643e5a0b470fa3825ac2ed6155b05b585ce47f9e77c0a994c2674292675290ec18750c3e5a69290aef5d4a682521f2d24949a4a42bbe0a1f3d145a4a69d926e30a494c26742dba1f9f27649de4282531fe504ce8524c170617830bd78308c3cca1c9928885e8a6d0221f2d292487abc18ce1f970e4c830043fca5249060f85e7c2a7e1797043387abc3a7e1e6533e4825ac3dd6155b0b6d927c4ff9315390b9c8d87c12f277c98b5082544122167c98bf2879ac15364bc92970874da97931fe511f48ff3c668e17390ead82d6c8f821d6b0bb587b6c15760a790f7c87e52b3930c010ff282674143216190f0c85ddc3f6e15390ea190e429d930a490a499b324174a08650f5382a5c2fde1e9f0a578207c39321d43053c9c944a3216cc9860087f94af125f890ea19492410aa15a705d38565c3cbe095f05af87e042c820aaf0f3287264ea9215870ec382e1c12d61d6b0bb582a6c11b61edb0af582d6cf292361f0b9c88fa4122175498bf28248c3fea16e933245e5263fca1d8705c385e1c3ad6176b047587b6c16b616bb053c854e43f2a1cf90e5c5992618461743051a85fb4509a0a9d1657829d2a4930c01052487f94133a68490fd8831c410520a29058b879943932725135085a126149277890f1487c9c39327251279095382bf130b9f0fd382e5cef137b7123c455e262c7e1d43340851e26133a49890f218750c3fba17a705ef8765c2d5e1d9f0ff78301c120e1c9904b5873acef82155b0a759a6267f9e1738a4c4c7f94ad121daf0bef979843cca1c9933b0927c412d64d60ab44c5f94133a7889364485a6439321fdd0e5785c9c3a2e08af0ad790784106d6c89bb7085e9c17be1d970ecf87fbcef8178898ff282674b61216af0f328726415e2612124f88ff3c12d6173906038756c3fba1d6b0f318f42ab6130a490ff28524cade24f210b938745c175e086f0457856bc97e20b1505b287594b8123fcf04f0879ac2ad60b6b0fb58c0dc12d61d6b0bb5823ac2ab6095b049d87a6c3e8e1fdb0a9c854a415a60c850e998e3acf8130c090f62570262fca149319a385ce42ab61d5b05ad825ac3ad6176b046d82d1c3db60b8705698248c15861ff505e7872e42cf209d10b7482814132272d10b9852fc6133a49f104b5879ac180e0b471fe787f7465261d5b05ad91f043ad6176b056382e1c476d49f18aad85b6c2b0e1739053c8affc7f9e1cb905b585dac39b556f186008267429261699142087f7413c20c0705038581c3c0e334704b5875ac2ed608eb0b8d8556c2976085b049d822ec3d0e1e9b0fed89ab4740223e90ad0876842b1216c314b087ccc2e661f68bdb8c5f943fca099d056e926c415321c990e5785c9c3a2e0baf0ed7821bc2d5e08af0ad78750c91a27bb105b285bb4a4e2096b0aad8561c184609230e6187df43fea0bcf059c821842dd20a0504e89cb443e6152718600829243cd60a9b046d8301c2e823fcf11f48ca4c668e1d5b0bad8730c3ad608eb0e5c87b6c158e149b1485858cc5e3a15510426854a410121588bdd8c300429264db10ba08ff3c39b2334713568530c2ab66db19b6282b4a9b6314930f3582dac12d6176b0ac387d1c7a820c22a4d8c7f94292654b1392890144395e17270e8b876bc2d5e08af0ad7875ac2ad6169b0a6d87b6c2e8e515105b282b4c298633473658cff3c5b7a74e1041b552c62fca1fe50a498750c2a8617a705ef8765c2fbe16af0ecf87fbc3cca16e92f1882bc4f262096b0f3582a6c17b60b471fe788fa415a617390ead82d6c3ad6176b061d82aec188a1f950f7282a12f263155b041d854e42e720c450a6c8ff3c150a292f0fb5578c6ab821536b718c5f943fca099d3bc882b742dba1edd23e885e9c17be1d970eef8207c3f4e17df05cb85abc3b3e1fef0f32872643e5a57c10b5682bc49f823fcf0f3587dac12d608eb0aad820ec3fb61539062285364150947d18ea19c944395e17270e8b82ebc3e4e0b170ed7852bc10de09af0457856bc3e5a7b51054c923442d5a51d10ac38a0e499a151d18bf282674184609230e6187df43fea0bcf0502827442dd272d10f9882184746e26acb968c73cc3de608730ab98782c12562563054e533462b0e0b8704b585dac3cd60a9b044d8ff3c6b2548d1860085f94106e0ae92c308248c44de0b870ba09d3842ed61cd905ad89ab2f6a30a490ff28524c80a21d6b0ab585a6c29b61edb0ba394544162a0b650eb282b4c2a5214c30f0e8308c7a263f330ac35454618020a490ff2825e414f209510aa8872e42e8215290e6187d643fa209e519f78308ae4a30c01052487f9429261e650e4c901443ad614db0f6d825e414f20c910432872e439861f59061188c4c2a71405184ce8756c3b0e15390fbe8308aef230c010ff282674dc421d432ec8828642c321e190fdb854e487231e6530888756abb230a490a499fa44174a08650f5382a5c2fde1e9f0a578726414f25191b3b0935848323096b0b6d5fa46d0227691055782c5cbbc17691860085f943fca099d0f3287264dc22085504aa855543aaa0b550ad382e9c3d2e15970ef78797c12be1f810b208317c3e5a4711049b82ba4b0c2092316fb82e1c2ca2176b0af582d6c12221738a388c2bc42d5a41113688825ac2db6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x166d0fdf82274ecb27c78aea2db3e410e614cb0a9585eac3d3a08933922985143d06098338a2c2b443c6a1df4b0a2c20043d3a22e324ac8af0c2de669b90ada879cc11421d35054585d74167a0838b922c31241126166d04b682b443c6a15f4b622c2004189217e50ff28224c2d921ea504d2856943b4a16a7044b8725c14ee15ef048f8747c163e1c9f054f85524169216930ac987fbc178a15150fe285494124a0a250b378267c146e08af0bd99dee4da0a1ff5387c913e48e0a087305f982d2c29960bcb0a95856ac14ea7c7939428260415a21e350f98856d46e5e16f2b942c200418021fe5050087d042fe25f050b0f826b43bc609092e3c85c4c152a0b150b238a8cc12d61e6b1e4f85a842e815f058f4e85fb4146a0acd04fa99c1610fa14e2a382c200411e61cf30b25828ac79261f31045882a7429825d058f7a87ad2da0b08010ff282034e1f244f920fc8307c800a7c790efe854ac10e608f30e798562c2c9615cb0515822ac3d5608b1054e915e413460ab90f3285e44b8f208d504608587c3d6a0b4d04c6530163fca0be91be79356474de21e306038581c12d6176b060d87a6c8d714005840087f94fbf20981046a876d4d372094b0458879cc3b221e2b0aa782a743cca5c790bf68587afbf308010ff28788414026cf90439854ace3f2154f0ea1879948f320922b8fcdebe42e321f553f7c507e6175a4678bf7cc20043b6a69b90ea587cc416e60b210b45820e2f5f31e9d0bae874d42b6a1e4b04a5829cc3ce614f30b798f24ad9f308010e798592ca9f31f310b90856d289f31fe50e8285c143f9e71790aa75c3e63d3a1fb30eb9821cc16e6164b0415828ac1656169d3e3c82bb4f6f31db50faa909e2d6f317ad32bc8f64c3cd60b6b0a75825ac2ed61ceb0b2387d1c120e5838b2bcd18e4947145798f4e87ffc3fb27059061e8210ae2f30801273c82604ed721d910ec58d78411614e7984ac873443e623fe705bc519e6feb278b90f11966e443c54a798a758be04c5715279a6dc85d72c4f31cd104c0509e645de175cbe3cdbae43d395c79852487f943bc6090904d685c4c2c8e09470ea3825ac2ed61ceb054d82aec393623e905c487e543ee25498bbdcc28b43c5a1d2d0b0f8307c3bc6090905789cee62e2653b98b238751c12d61ceb2edcc2a6c39362f2ea6dcc27f445dd75b984fe8f6baab7378b93fac8788c5e8259b99d0b8879ad3731e9d0e7985bcc10e61e730a958252c3b6a6eb98efe827f42eb976b9858c876443d7166b98a54857c28d730c0105248887c5dc61eb10b58975642a5162b98f3582dac12d6176b0ac387d1c43c574b993569c3642e7164b986008ea2c133978b9bd9c8524ab1736cc104c05a2e6133a1e23049182df4499d60b986008288429e20c44af9cc30044d5a17390f4c85e842e8167398a499d4e4f6730c070b03825ac2ed615870b2387d1c86731e23049187c4c2e264d398be98d422ea73099d281c825ac168e413904a38551c2ed608eb05c387eec7e9941398f8985c4c7ad276391b038788aec73099d063a9df6410e9463986008301c2c0e3ccd10a6528e61802503904b582a6c168e23e92c1c8551c3a8e3f0d0475873ac3f761c9b1886560e6133a14930f8999f642e25503984ce876ec2c8e0c75043a87c4c2e2677d9855e823f43fb967d9843185e8c79f17bd984ce8524c3dc615e317025cf66feb21e2310f38591c12d60c0705a38878c3fdd75d98b529236473f565d9840083184edb179d986008556c3b760b39063a821d42f422fe2a0ecc79ac29d6096b0e758241c43d976d98ab082602adb31493058e9fd643c46092310f38591c3c8e096b0eb58301c168e08fb0bfd8878c5fce164d0619877b289b31fe5055b85a944ab6244aa46ccc18c7b2570d98600826743d32099916b15fd66659237731f068ba7a9eb315ad16ed5dd6610020c49058887c443b717b598561877e2b6b34d5919805ad662eba0a530e95879cc10d5635984a1858ca86b308f90eac5f5663c6a15b4aeacc21443ba21740a6acc2d1c3e8e096b0bb585c6c16d637cf10308e28292b30a0d2d8c5c566141a2daea8acc2924153627c11e4f5f96629e21740af2cc2a34131a14ed0eb85d96675de0a2aab2cc31242fca0c730b39829cc3ce6178b0a8587b242da21ce50a7c5f16657864cc0ae2cc31242fca1e0b05c587b2439ca16d1047c5e1663ce61672ac2cc5f942b1e0925059b5c166189208930ed2826e42a9d7f99840087a7414aa1e550af78297c5fe167998f7282b4a8f330c010ac38761c12d61d6b0f3587b6c613e1740a1ccc3004133a1d550b6f9bc645bee2e970b3d5966644c63292a2ccc55443b5179998f7885d02b333250d19a65a6663fba0b990f31826f2a3330c0104ce8308c2b0e1d8704b5875ac3cd608db0aed8301c3db61e7904bc872e417321d990ffc87f742db21740ae4cc54942c2d6c9984e887cc2993360990bf25d2663ec20980aa4cc5b942a5164998ff28524c39761d870fca87ccc184570998fc3873ac3c3560998a9287a3a81330aa10a885fc66181a72d104585bc661802099d04aa8755429e967198a708c47c62fd7b19857685a72b6332bc30ada8f4fc3b6973198ff282674292659c9299485a542f2a0bb30ad99b0642bba1d830bc185d9c11ce1d570bab82c7c3abe087f0bd787cb439320a790b6d87b6c12d61d6b0f358756c3b0e17391f37821847f9e1ff516de91704296d6c19aa548750cc8321f2d2ef459066174e15970bf78257c2dbe1f9f05578cc0439320b470fa38231c12d6176b04758556c2db6083b2e5485f6c15b61539053c82bc439720c4505ac82a12bbd369e90f57874fc143e0c670a5f87e5c3932486919805a7a618020a490a499e3a43f4a08650f5382a5c3d3e14af0e4c829e42db61edb04ed825ac3ad6176b0f358301c13d61d5b051d8ca4c2a720c451fe78a9bc2d421ef104885e3a6a6d273690e4c872bc2e4e1d17063782c5c3b5e08af0ad78cc04168e1f4704b585dac2ab60b6b0b039b2c465257369b2b4979a2a6d3) (ReplayFast.packedGroup 6 0x152528ba87b5ad7eb73f51bd287b5ae7eb17e50ff287a742d4a6d750446828543f8a1717317a877f43eaa69b90eda822c43e62164b0f258752c10e60a7305b987a2c29e61d8b0ee585a2c2f22098d0b8c878f4137208390ebc822e2c5eb73750b4e82a7411da0bed35ba821cc2c965f75042b826b43bc609090b898591c12d61d7b0b7d85c343f995f758f4e8224ceb721fed35ac55dd6135a1de30484830b4b6eb278f0b895add6112617ab179a5cdd614561e2b0439879cc2a56094b3fb25b5d6a2ea1796a6bac28ac2c561e2b0439829cc3ce6152b05258252cf8f25dd4a8bac5f943f8a0a250b8b9f0d43a2d6e75840087a7484ea0c55052a8297c2abe14df353ac7ad42c9608730bd588b8c57854275840085f943d3a6dd50ff48206418320c27060b859dc15ee16f70afb877dc181e0a0f048082c043f3a43d50b0982f142a2a0a150fe282494144a08770aeb85edcf86a1f772d9a942d41456162b0f15824ac10e60a730f39855cc17e61e0b05a58532c3d960bcb0bd58772c2956166b054587bcc14ea0839045887cc4e16a0c49044987ffc2c9214ed059482e44ed2a17f10ac68310c161a1cb505e98294c3fda0acd049988832e16b375f0624542d63ffe169d054e823b472fe08730e798562c115608b125009ecd6108609b8ad9adf4d42d3a0a9d04768e5fc134608730f555f4d618921fe50449828ac2c56092b0439829cc2ae60bf305a58532c179615ab0a798762c13561ef3053a8268ca7aa08b10e49826e43b6e17910b82879942c925c790bf897c1429ed7c358600829243fca0bad063182bc463861f130b238791c3a8e096b0eb5873ac15361d7b061d823ec393623e905c483024121216090a9487c342e820965156b87932a7ab08930f698268a87ab17e50a928243abbab1cd50eda5b756cbaa15230abf873fcb3c965d58f4e8224c902a1d230b9182e4c3dce0ad70b4f875fc15fe0b9d11919f164100217e5055b82f143f8a1525051285bbc17fe086f34aa878841402080115e194d54c0aa6f550b4e858ac12560a730ab98292c3b961ef3045887cc4ed2a17212cca5bd5618021f6d0a76822fc175a31c30631913642e8223cf204a8a0baa6ab0ba90a688ec943e621ef30ab9824ac153a081d0edf826b43bc6090939dc5a55610020c49252a8b6bc130208d530ca95954f2821ec934ca8782aacab162b0495829cc2ae61dcb0f799465294ab08010600822fc175a31c3063182bc4479e16470ea3825ac39d62daf054d8726c130223e90fa0887cc17116055862487b2415a22b52afcac73543c6a1eb4a7cacde9417fd77959e8285dac128d6795840083124fb2a08730fd98782c13021ec905688287476657d958624823cc39e63c930f98859cc3da21e7312175e656146a4694accac73543d6969958439873cc2b965195bd4a822c2c32b15910a76855c41162168d175282bcaed2b0c490f9482ca43d1946958bf682332f52b0801046a8230413194a958faa85d72e52b1fb30b39821cc3ce60a2b043585a74bdca0a9cba4ac5eac3c5664958b4e82a74189208930ff6820745645709595418f27aa12b1f130b26902563c8e1d6b047d57c5618921f29045482ee2ee2b0801281293454d68a6aa50515878ac125608730f39855cc3f66094b0f79953e413014d15a4f282002ea2b1fe50b5299052ca2b1d430f3294662f22b08010e798592c116214c10f5a54456133a1ebd041a504563fca1705056782c643b2208b11b99856e2cc2b3fe70f985185618921fb30b39821cc3ce61cf30a85822c444461f30be0ac561c170e096b0bb582d1c128e641584d68f492882b0c49045887cc42b22375ea40ac20042fca1fe50f4e8224ce2ca1d050b8293b942d061e8304c18560c3f260acf04978274460221f310f1a873cc15e60873053987eccb8b21d8b04c08564414ca1db8acf2c2004a04a49e5b162826042ce67ee538ac5079615064ee4bf72c79cc472d5ee586248e3d411254ee584009cd94d54a54e525728d25c3c1662e50a8552b96100217ab043598b9610e61e730b25859cc3a5609813e3c9f562a9cb5f651a4b85eac10d608730f398592c3a567c793fb29039629aa1db4bfb2d49e43d395f658f4e8782c2a1608730f398592c3a567c790eda88bbc29aa175cb9b2c20043d3a0a2b0f15821cc3ce61fb30a958252cf8f21db50ada88bbc3c6a69658bae8535413017165840085f943d3a0893315287ecc18e6167304b9821cc14e61e730ab9873cc1896164b0ae5828ac3996150b04358272c3e6208b104689aa94e2b222a30f5988b8c3d0609830fb382d5c2e3e0c7f0ece85bfc116e56a523d287ad429827ba4a3d2d1a9418917ba58e5a8312414921fe50f688274413ea220d0f64824bc39aa0bed0f8e8d44c3d7e1d290594826b43d1a0aa311e78591c12d60a9b0fcd88fa42a520a0904f287da2ad4b0c490ada91a963dea1ed11a6182272d54b0c490449829b42cda089cb152c20042fca78a5325294094130262c50a9285dfac94b17e50a9285bfaf14b08010bf287a74112672c50500940942d061e830ac187e4c3ece0b570b8f831fc10ba69250a8a830543f8a495915e1873cc2de61db50439879cc1582088b05c582a2c10721d5904e8823e2d24b17e50ff282f142a2a1fc50492828943fb22bc30a77822dc175e7425045882bcc3de60a730ab98762c125615b9054e82b3c3cca5c790bf687afae84b08010ff2853043b221eb5056787994b8f27025851a87afaa04b5bc535a29f1e42a561d2b0439879cc1456150b043588b8cb302169cade2c2004189208933ce2829b42cda089d0f15824ac3ce6157304a587bcc3b6a14c104585e716100217e50f4e8545492b22bc30e7985bccd37215b50439879cc29aa0ac10a9582a2c2eba167d041c5ab1639e62a1739685cb1610024cc504c058b16c18a6cf90439854ac2f566144a662c7a7411265d4535a2983143d0609831107873cc10e614cb38a25831618927c790a95874ac749e08730f39873cc1456086b045888b8c5e3d6b4586248224c14da))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e51ecf98c32a87b1f830ea18249c2e3215b8ac1ec224c292617430efa82fd4186a0c1d052985b4c15a60ac31c738242461ad67dd8bf287a74133a17a7048285cc439e60af30b7987bcc10e60a730f39855cc11160b8b0a65854ac2f561d8b052582a2c1296092b3e3c88b8cf6ba08ad0f1682f1c14ce45ed19058f4142c8e096b058398374136a0c350b1a85d74107a1fdd04f1963742e861cc305fa8c35c17da5774ac6ec308c15fa1d430b2c9c634124d60dd8f4e87354296a0b3d049e877d42b72174304938750c18457b5d8bf287a74d37215b5054e88bbcfeca16f53eaec2cf4182a1fc521ac820e2eabb2a6f3b2e830047c523773128d8308c2c8e782d04b582d1c7b2e15991eb385d02dcbb088f0570828daecbb0c0104ce8524ca0ba589d04b58301c4a361e470aa3875ac11d60a5b047d82a1c2eb617393a5c872f416860a5905d1830cc10420a210aa6541763fca1493058e8959c2a861713128d8301c2c0e096b0bb58556c2976097b0f4d87d1c2e720ad30fdc82ccc3f2a221f0486536761802099d2c4e825ac180e3cd3128d8791c2a8e1d6b0475823ec150e175b0b9c8c8f4397a174105a18208413aa2978bd4ec30047c523cd31bb98946c18461e470aa39e0b43ad608eb0f6a87e8c3a0e175b04de8c8f465c5589d8b23965b417461f12b84ed9b342c6271ed0bf285ba4120a1ce12d8e8259c123e17e5050697fb4cc195b1da3368292429260a0d368e82e943f4a31b2be8ec30043d8237eeb68ec2004189217e52adc9e2e48cf27f5904918788c3f061743101c8591c12d60b471d6097074162217110f888249c3a4e0b310e7982bcc10e60a7305c58762c11f208153bac57076d88a4a6d0bf2828bc13a21f310e79821cc17162ec10512875bcf86a16aeb00ec5c2473f5401d9cfd88c1c71155fed8f1685afc8bda09230f119cfb412d616470f898318c144a1daeb9f6c26742df60c071e828791c3ad608fb2cf682674117a14bd1253517b62b0e4ccd05c3567b63fba0b7d0bbe8eecae3db0c01052485f942926616d0636855b42eda09670b2b8247c2cbe0bc904a98754c171e16e9387682184db9a6fcd3db68248c3c46596d04b58301c148e14e13c1688c9c8ada1f36b876dbdb4db9a3fcf0f9b822b4464674e0b7b6c5f94399e1e050bef9edb4141a716cbdb6c3004df9a09230f118590cf05a0c0704b58556c2cf616470b9c8839c2f821dd5047a515b62e821cf11903565b6133a155b06438849ae2db3fcf201687cdac2db7bad043099eb47f9e2dbd2d36919b494da1ea539ec519b6292e46790ecb569b6154e46790bd3529b6d8da0bef0a8f858dc141a08ad2e36c8c8c8b816c6daadc9e2e48cf27f5904918788c43ce164704b582d1c75820c0d1e7397eb417be57acafd6c20043d3a0a550b2a88e62af5b402d0a9b59eb6191e46790f475eeb6ad5a55b93c5c9fd6412461e2310f38591c3c8e15471579825ac3ad608eb16de82d1c14b6175b06069dab4151e161704478763c2c4e0bd7160b85384805976adba5c91332ad5b08010bf28524c3d4a0aa70a4b859dc17de151f0b8f82d4c191e16e93de682834db9a1d4f063287814df9a09230f1187e0c2e86652d05b08598413021fb30b39821cc3ce6158b04c598cb42ab6175b04b5823ac180e1547101c58cb6167217390b2c85464177209b905c8959641171652d860082674103e16432016858dcf05a0c070503825ac3ad6171b0aad8591c12b60b390b9c85c4c41ce1f7d0a8c820842b021f411cdb873143bb2157918c7822c43e620b910f6882b446f01782d84ce880e43fba15470fbe823ac2eb60b38a016c22b446467c58afe6c22b42c6d6fcd8ac382e1cef9b096b0bb58301c148e71ccbde6d4f34295e0c633a5c8e65c3e2553cd86039e2e412d614af0b238ac2adb9b25670f8985c4ced9a0c0704b58561c6ace1e22b4e6c288410420a4cb8e6c267416b60947059c85c4c7a0a23f30a7e8284aed9b68b911898ca4acd9b1e6b0a75825ac39d615870b238241c7de552cd8f35853ac12d61ceb0b238241c7a094ccd84b585dac180e09471e8251336133a3d971bce8cc1ad19b31ed0a495233618020a49063885f9c55660b16bfa6c2834ee295f4d85248524c2ada0b6d0ed78318ca129474d8f118f9e418be7f58b5a6cb2cc14894b4d863187c4c59661e44b1a6c73ac3a75434d85b58873c44dd5d4d86008c16414914d4d86008267412aa15550bda5153612c27498bca6c23c43b51594d8ac482d142c89494d85789f832e29b153904c282b12c29b62b915379993412d60c1b0ac391ae44e6e21e2b326c2a6c168e46b9384c8878ad49b15c1042c529363fca09433946549362dda760cb126c7f942aca17a30b225713612d6176b0aad82dac7f9e0b38b226c29243fca1f950f62825944f81484d8ff285ecc16061d12b026c7a742bfa1efd0bae57e363fca25e712ab53e3614921493045985da417c9478d84ce8200ca7195b8d84ce8588c12461e7d29c6c780c3fb9638d86038581c120e096b0bb5873ac18361e9b0a759163654de46b8bcc6d0644180d598d8ff295c342925498d860487da2e31b1719041c546362b821544b0c6c3124ad1a0892bf46c7a742cb209d9041c856f47465568d8ff6820746bf9468d840087ecc1716098104ac87de2e51b1565289054a3615e21fe50bd98318c175a1e4d0fbd823ec39f60afb04b5875ac11d61ceb05ed87c6c3c8e165b0b1d82e24162608590f22823141509570d8ed9826cc15a5470d8ff287e542c8a1745054252c36133a1fdd15f78220ac61b08f90e9350c36133a14930b218250c67ed4d0d852482a6c17b61e3b0a9483214f811590d8f39874acf8f1490d8aa89166445ee09790bb894452fc1b23e90ac45783612b6093b13f782b12ec1b15d504a65583694f24c04b306c7f94f81a17b327ca992942fca15250f6f87b5c121e7714be06c2004189217e5373a82a042d0209b10ad885ec429921dc70a4b8595c2aae1d570a6b8735c3c021e49115182f9c2a2a6bf4b3fac5f94178a) (ReplayFast.packedGroup 6 0x14933466828cc3aea164304ba823c415a61fdd05c4829343d9a3d12a6c9c29243fca14930fca9064c15a61f330ef28308c2a521d750bba9e532832716ed05d198d62bd271fe504ce8524c3a860c23294987e5414f27d1d0f99831643eba16c2a949c29243fca099d0a4982d943aca0ad30a9485b8c2e6614c31515828243fba17b90f5e87f344aee0b88a049c5f94afc6098eaf89c2d1c2e8e096b0eb585c6c2c8e1e8718ab87c4c2e2637cf345c8278c2dc63c491e395f44e133a711305a3825ac2c8e1f130b898f41413c6098f0fee8218cefc571139e928591c3c8e09471519825ac3ad6176b1be787fac11b615db05ed831ec3d8e0a5b061d879ec3a0e0ac7055d855eccfc6098f3bf187f9429265813058a9c38ab0270a490ff28524c3f2a5c790af282794150a0ad30a9487dc4c49977e38bf295f8e144a1eaeb3f1c2c74e13a5ae30486852e49ac54be38bf2874dc2bae1e3705eb9c2748bda3d050b238791c128e096b0eb585dac3fd608db0aed831ec168e1ec70a8d8296c3db61e7b047d8741c158e0abb0abd82414eec55ae3852487f94292674e3058a8579413ca0ad30a9482e8c2a863432ba71c29243fca14930fca8759416ca152916c782b4ae1c760e30ab28a55ac1c70a490ff28524c3f2a09650ab2887baeec717e50ff28524c163a163104869f68c29724d630feb9318c3f8a2b8f061b92934cf314d63860087f94133a14932b318570c5fce5aa30e6182b0c3fba0ad30aea855942dda09bd117b85f043f3156638ff28267429260c230b218250c3fba0ad304f18579429663a1f13038787410614c63852485f94292609d10f98873cc10e60b4b0a95829d43f8a2b8f061b9293418c61de305699ae8c184614b304ba8787457ce1528b5d1c7a74133a17430a618c044d5061fdcbed1c300414921fe504ce8524c15721d43061185d0c5fce6aa3054a96a8c39720a790f3c82dd42aea17c10e54858cc2a9a0ad304f88530cd3315aa3903b82672d5471fe50a499f28c3fae3d9f056189bcaf9471fe504e887cc439e608730f4582e2c3e724f23047c820dc11ca1e650fca5428e3fca0c63100782bc4f86a0b15146b53c8e144a17e4bb91c79ac16d631c304b585dac127e16470fa38f492e6470b032f2198c8e18021493058e94d0c3a6e15d70f1b9c274638645ed19058f4147ae616470f238251c2a8e096b0eb585dac11d61feb046d8576c17b60c7b05a387b1c1876173b0f3d8741c158e0abb0abd85d6c2cea734304869270c13a21fd727e196f0c2eea0b750f608308c7b3e174117f382b0c79ee363aa7e1c3004133a0b390b9c87d642eb22ae2ade1c3004fb860c231ea78750c551e312f0ba05f70e292615c305618f67c15a637770b7688bda8b870801062487ecc3c1658b8a4e1c200418920a490ff28224c2926564304c89fd0c3e621cf3043987ecc3c160b4b0a6585eac14ea728305f682874183a1ec90529874a42b220b910b69854a4130217d70569878843a861de515158f44c50817f438bf28524c3c0a0a050beb87f5c3a8632931ecf8dddc184647bd0e7a5cd0eb5fa755ca9a1c7f94133a4943252182fa414222a331d1b82ce42e723a4b3ca1c7c4c2e2614fd1b495250ef1723d733e0a88fa43c463c0d38215790e127e0b3718e18ff3c73f55643a521874dc2bae1d312fc18d79439e54a43ba218581c120e176b0e7587a6c29d623e91fe78e92ae8873d733e0a88fa4e0861e6b1e06825ac78920c22b821cff3c62ae2a330b8d8db14c8295f838624829243fca1e9d04ce8224c292645ed18e18c82c7ae63d050b23825ac168e1ec70e98873cc10e61fb30f0582d2c2996152b053a9ca0c17da0a1d060e87b2414a61d290b69854a415a61de510298f44c2e861fdd0efa9aa0e107a16350bae5ca0e10020c0104ce82fd42bea1743061a878d4184635c904c08590c3e822d62ac41cff3c47d221faa441c200418920881064087444162217110f8882244159215a705b3858042a020949257e82c0c8a060a2d0e96822b43c5a086705e38299c6386320b1fe78feca8a0747fd0bd3874c439e60af30f79821cc14e615730a65854ac2f561d8b0615824ac45c6169d387e87a74133a08930a498219c15da16d30ee98574ceeb209270ea19d9f414ce0aad1f3c8c82c18463d050ba18591c3bea096b0b1a82d1c2eba0ad3041e8530c3fb967fd91719c3f28ffb17e50e8a85f94292617a70e9887814140a1cf3057987bcc124e1d270439829cc2ae61d430bd5830ac1256169d3b3e9c3f414ce0867057682ab47cf216d31f148f4141846164705619b6c2b5fb1e0d31c69853295fb17e50b13905f43a5a42fd84829f3f6f1fa17ab0435821cc3ce6164b0e959f1e4d1f978fd91719fdf43a6168fd8eda87d54fec970fd844985a74153a08ed179a5fdf62fca1e9d0fff873cc15e616f30f799a6e410e60a730f39855cc3eaa152b0f858762c29560a8b04a5824ac2eba7c790ada85a742cfa08ed041c8210c142a0a253bac8526282fb17e504339e9f4175a092505e35d9f62fda0a35054e8ef042be97a7d84ce99f742dfa16030ffe87f74180e0a070b038781c12d61d6b0bb5823ac2976167b0e63824ec3df609c70f4d829ec3e8e1fdb2fde5fef66f9e28c2afded3ef42f4d6fbd8ef182c4a9f7b17e50b3a932f4120a7bbca3dec5bb452ad7bbdb9de85eac10e61cf30e985cef645c676bd0ba18770c3d8645bd0b4e87db43eea175534dc874c28b7b17e50f4e828ac3c564d750439879cc2b3a088b05c582a2c12967d5d0eda5daf66f1e17e50ff28224c29260a9d0bf68307414ce0a53102985b4c15a61ee50fe28229a997b17e50f4e8224c115a1e2d05e38299c47d209050b98873cc15e616f30f79821cc14e61e730ab982e2c2996152b0e5585eac3b160a4b0615859ac1296092b1171960f4e27a15f504da85c74183a1cd50e9e824f414a60a1505e95c4f63d3a08930a4987ffc2c6a175d2a1e970f42dea1c9d05768574c3ba61c930b699dd6411860ad3049388304721608a6ae1ec2fd440a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x560caa75c78ac692d64eb8439879cc3c167494ac75c8b8cc92968eb9dc782c4a91d76ac5364c5c3ae10660ad2a875cc82c7a0960eb84d68c55a81d709ad1be78c55abed71fe504ce8524c163a1565307182b4c2b8614c30fee8243413322a2aa9b5c200411621f310ec8989e2bad71fe51f57925ac6df20b470a63825ac39d614bb0acd88aba92d71fe50b238251c12d6176b054d82aec455d6e6b8ff287c5447d23eaf1eb9599ae2e361c9b04b5873ac180e0b470ea38f492a4d73fcf0f3582dac29d6096b0bb5873ac2b0e3eceaa35ca8cc3f121e0918128d4947a49686b8600857043d820978a835c3004138215c105c48311412120a84a7d5c7f9415e2096521d599d2c180e160704b585dac2e3614bb0f4d8803a87570a4919058c2f47ae62cd505c45d6ae3fca3eaf33a58f4147ae6094711f48e1da93570c010bf287f943a5a08ad0f1691d2c3b020841063385f1c2cce622b05ec9ccacce960c0705038581c3c0e096b0eb585dac11d61eeb0b8d820ec29761647049d87d1c3fb6472b2b1582a5417d215111c358318c15e2164510db82a12ae571de3048487b128e571fe5058a87c5484167d732db95ccae2fca1fe519058f41473f630bd0b238251c2a8e096b0bb5823ac17b61e3b055d877ac2a220be92b1582c5470d60af1155982e24168a0a84ab15c5f943fca1f951de5968ae3bc609090f6282e242b0a0c84b115c789c1606320b1e828e7ecf82a30bd0b238791c128e096b0eb585dac17b61e3b0add85bec3ff60b0705a387b1c18760ac7055d96b2c9b961fe50ef1824243d8a70950642830e418c60af10aa282a5417114dcb8bf287f94133a14930a5382a142f8a1f2705788aacc969a624d054a830e413320ad305c487f742dc614c31e898773415f95acb8bf287f94162a1f1536658529c150a17c5155987c9ad9971fe504ce8524c3bc609090f7282e2415a60af105d183214138a14d90fee8290c184616330ec689e92ee9709bd0aea8d41ace97392304ce51d2ede1617370a9f82afca6965d4b0ec754d2e1606320b18e18f5ccb1055d4b8bf287f9417b216312f25828943f8a15af0fb78318c3bc6090932c582c4c3e2a16e52c455792e133a404b0b0187ff43fba0c0705038581c3c0e09071461825ac3ad6176b0475873ac2e361d9b0a5d87dec398e095b0eed8271c3d361cdb0fa385dec29d623e938b95012e64163d053e0a8f5cc2c8e1e4704a388fa412d61d6b0bb587fac11b615db063d82d1c3d8e0a5b0f3d8741c158e0abb0abd99f8acb171de3048494a2c2c8e1e4704a38751c68ae096b0eb585dac39d61e6b054d82f6c3c761d7b047d82aec393623e90f629d7cc1909528b84ce82c4c2e261fa30ffe87f74140e28c30eb58256c127627ef0ae25622e149216470ea3825ac39d60a9b0e4d854a411e20b88b785c2674e64662b30b0187ff43fba0c0705038581c3c0e090704b5875ac2ed608eb0e7585c6c3b360c5b0b6d820ec2976097b0fbd8321c2b0e08470b238731c12b61ddb049d822ec3df609c70f4d8736c3e8e1fdb0bbd853accf6677f3059b9502c17ad420b8ff28524c3dca1de3056982e8c1625540b8bf28ae3c3f8a0c6337de830dad0170b2b0bae5202e19160a8b0439879cc2de61f31045882b448b854ff3856885282efe71fe511f48a30cff7a71730e5c89fbcd5e60b153af9832149de67df38bf282894b6e643b304d75d7ce18020c6305788803c17121f0d0550879343b821740a8f9c5b8c3c3a0a09058982e242f1a1fcca779c5f942b1e200f064285c3c87665af38be287c3ad5e717e50ff287e54fae60c8526b990dccd1e6170f0be287c3c3bc6090904e2513ce3e6216d113f1563ce144a17b6b479c292429260b1d35b9854a411e20b8925598242413da1eed05f282d0c3e66090d0b1156dcea6e617e4b5b9c5f943fca16e529b9c7f14144a1f2ea1b9d674c2b1d7d73863182bc48e1a0b12a6b9c3004fa3a1741062c82a8414f20b890ea1823c4620d7173852487f94292646730fca8579413ca0ad30a94827b4cce708f12559519ce18020a490ff28524c162a3cf70ba0827043b820b89243987c343c9a0a4d0a8987f4c4bce0ad30a9482b0c77dd4873852487f9429265ae3050482424297215290aec85d94f6b20ad2b3d9c5f94131e1d37049f85c3447d231573ed99454cafc543b3848497832fb670c010ff28524c3f2a7ab3375985d04138215c105c48282412120be505428594c2dc60c450eb182c4add670c010f0487a842f9a082d0ef193e32f56717e50ff282b94e2a54ab386008a7dc3b5152b38af692432c5670801052485f943fca1493058e950cc180e0a070b038241cf172096b0eb585dac39d6171b0ecd85b6c29761ebb0b3d825ec2b0e08470b2387a1c3d360a7b0fa3853ac3e2617132e1985e7c131e1f770e9b824fc47d2325704f185b8c62ae3cd70eb18df3c3d5e08330be987f4c3f2a0c230482823942d86157904f2854a4121a1d29248699e543e9e0a010ec88a2dc11615c338bf28c82c18c669d30ac7550ceee4662d3049f8563c166e709d1bb98e7ec6f9e77d311f4826242d120a9b12578e2f2efa71fe5058e9c74c93a636f90b238791c12d61d6b0ebd823ec2ff61f0d2ce98318c15e209650ab2859343c9a1e750ef65674e2fca69d38512826ba93a761d30bf25c74e2fca7ed330e9cb76c3f8a176ebf69c2c746df216470f238251c12d61d6b0bb582a6c17360ac7055d855ec9b26090cb169c5f947ae64be311f49f054fa265f131e928591c3c8e09470ea38a8cc12d61d6b0bb5873ac6f9e08db05ed831ec3af616fb0b4387b1c2fd60b9b052d87b6c1876173b0f3d823ec3a0e0ac7055d855ec39361cb90b3a9194ca146098f0b869454cb8f271538fe282dbaa2a70a490ff28524c162a09650ab29838c2a520ad30504893928ca70a490ff28267429260b1d20499c274121a5e9326c982c54cf260c2317f39de4c54560ad30b6185bb42eca09e30bbe8a0bc2a521d510504873d4105a0b8d05c45de4e180215c10fcc59e4e133a) (ReplayFast.packedGroup 6 0x155b05ad85d6c12d6176b0475879ac1536168705c38551c54de221f06118744c73021ee30b615e89e3fca149337e3825ac3cd61d1b060385a1c54de0b3905ad85d6c2ed608eb05c38551c3a265e5b0f7182b4c6fe60ae511f78b75c17a217d10e845bf1e3fca099d0aad8561c2c8e0b390a9c8744c54de1cbd0f71855ac16d60c230491875ac2ed614b10eed87a1c39b616c30a5c9a4eab38f080106249351c150216810ad8876c4176215570a6b8780417ce1f0904058302c1416160b0439829cc3ce615730a9585eac10960a4b0f158552c45c60a9d0b4e92d1c11260b470fa38b76c12d6176b05568556c2c8e1607042b854e43fda15193a2d8294c3a2e1dd304e987a12968f1e9d2ebd9281c107a175d0e6a87ad42f7a1db4a6a3c20043d3a4d872ebd9281c948e7e4730a38315414aa09a717515851e870e488333235f91e2b5a258f183199ce42c1a4d9d3d4e5991eef0e096b2e36822dc2bae5446a523c5a643c8615390ead82d6c3ad6176b0e83855ec170e774aaa23c5f942fae1e0511919c11cd08f0b37055698c8ae08f1fe516d790e6ca6d61f310feb8234415ca23eebbc3c3004133a155b059c854e42b8209990e5e87af42d326c3b3a4350e1e2fca0ae7055b854548b814d87860087f94133a0b470ba387d1c9eb2096b0eb585dac3dd6155b0ac38591c12761e870bed8581c167215393a2d832142b8209112543c2a84138a0ac50af187b8c15ca1fdd0e5e8f1ca990f0bad33755d21e29260b1d278382ce416b6175b0bb5823ac2af60b870aa38744c3dc60ad30521898aa9e0f7b7b22839e41aae0f0c0105568c95c3bc631c30b238551c12d608eb05ed878ec2eb615390ae0826642e820c850550827128a0f0bad29355e41e3b2e1537051f9220cb8d97107851699bac3e261547047585d6c1672258f0456878b4116e0ab705e382f9c2e6e7322a503c2674e80e0b390aad85d6c12d608eb06038551c88b5740792c79101c12d65efaa203c300414921fe504ce8524c3cd60a9b05ed878ec180e0b07153787f742bc6484d0f238551c3ad608eb0bf582e6c158e175b0a9c857042e821ea1055082bf4793e09c50a6182c543e2a16e506428761415a641930a948726413da3832af7dc3004133a1493062d8556c12f615870b238731c2a721d130ae08578c3dc61fdd05698281c2c0e1e070483875ac2ed608eb0e758776c12761e870f4d8736c3fb614eb153785d0415425cbb0e4c929342972437b39bd5edee10021e9d052a8297c6b45737b858e824342d861e22a1bdc7f9415ca382eaebdc30043fca1493063182e8c3f460ad30f7187b945bde096b0f758316c2ab614bb0b2382ce42a72171312c785704175a0a593e3d85d041222284121a6872c49b621fb90fca5f1ee1802099d0f5082a842b8a093b0a9d875ac11d60a070b838bf9c67e1707b8bf287f94292673bb063182e8c115e0ad30f7187b945bde096b0b2385c4c175a1625051b5ceee14921fe504ce8524cf9760b390aad8756c16b6175b04b5875ac2ed608eb054d8301c2d0e0ac7055d82e1c2a8e5e5b0e898578c3dc61fdd05698290c6fe60ae516eb97e342a5238170f3482d9447dd7cbbb56d9a2eab9770a490ff28321414b20ac50aa182d942dca28570b195a2ee133a1493369d854e42ab61d5b05ad85d6c12d61d6b0bb5823ac3cd60c070e83855ec170e1547153787f743a261ee305698290cee956d3b8600826742b826bdb0e5e826643d7a1699249d5a4ee15ca15f8a49dc30043fca14930b1887fbcd876096b0f3582f6c3c7616870ba083214154209c5056287b8c162a0ae505698efcc832620b70ec35b0ee3fca149305f58246c2cf61f7b0b238731c3a261f130f718778c175a0ad30b769064c2eca09f10ea89493445ee1f0d053d85dac16f56bdb860087f94133a14930fee8301c140e1e070483825ac3ad608eb0e758316c2b0e16470e63824ec3d0e1fdb0a758744c2e821ee3055082b4ceeb60c85052c82b142a860ae51e395ab6e180214930af1921342c8e1e470aa3825ac3ad608eb0f3582f6c3c760b07056385d6c2a7215c10ba087a8415420afd04e28530c190a0ad33badd29343fdd575b8f4e824d42b6a0bbd046656d6e3d3a080d051a9aa94145608730a6582f2c2b5609f5338282332eab70c010aad8756c2eb6096b0eb5823ac3cd60c3b0aa385d043a261ef115075796e3fca099d0a4987c4ce8b61d130a9c87b8c2bc61d5b056987f743ad6156505218741c158e09bd0fc68bccae8b7099d06318266488b736f30e895e16e3d3a17ed051a82a7414561e2b0439879cc3d960bcb04a58818c3a1a799505de856d28f37269732ec5ee6e3f6616730439879cc1456150b0435963aa87371cf30f79821cc2ae61e0b0bd5824acc929659bae608f4142a8e08eb0bad9866c10c249aaa8cdc5bc43b51619b8b9c82ce4e97264b90bf2822b4106e17c5061b59a6e115a1d36a34dc26742ab616470b9c87c4c2e2616bd102458a6e2e121d2d0f1687cb4e936571aa64dc2c741219749b8ff285ecc660217bf0e5f87d1c5a16176b05b58ff3aa137526b304dd99aca8d60a95373557c6e120e28c3278dc73acee3714eb1fe755c6ef636093f29a1872faf63766eb0f1f96bf42fca73eb1fe7949ac13c21fe10f35855ac16d61f6b0a7585efc3c7e096b0eb585dac11d61ceb253c82fac2e361d9b059d852ec2cf61f7b0ac38211c398e093b0f4387a6c14f61f470fed8241c47d2167534f5829bc190a45eb0ff282424171208f12ea685b943f2a5feb0f628a9dc3fc608131e3957fae3fca099d0a4987e5454ee0c2305618730c15a61fdd0aea8e5dae7d717e514618e7ec2f7e293727e08e8dce9720b390537992e48bd717c504f75e7ae16c2166104c05a7ae3fca1493252682bc4401e0ad3058a87794c9325d4d0bba8da92add7526b357559baea4d6601ca375ca30c746e293719495abaeccd6546aa575cff3c5f321f46a975c2eb4c03962eb84d694d0a85d70aad384e8c70ce6856ceb8ec88c83a99d765150ff25d3ae3c1a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9770bfb8783cc11d4e8f8f0691ae2ed1f1e0b0bd58d25acd1f1e150bf251a3e3dee151f043f855fca7ed4a8f8ff28224c100a1f052a478314c15ee0a5f0fdf9d23eee2a1d8eaa47d123c46465c96a247c5f94c72e092504475a23ec11e1ea505f78547cb8d9608f860085f943fca099d0a4994fdc2fd20a190b0c824643cee1d770f7b827dc17ee460f04469f9dc178a16250412824943a4a16fd0fdb831dc2b6e150f0a9c85ecc2ab6175b04b5823ac3c760b470efd8551cbeae484d29ab85b128c1f08f7119187f94a01e16fd115193edc2b6e150f0552854e42f66155b0bad825ac11d60b470aa39203cf0b61cf6a407c524c155a33a8a807d55dc9f6e150f0bf282f142c4a0825049287edc591615b70631921341606154710c9854e2a7ef0c490bf287f9411265d770636859b43cda15670f2b82bdc14be1e5f0fdf875242e926aa50515858ac3c56092b0439829cc3ce615730fd982fcc29960bcb0a95853cc3b960a0b04a587cac3de67b770a9f82f7c178a1e150b1282094124a1d250ad787dbc3b1e177f063182c0c2f665afd313382d6411b21e2f3b2b94dac299d7b77a66b9ad14c09a63772bad9f1dc40c563779e499c91412e23aa2aebbd9edc123e165f2e365d5de9dca0b8eaabbc20043d3a77b73fdb876d42b6a1e73049a854d42ce61d2b34b25f9de100217e531ab854547dea79b70eda856d499ae08d50a958260410e61f210515900043e117c77840087a743ffe1cb50bde854d42ffa0981051e825c43e12174d04c65c1de2d3a0a9d0476853b4c3197fb78a85878ac10d66494a7dbc74942fc977b78b25993ac129567b7840087a74fb6e0c55052a857bc2abe1eb50b2591a5c12957db7b4db8725cb8d96db78a95874ac10e61e730515821ace1f979b78b398b604e52969b7862485f9411265c6d04d2876942d4e0a770ef78747c2a920b490b49854542fca1fe505e2878542c4a0825049287494115e166f04478267c2f660b0338eb87fbcb5fa5b37060f9899c18c648d7046c87f3cecae154f29b582bcc3de60a730ab9830ac12567b18ad9bd14dc1416160b0f39855cc2de61e2b0aa587cc4153a0ad104008260411aa5d04a29bd5f5cabae4937349bc21cc8e094937840087dcc17e60b4b0a65854ac14ea48373a1b85bcc3de61e730ab9824ac153a423704c087fc411aa1f4d0f5a508de10021e9d0f9087484f6ae2062ba1bc20043e621d2104c087fc411aa0a350f5a520de10021f0904b8826043d3a1e350f5a87d542eba1fbd27f955f5e2c961e4b04a5821cc14e61e7305f9853cc2de61e2b0f9882a749bae6cd70f845375e10021d21128b5575e10024cd70eda854ac11aa0873367c82602e3af1fb30439823cc39e6170b0ac58592c10560a2b045585a74153a0aed0f98822c43dea1fff0f5a9e4543eaa1791044c9ecd2d9af09711e495335e10021e9d0eda856d411aa1f5504c0874d42eb948d78b3782d64c4cd50d78f0691632c1af1e0d31c691e32feaf14d90fee57d5e29260b1d0f718778c15a6086d0bd187c4af6af1dbd1b1056d5e7d4a0a9cb5abda93418014b578ac7853dc9dc953578bd199e62c6af080b0505821cc3ce617ab0f1588b8ca00155578f058742c10e60b730515829ac45c60a9cb8abc7f94292615e504fc82b4c14860c22b72bc556c70260b5abb2bc7f943cca1c993aad85ce4962e1ef10aa2820ec1476096b0bb58236c13b61cb93e8e5315e18020a490a498318ce9724a4d056985b8cf72e77970f7885bc42e8215290f5082a843c3a0c2cbbcbc55142c8a70d92ce382a12f72f1fe5054a82c54bed54b978ff28799439320a78b1cbc8a8c2fca7b170e8a91702db2f17e50abb82d7c2d1e09053b8a5165e3a9a0aad1f3c91d343e2609230b238250c12d67e978a4985bec168e395705695da5e3c8e34b30aa259a5e146a284ca34bc21cc3ce61e0b0bd5953aa952f14f7051a8818aa52f17610f3082602852f0c490e649220ab92f08010f4e8315414aa15ef16115925e3fca0b03055290baab12f155b059c5a25e10020a57057b8297cd54a0a2b0bb08798470f56f178a7082f1a9e2f14e105f35dc5e29c20a36ab8bc7f9413ca1fd111f75ec5e3b1e0a8f0b0b900b2962f498106005cc5e2ab214f8a98bc7b5cb8da1eb6a18bdb45c168e5c4d0fa35b45e14921fe50a499179c3c223fcf04f087f843cd6156b05b587dac12d61d6b0bb5823ac17d61d9b062d8556c2976097b0fbd8561c398e093b0f4387a6c3fb6177b0a9c88fa49fce0b15057287b942dca0ad30a94827b411e21da93ff385d44949a37f3052c5ff9e163a434d0aa8824329fcf1fe50fca9af9cc7ce28410fdc82d949b616be7852487f9412ca27c138a658f9e133a0c85052c82b142d7a1ebd0f448242419123e2aa2f3c30043fca099d059c8556c3ab60b5b0bad825ac3ad6176b0475879ac15361d7b060382bac173608fb055d855ec170e149b11f489e2c3b5a16ad0f869239c3f2a7d673f3387f741332159910f98b75a91cf0c01052487f9429260b1d058a87b942dca0ad30a94827b411e27e0d0ed4858242e821e510fe0825342fa6090d2dc65f59e3fca099d0fca9f99c3fba456724a68b75a8acf0c010524830242c120a890a9485d04135217d50b105f99e14921fe50a499e99c5bae2def060485f8c73dd7a678ff28524c2aca0965056985f8ca2b16267860087f94133a1613264395c9cd74e707b05a385d1c3e8e096b0eb585dac2ab615870b23824ec3d0e0b6b0bed8581c167215390ae09d16c2e820c8525435ae9e189217e50ff287a74112658a72ebd9c41c940e59c7041e9291c2cda1e6d0f338295c15ee0a5f0fdf825fcd54a14cf0515878ac12561e050439879cc2ae61fb305e5854ac12961ef30bae94dac3e62575b0f1782344157e0ae511f797304155a570704b591a6ab14f0c4904498b76c145a0aad2ce3859b43cda096d04bf8264cb6b60abeab93d4c9c168e1f4704b585dac2ab60b6b153782ce2a64f099d2ebd9281c3eba75273f2390bacf44d75278b4c8790c2a72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90f2ec782a94160640ff0aeb583fe990e1f76a07fdab141162527f2500878acc5d61e73254b59dfe100217e50ff287a742c261eb338ac8af0ca73e4fbf0ff483064181e5d8f0aeb8729416ee6ac5045882644e4fe1fe50ea19d9fc2f6e1c990f32959fc12f2798d23c65d9fe3c4a17e4ab3fc7f9439321e6524f8825ac3cd60a9b25e45c9fe3b6e527f86249ab14fe321f3105c88dd7c189208930f058742caaae087305b9821a42b160a2b053585a74183a0a5312598574c13714fbf840087a741126513f05e290cfc3a460b2305ce82a4cfc7e09cf299f85bf4eb7e6dbf8f989b3ac116175bf8400830042fca1fe50fff873cc15e61ef30439829cc2ae61e0b0f4587c2c3b1614ab049585a74153a0c15050a87494184a1e2505f682adc2dde473f04c087d043b22084321d7876e43a5214ed045c822fc2af24317046c85d04ba9a156b0f7485b9418121d6b040d8216c18621f68a39fc2004140208990fff8210cbe2a6794a99fd2564907e0912a19fd8134f73e49590eda9b3e42de61ef30439879cc2ae615ab05d5824ace87e0a9ca89fc7a7418ba159d386f5f8fe3d3a089305e29c0fc2dfa49590eda873cc2de61ef30439879cc2ae615ab05d5824ac153a743f0e9182c8c1225743f8bf287a741126175d2abb874f4bf3e0912a41fcbbe41755703f8f4e8224c93be1d230b919f77c3e6208b10568820042fca09810a6085644118261df04c6959542b9621d721d75f77e2fca1cf30f79821cc2ae61e0b049585a743c4a53290a7690eba93bf17e530269575cc3bf1e25398c5077e3fca1cb30aca85ecc6602715915e182d1c3e8e096b0bb587bac2ab60b6b0b0391e34a73e1e9d3eaf831742cba159d386f94c5c7f9e17393a5c89ab4c9726f9eb86fc5f943d3a08930f7e925642b6a55d7057985bcc3de60a7d0539879cc2ae609ab05d5824ac1226169d04e98febafabf0c010bf287a74133a765f1fe794c5c8b820ab70aeb85d74f73e083d0f1087f74122215c10a9c85364184a0c36bb2fc20042fca1e9d044985ce4e97226ad325c8f29cdf3e579f058085d74c09a49590eda9b3e4aaee16f30f79874f410e61e730ab9856ac1756092b048982a74bf3f153310495be7e2fca4f9f84f785f1414dd579f8bf29ee7c184a0876bdcfc20043d3a09810bae9813481c9539f8a95896bc3a55439f8ff287a7411261fff0f2e85574150616830f418260c2b061f6705ab82fdc2e3e0b5f063f823fc39fe1d9d042e9763c845e08b73b9782f64394a536f344f8cc04168e1f4704b585dac2ab60b6b0b038ff3c8f1a329327e19e27e159e48af04975a27e10020c492f7793fbc39e60af30b7987bcc10e60a730f39855cc3f661e0b0a658762c125609810fa087f7c5c9e17e50ff2874a489de0acf3c378584c3d66169d054e853b417da0b3f2f0f91e347d5e1e650f1282ebabc3f77890b4287f94cd2e1ebf0b5691bacbe363fcf04f0879ac2ad60b6b21a69753412d61d6b0bb587ba414120beb059d852ec2cf61f7b0ac38211c1036085b053d87d1c3ed216752ff5830c29fdf0c490bf287ffc3e6208b122f7859242b220b910f948a25c8b864a01044e821cc3d66164b0b9585ff43dea15b4a2f7c31246ebe17e50f058542c10e61e730b39906bc3d664704af77c20042fca0a01357787acc441e16f30f39878d440c56aefb8ac8af0ce1de0acf2477821cc3c1614cb3c7782bcc14e61d8b2537913be506617e4bc77c3124116264af1e11523be39e6220eb877c2ae49ede1e0b0439873cc14564a01045853dbe441e1cf3057987bcc10e60a730ab98532c1496092b3d3754dbe100217e50ff2823943e2a08953357976bc39e60af30b7987bcc10e60a730f39855cc3c16088b05c58532c1496094b04959b1bc1302726f0f599e9be2d3a4a6f0a7697e5294df2e4f06245c9be2dfe20630581854d43d7e09ad2b755b1be100217e505009debce0de1eb33c37c5bfc40c60b0331759c092e0df17e50b4e90ebc29da0b3f061285bfc16064c86bbd7c7f9429de1559057285de4125d5baf8bf287ffc2dfa17fd0b0987894ea5143af86249e5043d915daf862485f943e6208b128d78782c10e60a2b20d787acc2d3a1f292382546be100261afa20a8c83a835f08010fff8592c2e5617fd0eda9b3e47e3d66af8bf287ffc3f66167316d7821cc3ce61eb30e798592c1456172b0a8587cc4116217fd2b52592be10021f310458853443b220980a457c5f948c2a536b0e7982bcc10e60a732e2c8762c5065772f852485f943fca178f0482998342dfa64a533a585ecc2d4a16070bb587a6c4646715915e1925642b6a1cf30579821cc14e61d8b050a87f14144a14ef05d79e8bc7d5e16e50572854a4125e1d292e2c5e8be3fca4a2f0f3282b3a945f08013b5c878d41301622fa30a9c5e2845f08010ff287a7411261fff040287654172a1e9531e7825742aba16830f418560c3f260853047f87c143a0a17050bc7824bc159e4615208a94dac13021cf30e68821cc8d1963cf8ff287ffc8b9e17e90f3b875dc101e1f053b8a856da8b9f1fe533a787c143a0a17052f678224c18a60af7052f9d23abd9f0c490bf28224c859e09a50ad28769414ee15ef0aa485a4c111e44f90a8a9c3e2859f74cf3e67c20043d3a0c55052a9a9d2e99f17e536cb8545410021e9d37a787fa4103209b7213a85bf4819f0839064588f0c15156f4fbb8a8743c161e6ac5227959d3e2fca1fe50fff857fc39ce08d70ffb8227c293e1f5f046f859fc3cfe14ff0e5b9dc54109e15050582874bc3d9e461529b588c8c39e616f30f7990e6c578608730f39855cc2b7e152b05d5824ac2d3a0a9d0fb68e5fc17da1f3f0b5696e3c3bfe1e253026830943f5e1db50ada82bbc15e21755061a824241712171b0f8d825ac3ad616fb047d830b42a9a0b6305518244ab71f738f3ec792e3e63863fceb9c7c26743c720a030a818de2afb1f09ad35755763e3ffe170922c78227c3ebe167f2e365163e951e468f28c7971b43abe1cdf34475463e3d4a0b1f054f9823afd1f) (ReplayFast.packedGroup 6 0x64a50bf2bcc846f4a0bff0bbf8243de5827f4cead0c5f943b1e088f0bc78313c2c9e0a8f04db87acc3e5acc80f4d0c3004133aaea10fee8798c2a8a16450ae082e64397a1f3d054285d0429720c2321bd87a8449cdaea184ce8524c3b060b83046e8320c184596a184ce8524c3ffe1e09048497534150a60b90622859142f321d990f4c8598c582e9ca10ec182e0c29fe1cdd06118588c1906160d041f672862fca099d0a4987f7429720ad35250873842c9e0c250f87692863d3a08930606b8c8429863d130ee68dadd81421d5d05ae8764c1726179305738535d9a420c4ee050e3c843b1e1627044785e3c2c2e164f058787cb5be018f218bf2a2c85ce42c7210a9287b5bce4317e50a928579b8e43fb2121eabac83f6430a5f0aaf87b7c3e5ab000f590c224d66421f93558062c862fcaf3218a928267b6643c9213fa687cb42efde3218fff827fc29ce1f570ffb8227c3ebe167f047fb2484109dcd218bf287ffd924209ff05ff8530c7a261eb305f687b343b9a36b7052682cbc3eda09d11639724863ffe08b53fa687cb551821dfec890c3004171208490f04bb88412d61eeb041d946342a21ee218600879ac17b617410ee0941ac1876163b0eb5873ac3c8e0afb0589857343c99da218ff287c5447d2496b054d87a6c12d6176b041d85f6dd781e22186008296c3db61e79053c85f0418b1dc21864295cab38430b8904789343412d61eeb0b23bff03684317e50ff2aeb0411ce17570f7f852dc2e7e09bf041f85ecc2d4a8dc104b587bac2e361d9b041d8591d8f820a95058ab1b05ff830c0104848778c4f160b890589873c42f1a15110f5085a84105a15c531a6827eb8f8317e559e087a6c2ed617db7d60baf0615e20c630589859143bc60a84d9e0c3004149223e91ac9bb7043c120a090644854442a521ec112db7b70617120af17a2096dcb1b831e6b054d82f6c47d286c105788318dbd82f1c10b2282a1412121de305c482c4c39361ceb0ea37c70614920c3b051d875ac2ed61f1b0bcd8d64c1712b381166a77b06149217e50ff2825942a520a0905c48726c39d61d4705898778d8d831fc50e7761b062fcafac1851285ebb75831fe5796085f9c3d6e17c70bd982f14de15f2c1860087f9505821e410ef385ecd858316a524d560b0618020a490ff2aa3042f6616a5378587ec410e20b8106208315c3f2eb8c10bc48544509831eeb4c60adc037183171b3335a630612d60c0733a56a306149217e50ff2878fc13ae1cbf0bdfac104f8f20bc575a085a542f2a3301168582d1c3e8e14c704b585dac39d6171b0ecd82dac2b36b3810a9482824495e0af10512829bbd6830c01062485f943fca099d0a49830543f8a0a2504f7829bc12120af11257a59041536169b0f4d825ac3ad6176b0b8d820ec398e081b04ad824ec16d6160705c485e24949a1f15054a87ba415a61fe30ae285a842e8208311d1d87d043d8215c133ca855142c921e63240587f743afa0ad926759fa343b9d96418600829243fca149311f482e242e361f1b044d825ac3ad6176b0fcd856ec2df61ec7056382aec949a0ad30f7287f8c3f2a3c9f04b2854a43c3a3c851e89abe03e8830c01052487f9411e21cf10a9485b943f2a14bb055d825ac2ed61e6b16eb8226c2e8216a116c96c1061002152b0e9582cac10e61e7305b9873cc2a161d734fc0d86bc3e61ef81927282b4b5f0315a10f9a830b31f030c010ff285a542f2a3301168582d1c3e8e24af04b585dac3c12171b041d82dac2fb6506b0ba07ce0612120b88d9c0c7bb4cce5d3818606971b327030c0104cebfa042e720b39191ea560412d61e6b0f2d93f0cc97217410eec8288439fa1fb4cac0c7f942e361f7b05fd8212447d215e90f7487a6cba9a176b05bd8c1cb13030af17f409d2e43cd60b6b04b585dac2e361e9b67407fa062ab6175b04b5823ac1536149b6740c8fa410918e818b038830c7495b6818aad82d6c2eb6096b0bb5823ac180e0b4705c38551c7ad22dcf06116aa063fca38cf304d62a062c96094b5940c21cc3ce61e2b744078a0645de15b50f1a9ee7b05032bc316d7b4c037903152b154b874ab39033ef53cdb9b6dc99adcc81a9cf8af0c5b5ed800da40c537d6101d48184499c1dc1456087354408724d0102081d1891762063fca15952dac7a206101a768ed440c224c2f567f990bb18294b61030a0d3e67742063fca149312f3857b4cf31c08186068833b010308ed0b518c88c2939df018606923ab3e031fe50a528318ce13a1f130e4a9da5b6e031eeb5380877ab2e031ca736228223b4e03096b04758301c2a8e3d04dd80c7f943a0a170555807ac077c020c48d580c7a74112616830f418560cf13dd301f68087a9c152e09770bf785a7c3d3ee6017f009dc54191ded01ea80858352a0276ff0b0782b7dc201d501f280a54062a4676fef280f14042c1e76fee280c3004133ad10104aa8257c15be6ac53f8cad8041322174f0ea190e63a20308b53b7fb84063dce0ad77f009f034189dfe0185eca88037c031cf30f79821cc2ae61e0b049585a74673e0a9cdb00db6fc1001d601cc0090e6c127de601f1008287c10026ac53f8c8207c3e620991056887b44130228970ec885a743a9e1f6d2760788073002374ed100c7f94fffeb0016a0085654a5fef4014600b60042d3e677ec600c59dccefdf4018b7b875fdb001d401fc00bc0042dee1d7f3b7f710063a7e0bad384e7e0062cee169f3b7f76006a27e433ecc00c73cc3de608730ab9824aca001f001b7ffb4003600314df3e67740063d3a67ff05ae99dfcd3fe45c1055b5fffe3d3a095d21cf5bffe3d3a57ff0eae9077aafff7ccf20ef59ffe10021e9d3b7f87fa4183253ff33bf973faa7ff527f05bb876dc2c1a4a792f608561c170e096b0bb58301c16b66598acffdf3fc3fc969ff8f4e8224cedfe0b230b9182ffcc5d61dbf3cca85fb4496176ff84009ab14fe321f31056887b44130245c30ac89a4daa5ff1fe5055287294a62d7cff84d69426ab9ff08010ff287a743fd20c190607824042cba))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc504df82bc418c61cef4be8c24243bc653b9058971f462fcaa3d1058bb6d44b3cac1e10f1699d2c3f2e1fc5062b8301c18c61f170ef19a3ab47a317e50ff2b2744b3cac1e10f16a7d843f8a1d950e4a87f0d0ba21f2706338599c294e96e10578bce030ba3a0914b70b324415e20c633e1aa44842eddc9d18bf287f94b3cac1e14fb087f143a0a1fc30be7858bc179e0b273e1a77b463fca0ba70acb85fbc12be0aaf2cf2828b43a5ad590cb68ef5442c6208b57d6885fbdbb21fad185248524d25a2156d05b6829fc3b5e7f4d60f0a6a44145a8fe0c968c7f942926ccd10a69854bc3a0a7f4d0506b0784145aacd18f16ad08399a30c0151a8b5d443ffa160333a58301c140e16070f03825ac3ad6176b047587bac2e360c5b041d8256c12761e9b0feda2445fea20b810620a8143fea31fe563a887f9447d27f4d0506b0785cf221e2d0e829bc2baea389110ff2b6d45d6a2c751859387414fe9abb518506926abb6a31fe57b4882c5bd6a31fe571a882f3c3a0a7f4d0506b07843c5a62b2f1a8e4a44fe99a35185248524c174a1fa55aa86f546149214930abcba544174a1fa50bf7bd5463e3eb5518a579fd3583c20a2d050f82bc418c6388b0b2299d2c7d2e083af4a8c26742926da510aee8234c11ce17af0b18b05443a06d0e0e0a8c5f943fca7f4d0506b0784145a1e2d0b9f826fc15e20c630fe2873bc12121de30589ad0843a8e1d950e75bcf83b4a30a4904ce8524df3221d030ffe8580dbb221fdd06038281c2c0e1e0704b5875ac2ed608eb0f7585c6c18b6083b0fbd8256c12761e9b0fedb21442ada0b6d0ed79fd3583c20a2d0e9f82bc418c6164ce428c30042c622323602882e04188289115028c544461e5c051d770830043fca97910ec087c9c10b27f4d0506b078493560c670e4abf6432f2323e973c8c5f943fca7f4d0506b07843c5a6f0b0fe285c54392ab3910f97b7084135db391ca709ad5c4fdefd9105b7824fc3bc62ff2fec8c2bc418c61544eec8c7f94174e159704af82abcfe9ac1e10516b56463c5a1f9f59f08317c152a1d956d107e64618020a490b1888c8d3d22d6910aa0878a43b0208414488822d4fe9a1e2d60f08599c18ce601d5b80854433d230a490ff2828a4162e89117b48eef84152aade0eb48eea4412be0aaf4488bea4583c2b3e0fd48e0a443fc9ba91f948876bd35237f4d0516b778355231de3048496dd43f99f291d0489ade4fe3292918ff2828b52dc2ec914148c7c54152a1d950f74857a51bc1ec91f848874b599230c010bf287f94141a1e2d24d587f14127e171505b78778c12127d8f15679c254171277230b509f963e1230c0118e19007415e2d6e14f80682463fcaf7113fa682834145a1e2d0e9696dcc935609af438887abbee2317ad6d70b0d84181aaae104d7858b5edc187118eca85c543bc609093335a7083d6230a490ff282a6c3f3615290b7292633a6231fff04ef87dfc3bce0a6f0eff8567c3dfe09d70bffaa443da230c49052487f9413220b910f6482ea42a521f7104b2b42043b51851184008734413020b193b5c875e41071a911845abc44512230a2d3fa67c4462fca1fe50a8a83054142a1fc504f7858c4fe9a0a0d0f16874b42f7e1cbf048482bc51f0224af530882a543b2aba60d308c7f941712171b0f8d825ac3ad60c070f6382b1d05821d050b9791854a6d61cf30f79821cc2ae61e0b049587f94292617150e8285cbcc45e46153c77873cc15e616f30439829cc3ce60b4b0a65854ac3b160a8b3e3c878fc14ea4a4d056982744d7461fe31e4f852cc2cb20bed041c85ae45265dfe1994587f933fc31fe50fff8203c2f66150ec7f0d9d2c3a7e0c07063182bc5cfc3096b0fbd859338fc36b570aa261f86fae60b153af96ef8618020a490ea082d043f6208714b7082e23e7c31c9b05c46cf861802099d04aa82d543f0214dd294687e7bfbc30c630578a4483bbc3cee13fa6874b43a7dade1a466b07843f2d8de18524826742926152924b5bfb847d5e159b0b8987c4dd2c21ceb04318531c79ae0ad30571a87843fba0c5f0fcf858b4fe99a1e1847bb07863a5a7f4cc0f0c30241589fee18ff2855942f46496b11e77bb862c1a4a78d770c28b4fe31cee1857897d331dc31de348707db87ac022daf29b575b862b8231f6cb70c5c6c3936096b0e758301c168e1d472c1c76b863fcaaa810ecab2d8355c3c3610f5772b8618020a490ff285e54b31a0b470fa38531c12d6176b0e7585c6c16d6159b1ec9b238359c31ceb0a758f64b19c348d919657d386133a0c03048187f7329c30c0105248301c2c0e090704b585dac39d6171b0f4d853ad91c31f89042487dc429e23dece870c5eb5dec190e1f2b095cabc1c314930f89820cc3eca1d6304788979c14999f61e16087f93dec31fe504ce8524c3b060b830bab87bfc2f6616a504118561c170e096b0bb5879ac15363d9311f49666396c338cf3ec762d863fca14930484bf583a6c323e918abbb58414261712e1b0c7f942f6675d8feb0ce42c17120ad305b2bd103dac30a490ff285c947edd8d6186068a713eac33d051efb9203baac326bb0a49655862d8ae561961785c4b4ac31fe50f9285c4cf7b21f12dcb0c22b4fe99d96184569a6db32c30a0d20167a5863fca0c630a5287c4b12c31f950ff28524c2a8a0c450b3199e641509c161998082d1c3e8e096b0bb58556c2c0e74b8d730c5f94111e090536227d98618020a490f04828242e8215290f7687944a335fa618fff830fb74c31fe5047487c5417d21ee90af488fa47d5e0a9b0b4d87a6c1336159b04b5875ac2ed608eb0e7585c6c2db6083b0fbd87c1c2b0e1cc7040d8776c3df61e8704e382dac2fb60adb0a63a5a842f1208611ec98ff3c181a17e57030972643dade061860085f9429261fff63d082414582e0a050fc78213c2c9e0b0f264c929343a860ad3343582b0c739dc7a18ffface85ab42bda171d0827fc3fee089f047f877fc3e5a7f4cd9d0c5f942bce15250b1378e86133ae9a10e6eb5685bb42bda18af7bec83bb43) (ReplayFast.packedGroup 6 0x95d042985e3c15c25c6cda24da23cdcbae809040085d843cc20ae104db82a3c1301d8498ff282a955091e849ddc4aa1261002d7890ae38305c392e099705abba024a52ecb70e024c312439920aa724416fe26100209670b2b85bdc123e165f063f971b5d0125296ebc4eee241892fb890e6482a9cde2e4882fdc4c5384d11dbb898400831242b621db104648555c9e2ef3898f848202c141608730f3985eac3c5667fcc1c4c31243fca858904d887d2411921dc70a4b8595c17ce16a50e96bba25cb13161752c4cd0bc39c27c0cc2c4c7f95231216a54638878dc3a5a15d705e3822dc146eb189f404a60249dc99189e60482f6503121d2d5744606263a2215c705538259c178eee89a935af4235d1390896e44a8a257512c689754485bdc123e165f41f871a26184e16a70ed3a0fc375130c170e4b8265d07e1ea89c944aca24a4d61ea505f7a0fc365131e376944c28dd07e192898b3b949ac2bada2898fb382d5c2e3e0c7f2935822dbb913a7096844a3c257112165f063fa0fc3e91308010bf29ab151502bc817ef8afbc43a2a91f111716e227d1121f670b8fb3c23d113960941f86a2262fca1e0505028753c7402082ee844e0224149190898524821854e12bf094044c30a41452ed08df84e3c256e121f670b8f831fd9e13bd09045b63c262d4e091f4b846dc27d01296096c0465c263d4abd09051b69c26184e0c170b3b85bdd7a1215d6ed84c2d6c128e26ad708485ce3961320cf1a4b82acc3f560c6b0539855cc399617cb05558232d4211bd09db4089ab50a121738f684c5f9c61e6b6810b8d8726c4d5a173904b5873ac180e1d4770846142618028e8170848591c3a8e096b0e75879ac15361c9b11f482125a6e21f88f084de50c1339a109862487a743ffe0a350bf68227414ea26931106857d42f5215d10566821f411859609840087f943d3a0c55052a859543caa1da704cb82fbc2cbe17010f1b8d7b4b3fe22e3042f85eac3f563f8d0439829cc3e2a0a950ae585f2c92d6348ce604f20243a5ad4091a88a5023a8131ce10b136502748121ce104476902708121ce10bc761027d012d8090e70826dbb01379eb0400660268a9a0800f404c59ccfdca79b6e404c74b5401209670b7b8247c2cbe0c7f3abb680263d3a08934a78b5fc42aba1e830ac18214c16ce1f6705ab85c7cee5e08b6ebf8e1fc43d4a0aa70b3ba33c4191d87f1840083125a7e208810e8882c442e221f110448873242b8ea0f0e9f8eb98587e209b714079983387e38cf141f8f27c5fbe308010bf287a7579028a813562828d42fda1eb50ada87d5411aa175d0ede8fedc13020ad10f9885fd43a2a14cb1a288833b93e317e55e40a2a04d58a15155f78647c63e620a6b056882dcc13021d0b220a6fbc610020c490f4e9e6dc419e9c810515858ac3c5608730539879cc3c160b4b0a6587b2c3b960a751a89a0bc4396a16350f1a85d7413020a3d3d4a826343a6215711baf60bc610021e9d0f5a8818c11aa1dbd04c082b446c418cf18bf282414fe99b4f1bfdb96434aaed94f1840085f943d3a0c55052a859543caa09a70ed38265c2bde0bef0aaf85c043c6e0a8f1af687454cc19a0f18b008540412924afcffb8c287d9461bf71d7b882cdc2f8e1637324b6bdc63fca0be90508829243fca14931cfd82e942f4a1ea70f0f87e5474967795055d66dc62fda0a352bad8818b96e308ad2ec762dc63d3217590ba06cdc651868980e9b8c768471d993718b9c82ce546e309993fab70dc629260bb50edd85eec3f76096b0bb5823ac168e0b870aa390ce36ae34d4d0edd82eec2f761fbb043d825ac3ad6176b0475873ac3a360a9b0f2d878ec148e0b470a8d8296c18760abb05c38526c2a8e1f5b0f1189ab42e720a594b3885eb447d20849042288f3b2ce31493793882b4c3a661f331c7585c4c3a261ead05c287e143d8a38170e847c9c614921fe50a498594c2aca17a3242687c4c3d5a15ad050987d14298a624d335c87e5318e31fe50b5282a9417add47194eb8271328e30bd97d58a11c532c21636c238c7ffd50e2ffb10ff285ecd72c21eb6d438e21c532c21eb6c438c2f15a0e299610f9b741c7c0e299610bf3781c63ffe89113fa6afec5ff6322a30e5b6fec7df62afb15cb0852dbdf6399610b5b6bec76f621d2d334db3ac51d61b7b1cbd8a65843bad97b18bf287f94292608b50e9699a6c115a0a0d0f1685f1c126e0b37119191d2deac217150e4a874142c8e1e470feb825ac3ad6461529b58301c168e1ec70563873cc15e616f30f79821cc14e61e730ab982d2c2a5617ab0bb98762c185614ab0545824acf8f20c15050aa14442a6e0a7520c982b4cd74620530e4e899cc77a66794e758c8a8c3bad8eb18bf282494126e674b0f168301cb0b2096b0b239502bf5630c0104ce85c249e46dfe14a588286412321fb70a87a7f8545620bad50f068ac62fca1fc53fa6a87843c5a0af106318b22c3c8a2cb30589632c63fca8ee1058a85c54b8f194b18ff28267429261fff6988b5cc43e4608a30ba987d4c13ce16d70aff831bc2f667f4d0bf2828b43a5a1e2d0589852fc177e1fc50b238751c15e21eef04b5873ac12125db8eb98c30043fca1fff4d188739c11ae149f046f879fc29fe1faf471885a54172a17952cc682d1c3e8e14c704b585dac39d61eeb0b8d8766c1076097b05b585f6c2b36ce31549893564fe9ac1e10516878b43e7e15bf05788d64ca0d6409905c46a4c63ffe0b1d0ffab78c42a1a7f4d60f0828b43c5a1f3f0adf82bc5ecc20b88ef18c7ffc9dca40eb0f16856fb9c6317ad6570638c62fca1fff3fa6b0784145a1e2d0f9f856fc15e20c630fe2a5f4415dd9a318ff285ecd1462e230e518c28b53ec18a318ec882e442fca0a0d060a99e53c46396d10ffa822d4149214936f68b30c590620ba50fd2bd54398630a490a49855b416da0a7f0ed7967943a5a0a2d0e9f82bc418c6cee10b2699d2c7d2e1f7ae418c58c4464608b15018828b4175a09ad6b00680c62fcac7d1047385d5c2f5e41e560f0878b42e7e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9f0e6f855fc39fe1d2d5e8c82035c191bd198ff2a33c4149e0b0305528744c141a16470ea3b2dc412d61ceb0b5b879ac15361c9b1fe788fa4c1d6fdf105df6a466189217e50449b8ba42dfa0b0333a58281c3c0e1d6b047587bec2ef6ec190b648729c112e1c97053b857bc123e1d1f0e4f855242d26088f0b86874b439c209050506b2dc4146e17e50a8a87f14e1f2166f2aeb8252c3ce61e2b054e82fb42fda161f04d6a7fa3d8331e9d0449abfa43aba0b5d05c982b9c29ae0ad70ebf8313c2e1a1d2d0e70828342fca0905119192564ce321ef3758082adc2ae61dbf0495826b43f8a0a9d0b7782fb53fd31de3048487f335fd308010624acfa4150216810a648555c2c2e1d2d0e708283446466db7347ea6fa62c96094b0439879cc2f561e2b387e6cfa610020c495af48220419020b110b8882b2416ce16010b13874b42fca0905050687384f9f9b5e98449a67a43f26178f0e96b17a62c6217e504828283439c27ffeccf4c5f957dd21d15120785f943a5a91e9048282a3b23d317e50482826ddfdd20a0d4e407fba6141ae0c8df74f5ba4151e1d8f04dbabba63a5acee98506ba0251f92d8092aeb75ba63a5a86e90406b06a34dd30a0d4cb098f3b0dd308010f4eacba5a5d21fe9040c8738410720c8b594082a2b65d31ce1584074ba639c2c1e0c974c20349dc9e2e98ff2bf5a4100a1d950f4a85c143e0a1d050624874b5c9d2c4e90fa48585c141a1ce13306793a6111e1ce14b80713a7b1d20ae706278283576d1d8e9840083125fed20881064082c442e220b670b008589c141a1ce10b9888c8cfef9ff69cfb487efc141ac1a8cfb4c7a75aed2095d0aae85e3c141a1ce1558075da6141ae80947e4beda5b6d2351157e47eda6136ebb698e709b9d3b6d3eb696c049173bd6d3efa92a476ada618da09670b2b85bdc123e165f063f875fc399e0b8f41b4c738528e1fd69d5a4828b504d20c6d04b38595c2dee091f0b2f831fc3afeb96904d685afd8ad3080d7404b6025fbe1b9698f9b820357f1199699d00ac9a47402155b0ead82d6c12d61d6b0bb582a6c18f60b4705cd87b6c13761e7b055d855ed1cd223e96334639a63fca1493058e82d9415a60ac319a3824338cd30a490ff28524c163a1f950af28279415a615290aa194acc1219b2698aad82d6c12d6176b06038a64b84d39f810400609a6141ab8690f5282a9c292e167705f78547c2e3e169f7404b602596e2163704d68787de912dfa90bf26e1a62fcaafa904d88571c182e1c9704cb8795c16ae0ad77404b602596e217e704d68315de912dfa9b73a8745569e1efa9a94b820035f53bba90e888771c184e16a70ed38559c3ece1ee763d4fa0252352980946786eea6112696a949d4ab6a410a615570bc7873842fca0905373a64ea610020c490ff287c0415920ae76a0490a5c2d4aaa4905e36b6a78352a5a90b4b857bc29be0a8f47e4873855f91a5a98624be6a41192e588fcd4ea6a414ee09b70e708a03cdce9a9a9f0d4ac6a439c2ae6146786c6a6111ee80948d4f6025e911e1a9844985e4d6c91c1a9852b82bdc14be097f35528763c14561e2b0439879cc3f66152b04a5aa5232d530c490ff28224c17b20aa56c64967fdb9521e6d0f338295c15ee0a5f355282afc14561e2b0439879cc3f660bcb04a5b602536e1dca98f4e8224d9e521d5d059185c8c3b26179305738535c18ba1e930edf831243ffe17ed051a9e654179617cb0fe5821cc14e61e7305158242c2e960acb0b558227414ea14ed1106857d43d9215d1046173ca63d3a08936e64b4ca412ba155d0f418260c16ce085d0f5f85fb4146a09f50e6582b2c14e61e730639b602440c5d32986248224da05209a50ed28729c14ee15ef0aa485a4c2b26161f0bf6828d42fca1fff0ff7b08a5dc52164b04a5821cc3ce61fb305a58532c395616f30f15829d413ea0a9d0afa85d0c3a2a09d15b008230c2a9e15bd19a38c0dc7f9dee29840085f943d6a15b50faa82355645209810568b68a479261f310a7987454b6adda298e7985bcc10e61e7305a58532c14ea82f0d914c7a743ae63fb705b9876f4d015c2298bf287a743ffe08616c0487ecc18e616731fdb821cc14e61e730ba18562c145608ab0e6587d2c668e0a9d053a8553c3a2a15f50f18876e43d72153d0421740a610020c490bf2b7f242e220891053385454ecf9dfc9f404acf256f91efc991719fedb5f93080153e487a731f93164b150b8fbd36f9308010f4ea2a050f92a7c9862a829543d6987c98f4ebd2242cba14f7051a85fb440c655570f39878ad4791b3c98430b0f243b3e0b776c0468f27961217e4e1e4c20043d3a0b6172e48315414aaedc98bce829743ffe8a810b5a85ff42e56b2810f9579726100217e50f4e87ffdb0121fe9060c87e742cba14f7051a85fb4d58ad6c90439823cc2b160a2b0455b0204113a0ab30b59858543a2a14ed13498210c3da209b91c4b75b2611261fff05a58532c395617ab7440829d445c6162b3b3e827d414e609310f18827442e8608c30ec5852ac668e1c930edb8210c2b71dcc98400831243b6217b104648555c10ae0a350bf685334179617cb0439829cc14561fab33fe76327b692a0c977a49bc5c9e2e14e10f1b8575c116e0a377064fa025b011a0c98f4e8224c3aba179305738535dac920ab6f7a4f5d243c6e15d705e382f9c116ed288eba4c20041892bb490ad8876c41192155779c46ed26852e5d76eda4c799c14ae097f4ca46ad2618921fe50449a252418da0a6d0b368799c2ace0a570f2b82bdc2a3e0a5f0fdf825fc3a5a080d044e828ac3c5608730f3987ecc2a56094b54a48763c154aee894ca4c5cdcd12e688ed4a4dad1530124cd6c4a4c30343fca1e9d0449a59243aba1793057387b9c29ae0ad70b4f875fc3a5ad649055b85a95dd12b649d2c48313bac9314e12e36659263fca83890b8485cb57f12ea494d2482a95d0919a4991518585bd493d8495524c2004189217e56e248220419020b110b888732416ce16010b1382b8485f9dc49da2487a741126) (ReplayFast.packedGroup 6 0xcaf9060f8223c2c3eeaf9ffe0baf04b6e5caf9f17c8263c2f3e1f77059fbeac43e9de2f98bf28b074d6aefd9106429f7cc2b1e170f2b9596bcb59f31e37045b8575c17ae0a3757d885f5b29f308610e708263c51860bd6c27cc7f9576b2ffb90430a03e43b2a1e950f828293c171e0c8f0f138785c131e14e15b8c82f5b01f31fe50a49bdde42ea614bf052782c0c154a14e17f1c7dde63fcadb7904d88525c2cae17970b0b82c0c154a52eb278b76de726f2ed7906368259c2dee091f0b2f831fc3afedd78c9bcc7a94154e167705f78547c2e3e169f6ebcc20353af326976c047b5e7b2f20b0333a58e12c40961e270b0385dac3d3614e1463882f5c175a23e9160e765e63fcace7968bc82a9522f215c704cb8795dbcf1d1798ec7ab9e322f31fe50552a79e4a5d6179f0433854fdbcf30a0d413c679e75cf2080d6da46b9e6181ac678e73cc7f943dce0ad7045f8313c154a4c870a7082adb8cf31fe5583ca29e43a2215c704338589c154a4c87378b629e764f214e146386c9e704f2088f0bc78785c131e52eb743c609e770f21709623cab1e4a5d60c67663c6b1e7f6b21f96e63cd83fc990e59ff059f824fcf736d808f23cc79cd48f3086b77e4711e62d4e1c9726438307b70f37717743c85384116de87984008538416c216610aeb8da5b60f308010f4e8315414aa09a70af78557ddb91ffb98ff2b6ee4134e1da70b4b8265c17de165f0a6f8737c2f3e0a8f058182a943e0a4c8705069a23c3c6ddbb98400831242fca1fe54d5c826c42b621db10464853243b8e14970b2b8555c29ae1cd70bcb8585c16060aa50f8282834990e0be70f848202c141608730f3985eac3c5622e3054eb6ae42fda085705568f9e46416f5611eb99c274ee4616470f238251c2a8e096b0eb585dac11d60bdb0b7d82d1c3d8e0c3b0e8382b1c1576157b0bad8765c98ae16250e8b76ae6b5fa1d96cd5cc7f941126ecb90a9182e4c2f261ee7056b85a7c3afe08bf062782c0c154a1f0505069321c870decb98ff2ba2e5c1721ea50b538725c123e0a9f060f8223c16060aa50f8282834990ecb71051b7a2e63fca15c704b385b9c2c4e0aa50f82828358091e0b98b188283596e2422f4638bf3654e721d3704c7854fc3f2e0c67050f852fc709659ff59ec824fb4e7317e5689c8293c2f1e0c8f0f138785c3b1e0bd705d6ba4e43ffa674b06038281c2c0e1e0704838a30c12d61d6b0bb5823ac39d6171b0ecd852ec3ef61cc704ad8776c138e1e9b0e6d87d1c2ef614eb11f49c5cde271e9398bf2acf6496ae404b789cc2c3c140adf00e89cc2c0dfc72c6390ab38795c2a3e8758ff1cc267429261f23045187d4c13ce16d70b5b8744c175a16471579825ac3cd63fcee31cc30041492f239581c858a4108217c705d6988ad67b21666f91cc300414921fe50a4987ec410e20a7106148305c16ae17e705d682e5d45b2091759ec8750c18ae3e291f3c8f41571820c230b238791c1712096b0eb582a542df60b4705639064ddf01b039d01ca00e42e3e4c87045b680e62cee60ff0aeb600e727b2b7d94fec9321c2a6d9fd9858e858dc175a3fcf384e8af3c3cd5b7d9d16ca2f642c6e1d4f05d68ff3c3a861e6b0a75825ac39d615870b238241c72f18bd9a6439a11d67b317e50a8a9e16b27b317e57cec82eb4155a0b370a9bb37642fae1e055bac88c8ca73dcdd98bf28cd1c2e866ac53c2d85fb4146a1d152aab8fedd84d1f9d9b84eac76553b2081f300e854db53b3e75978ec98075c5b1f1d9d16c8753b63b30a4904ce8524c180e0a070483825ac3ad61ceb0aad8591c3d0e14eb135685c4dd2c214fd616cacb64174a17a50fd2821943f920b530a57858dc664e16c35e408e8056eb21d4ed96ccf8a4be361d43716cc5f5d45b3bc815bac70b66103e765d1f147f36629260c6d0eb38255c2dee0c7f05bf8754c3a7e0b8f0f9b82c0d88020bad058eaf20501b23fcf0f35853ac12d61ceb04bd8561c2c8e09070486880e56eb20c230ea18733b01b3099d058ea9d64121ab7590e678cd1c4acee759193385c4b6eb317e50f0288c8d0501e75990538cd1b4eb3097b3be6855eb0eb34c876da47ed66175ad088ddacc224c17b2f3590fc98214c16ce155762f47cd67bcb21ea50e5385a9c112e1c97048f8727c153e0c1f0e7085f943fca0a0d5730b2dc4ce960a3721178301c2c0e1e07048385a94175a096b0bb5823ac39d628c30b8d820ec29761f7b0b2387a6c3fb6177b0a7588fa5c1320a25045777967ccb20c6d04b38595c2dee165f0ebfa4ba53012080d134b7996610021e9d492c87fa410321fc70ff382bdc39c217e5050682415f6d216fd0a8a9033b24b30c0d762c82a9c292e0bef0a8f85a7db8b392e9134ba6023d8b39f19662c6b167ee32601ce62cc31242fca1fe562cc820143b2a1c950f4a85c143a0a1ce14fcc87d243b8e1cd70bcb88a8cf81a0be70b0199d2c175a0c07160e825ac18b6083b35abbf645a5319f99d7cc8269d6331af998bf2b4e642a460ae70f73822fcf81a160333a588a8c180e0a25055b825ac10de0bad160e8316c10760c630578b1f83a7330801062485f951e320b110b8887c443a4e09270e98873cc15e60873053982e2c3b160c15050a82de42fb21eb8e2ccc5f94120a1ce1404ca2665a33215230b738735d1e31899984d385a5d63330a5f5a4074666189217e50ff2b8a643e9217973e0688a8cce960be706038581c3c0e09070b5282eb412d6176b0475873ac5186171b041d852ec3ef616470f4d87f6c2ef614eb11f4b8265a5330a250e8b64a668416658af14cc5f943fcaa0990573822fcdbaa674b06038581c3c0e090704b585dac11d61ceb0b8d820ec29761f7b0b2387a6c3fb6177b0a7588a8c156e16a505d688fa4583ae099484cc289410dde099c3f087f9341338f1905e290a5b01331d110ee38769c3dce8f18cf8cc26c42b8e0997056ba3c6639c28cf0fb8cca30cce95b71985d6895ec583a674af38cc26742926088d548c8548c3e4608a30ba987d4c2dce09e70e6b85b5c141e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaff046e873743ca6155379d287a54292a0aa50b52852943f1e14b745d287fd42c461d870eb5b88842d9e16055b9262e96116ad5a4f9d2c5f943fca95a50e8182c0c3f1e0a0d6ad2858c51e321ce10482828b43a5a1e2d4b9285b3c2e0ab420ead2c2b8596e195a5e4d2828b5334a14b705d6826b42e7ec56904df66696181a08b554d2c538596e1c9a58ff2b0a94296e81a5040285c143e0a16cf5b9287e3b034b0c230ac38761c170e096b0eb585dac3cd60c4705ad85eec128e1f134d5282184181acb710bf28898c124a1f8ecd52e2a94115a14e105069163b154b083f0b0689f4c10ea1d632f9c88a8c3f1dc2a58b84ae29473f6173f52528308c2b0e0b8704b585dac3cd60a9b05238226c128ed360d252c7f94100a1f05697487e3b714b1fe50430ac294100a17050f8285b3d2e4a1f8ed852c5f941846158704b5879ac7b2637cf1fe787e3c141a8f190482874b559a1cf25845aa6c931e4b1739708482ce36e4b08e14b9275c9618123b24cb92c2ae528e1e7258aad8fa5cdcadc7258ae58772c10e60a730b159da3b364b0c01052487f942926e719427c828b5b10a8e855b1287ec410e20a710614828a42dae0b810620857243f2e1e2d04568315c2fce16a55c60ad91461e60b890b1882a55098215110581943ac8bda56d90b238791c128e096b0eb585dac2df608fb0563855ec99364193056989394184609750eba829336c4b1fe5461282a942d4af2456612ab095384a1d4d6e12a2895944a5fcd791272896115a16b6c512c22b43e6df2258b18822b42e6e08b70aeb828dc2fca09050506873856841dc258456a31c3384b1e2d045682cdb584b08ad05e373096115a1e36c612c29242926cec5049487a94174a17a50fd282194154e1ea70b3b82fbc2a3e171f0b4f87a7c3f920b53050f878b4115a1e1f0b1bb3f142fca1ce1064782c0c71168ee11fa373f162fca9ec5064782c0d7ee20a0d29668aacc71163fcf79e28781551121d4f0aad8959c12d60c071e827cf16664e174366e2826747a0adb093c168551c2ed61f5d04758261c2eb64fc30b61737161002099d06038281c12d61d6b062d8556c2c8e1e87135685ce4479e1f7d0fd18a19c14b21d4f0fa0bfb1410e61fb305a58532c13020a7538a27fb1639e67d9505c8822c33d8b17e504828289546a1cec58bf2826742926acc50a9187c8c11461ca30ba98279c2afe14bf0589878b4115a16470f2382efc2d6e096b0eb58d15c3cd60c3b1fe78293c120ae5f976628289418ddecc5e86287f93598b0a490bf28524d068a156d0eb682db43ace1d3f0f16822b42d7e1f3777a282e3dc18a674b0503875ac3df69fe96062743163cca0af10b22783162fcaaa916062c7f1411dd80c58600821243f121cf10f0485d03de8b0b035548823bca59a3fcf79a283004180e0a0704b5875ac2ab61f7b0f7d85ce44d5a8b450ba085e84716d8b45b4e683003e68b17e51e828551c11d6175b3a5c85f143b5d8345c0a2bc5152a8a0c4f0b138223c2f1e098f045682f5d58b208615da8655161606ee89334dbc9146386709d0ffa878b4115a0bc7045b82cdc146e659af8a2c300410820c670f16822b42cce622b0be36051617b28e450e8885a9c3ece1ee705068738493558e45d922bc915f489b64585a387d1c12d6176b0b238581cce96f560fd22c78b4115a0bc70b9b822dc146e0a0d0e709bc2be48b08ad055b6c9163fcaac45045f878b42c6280450edfae3049e46086f7ef082c549f55ac458f16a01142c621ce172c2ae305208a5e4b67c28b05d708aa28572746e1163d3a08935822825742aba1f9305b3828355601b0458506b01253ec19045843382cfc183e0a0d7fb8601163fca1f15054a8fabcce966e6b2eb5824fb9f0b0a490ff28524df30a5e4b0b0199d2c180e0a070b038781c120e28c304b5875ac2ed608eb0e758316c2db6083b0a5d87dec2c8e1efb0f4d8736c3e8e1fdb0bbd853adc1321cb926b982d943acad5858569947cc2a51e5858b0f8299c3d7e0a0d4fb07e616e13a1ff56024ab98493561ebf5c60bd584641616470f238251c7ae6096b0eb585dac17b61e3b05a3830ec157650a345b096dcb1d0b1fe504d88771c292e16570e6b85e5c3c5a08ad042b82f9c2d4a534b5c608585d650a16312f25b8a13650b1fe50f8a82a54eb55e285b3faa8a16ce960c070b038781c120e28c304b585dac11d61ceb041d852ec3ef616470f4d87d1c3fb6177b0a75a4a65c1325b72ec42c5f943fca08050eca85c54392a1e950b8287c143a0a08854b82826c43b8e14970b2b8735c2f2e16170f16822b410ae0be75c60bf785a53197058bf2b4c142a461ee7056b85a7c3afe08bf0627878b4115a1dbf055bae305fbc29098e982c5f95200a950506368559c3cae151f0abf854fc3b1e1e2d045682afc2e6eb8c17ef0828942b5d95058400831242fca1e2d0456aada5c9d2c80572fcad8143a220b110b8887c44154e08670b1382f1c14ce09270e70ae3042a62fde1057985c9c14e60c650e8c8762c3d71b6058bf2ac814191e1e2704c78563c17aef5615c608591dfbc2096b0b8782f6c190a8ee12d796c8162fca1ce176fcb601559f2ac056a028309c3eee14f75c60bf784b1e5ac05840087a7414aa16550ed3a3583a80b94710fa78549c119eb8c17ef085f94144a094eec02c59dc17de16377d588753b900b15c7060b8265c16aeaff90f0b640163ffa160367fc8571c182e1c9704cb8795c16ae204b57fce0da4122dcff98f16822b556d293f90ab38547c2afe153f0ec785cdc157e674b5c608301c3c0e096b047587bac107616470fedbabe327f3e5f96efcaf7e5fbf21ce14efc7f7e62d4e99f8defcc789d33f1ddf98e88a67e33bf3f5f976fcc7a7412ba155d0506aec03ebf399f906138769d28e21526f2fcc5b9c141e0a9f0e6f873fc149e83690ae7667e6ce960c0705038781c12d61d6b047587bac2e360c5b041d8591c12761fdb477c82a9c10ce162705e3babe414cd8ef9e37c87a942cee0bef0b8f8323d06d21d4ee37ce53e559f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23e90af482a6c12d60beb0b6d8b41c16a20c78d91ac5f943fcaa2350f32a5753446b0a490ff28524c3f2a496b0a5d872ec1576ebd504b5875ac2ed60a9b0b7d82d1c3db615eb044d829e418f215110aa183145ab09e8358ff282c543e2a17e5501aa5753606b096b0eb582a6c3e369614d01ac318c15e2fd91041d830ec1476096b0eb585dac15361f3b05a387b1c3e361cbb0f2385b1c17125ae305899082c141216e305f27af5629760abb04b585dac1536089b4b0a74f563fca170505dba8f5639c2e554e1eac5f943fca99d566ea85c543e0ae5d50fe2856db9bab17e50a9c856ddb3aac5d54aeac28943f6de5d59645a558418edc5d58ff28318dd2c21e6535a67675753aa0bb6cceac556dcc2a175ad4eaf955410c2b1d504708775b63aba0151bcc9203c2c8e1d4704b5873ac15361c9b4b0a77b563bae9ed58456a3c63ddab1fe50fffaf45429ce1f570ffb87d7c11beed550f16856fd35aa0aa50b52bfec4109d9ad58fff858c5f9aadd555caaa95546596084f0430b955569aa1ecee16ac7f942a0a4fc2fe6ac7ffd96aa0bd9486a82185caaa1ecf6eaaae55569ab17e50ff287ffc144a1fc50fd782bbc18c61e650ef182c4c2c8e1d4704b5873ac15361c9b11f4bf78321ab1fe50fffa4d543f5e14a50631b75543fca099d0fffae55455e60b130e708278dcaaa4b0d0f6787cf43ccafd91041d830ec12d61d6b054d87c6c5b25cb558ff287ffc109e0aa552aaa755326ab17e50fff82f142c4a0a250e5ba9554109ddd558fffa7556115a1cb6f6aac7f943ffea9550e5b85a94101aa5556e2c8213bcaabec650bf269556be36f95525c78cb2bf2abdd9504ce6e55719c2f4e10483ab3845185a955ef2a820348f3589558fff87cfddcaa1cb70b96830342fcae80932ec87855e129be55f7d4b2dc3bcab08b50406b2dc3dcab1fe50fff85c242d4ad0957a2a87c54152a23e924b58fabc15361e9b0acd825ac2ed61ceb0aad82dac298eec553a8a856fc2c5a82551fe7a3c64109d82558bf287ffd1e4a084f0482b4ba3d8ab099d0fff874b51e32bd94fa2ac5f943ffe1d2d4bca856fd70aa1e155b4a85bf5db29b855843085f943ffe92e904278ff3c3cd60b6b0a758283412d6176b0e75ba0251f92a4790b2387d1c120e1e730e959335c2dfaa5612c1ca125415dd97958fffb8e5410c2fb9549748213bf72b099d1fe7879ac16d614eb04b585dac39d616470fa38241dbb2a3d24f1cac26743ffe7d8f418aab6557b2b084f6ecac280c2a061fdcf6caf36555b2b080d58c473656133a1fff04278280c2a061d2d0fee8301c2c0e0907418a825ac2ed61ceb0adf85c6c3d3614eb0fc4bb58417e20aef040687a751f92a4790f3987f2c3a560a35474a85ad411c64a94c74ac5fb4146a0accdb4ac7ffd952a171b0a4d8726c12d608eb0e758301c2eb61d476974ac253552be809444a72a561092d2950fc47ca57301223235a7874a5618020a490bf287ffda5d2084f6c4aa7c5415def89504b5879ac1536e4950ba0820242a521f71424a792562fca1fff0a78a12562f8a1faefc4ac556c2c8e8f24ec4ac3004180e36ed04b587684b12d88959c6bbc2564646e200d84ae3c94109dd0958ff2820143b2ab3150fff856fc2c5a0c0d7404bcc533e2bd7150b8d8726c12d61ceb05a38751d4ac1d71584ce87e25962a096b0aad8591c2e2623cf0af1873143fba16bd0e9c72c563cd60a9b76b07cc57b012a6e8d98ac2035c62a1d2d33a778c5610c27d8f0b7eabba3062b0c071c398c0937a2b0c010ff2826742f66c465042a825542aaa0b550ad382e9c3d2e15970abb877bc2fde1e5f04af82d7c2ebe0adf0b6f87e042c8214dd0b6e830353c2a08050b8287c142e9e168f0e70a5c933c2b17e50ff2b5f95f42a1d03058185a3dab4a9e64cb0acb4dc1491e61584b5823ac168e154724077e856173e160d77f28317d242a1f9f0556ac855534a0936d90ac7f942d4ae214c90ac74b58f51e2159f3ca80542fca1fe5440a8591c3c8e09470ea3825ac3ad6176b0e7582a6c17b61e3b0b7d82d1c3d8e0b9b056382aec39364d93058a9454cb4569014c40ac5f942e26e9610ef1a4056155e17c50ab7680563fca1f15054a88fa492d6159b183b9203bdfcb1e2d523ca3c643ce616736c04beb93afcb1fe551b285a3c16060aa55072aaf94145abb6505d6a46a43f3dabe5d272858c575ca96e50ea6b47943a5a1f9f1f3c91d34124666c105cf87f948b2e094306319fa5c12d60c5b0aad82cec29761f7b04238591c14b217132407854e43bc617470eb58256c3bb209f9707087e53a3cbdee5740482e7c3f3ea2d91f3c85d3c3a860922ef72fd2243f3e3e79049185f94d58a66c10ba7878156c0196e5862f878b548f21e730b39beb97e912b3d8dd72c2185b0121fb30b39821cc3ce60a2b0a85821ac45c6c2e5062f878b4ff6dc2e58ea68d25c3a5a1f9f1bcc8f9e48e9a480f04918591c3c8e096b0eb59fa5c11f63c0ed272c7f9429261f15054a88fa492d60a9b0acd85c4c3e26096b0e758561c298e0923269c8788b41cb09374fb2b0dc596e208ad6fb2c9a5ddf519f658516aed95f6ca15ad0fcfa3f2558ca17e532ec88c8c3c2a539f6a8082e7bf6cbefa93edb6ed963f6616737404821cc3ce61f9f05158542c10d60aad11719925418bda3658ff2a8595baca16a51151824dbbacb17e50ff288a8c126ee165062f826b552ca1f15054a88fa492d6159b04828738583c21ceb0fcf8531c901da9658bf28241439c2c1e14b9287e7db4ca174ef0b2c78b51e31a1658e81af9942e120ae16cb06f9962fca1fe54f32c24dc2d4a1ce1478c8241583c20a2d0f16a5c943f3e0c5f0ba7b6994152ada217532769962fcaaa657532c2894155daa658ff28318c3cca0af10f2687dec11f60afb04b5875ac39d60bdb0e5d8791c2c767d72f632c58152e49ac658b08935356ae21dbb0bdd825ac2ed60a9b110f8b50388cb17e50ff2826742926cf2504ee82a0c3b060b830bc18234c29a6176704738755c2eae1df7058f8757c10fe) (ReplayFast.packedGroup 6 0xbfb4f0a6efed42c260b77648685f953c9a1e1533bf679362fca1fe50430b60242ce6e8090f398577c3c4a0c253fdb85abc3ade1ddf73ba85ab56be99a4d8bf28224c3b2692f50f59b4935989a0a3ee926da184156d924db347a09344d2ed809557a60936d0c215d6fe26eb7d57a2a0bff111787addbeca458ee626c5f943fca17090e52ba435f21a23230f0aa2133889b604d6c2661137790226974540b8a03b09bbc81134ba2a05b012e280e426c5ab4be35884d8bf287a741126b90d6246aae3416ba1d23059185c8d25ea161333bf8218416c2d8090fd9821cc13e615cb0ed58244c3c4a0c250b7e82ad410de16ef2f2ca8a34117dab8d840083004149217e50ff287a74163af28d0ff4830655bea1db746008584c10c2e18d23c68301c140e16070483825ac3ad6176b0e7585c6c2ab615fb049d87a6c29d623e90f12830942f6e08774a70b9dd5391a1facf0c6c5f94142a1e25061285edc10eea28d50ba87ddc2ab61d5b05ad8833c12d61d6b0bb5828ac2c560a9b05a382e6c15760873053988fa43c161d8b768887ae3e51b828d5e8a8773dda1a9d79516c68a3672defc8d6afa60a373af2677efe46c5ab51301bc8d846c95c5c6fe59c8d84849f83429e21f710ba0854a411b216e540f0824e4130a3eaee246c750dfa1a17e50f4e8224ccefe086105b0bdc3416ba1d23059185c8c173a0c5d6c0487ecc10e609f30ae585cac3b5609130f1296ebc156a5e58fb86f9c34acfe9d79798685f93ce1b17e523c68301c2c0e096b0bb58556c2db61cdb134bb6025661af30d8f1285edb661b1fe50e4c92e5c3cca09390e5c873e47d5dfd0dd6faaf45417fec50d7686c5bf48f1acee90e5f97c6c2d5a17bf2abb9fedcf0b2d808e286e75e4a73e8280fc86d835ce9d5b90d8516b64363e5abd157e7a7a4363fca17b36486ccc04168e1f4704b585dac2ab60b6b0b038ff3c8f1a74b9059c85ce4c97217e527cfb38362fca1e25061287cbb6c1b17e50ff287a7411261e5d0aae85a0c3d0609830ac1b8bd43d661f2d62f485e3c3e0aaff50f0ab5033241b14e122c7788363fca14930f3582dac12d6176b0ac387d1c18460ac30e6182b4cade20b6524f87503618921fe53fff82185b01214e10fd9831cc2ce608b70439829cc3ce61ca50ac5828ac3996150b0b4e99a5c6c9e1ebf0f64913bc29da0acf457a82cfb5feb1fe50f069835cb5fa08950b4a856542f2a3301120fb62043e8e14c7045b9163c2ed61ceb043082dac2b364e8ed9fac5c0c3c2234b72f8daa3d4746e9874c1faef4542b3dfdf5de8a87b5b7beb1fff70fa777d6100209210bf87b7d77a2a1eded6fac7ffc2fd21ff75e8a8243b6beb0a95543a757d76dea170370ba797d62e36149b04b5823ac180e175b623a767d62fca1fe50e5285ab4526e3a37146191e34e9721e250b93787d63cee089f5e8a8267b03eb0c010fff82505c0ea1ce6cf7ac7ffc3e7e0bad4a7ab21d495d6598cdb7ac7f95ceead3750bca87c54152a3eaf23c67ebd62fca1e250612822bda6ea166ed57ad077ccefdcaf5b026b8a0315eb16ad4e7a91bab65eb0bad643a74bd77a2a177ec97aef45417fde2f5de8a85bfb45eb17e50fff828943f5dfcf58e9698a6c397e9cf5af8d91e33d9ebe5350fbf6b3d613ee1e7f467aef4543efdf4f58ff2af4543e0a164eca7afbb5512a9e4f5f3f085beb49eb1545046c9e66309eb1f7b581a823eb71eb099d0b9c82ce413322636d47ac7f9521ea179520ec9e7647d2e2592c87ace92c42e61dbb0fdd825ac11d61e6b0a4da03133eeb0c0106038241c12d61ceb0aad853ac16728b710b9c79dd615e2bb7523c6b4dd42d5a9e74ddbac29243fca149306038581d2cea096b0bb58598c6eddd3758600829243fca0b1d1cb7b11d46b16155b0ead82d6c2eb6096b0eb585dac11d61e6b054d82f6c168e0c3b055d877ed82c223e976b087eb415e215890604858242a52174104b287a6512c1e1758ed6acdc342eb0c01059c85ce5acea08d90f4c8a0033ceb94e16b3a8556c2eb6096b04758526d9629d675c9b8826732ceb0c0105248301c2c0e090704b585dac39d6171b041d87a6c29d615890604858242a5217410f4c8a3bb44eb0c01052487f9472de358b0ac487dc429e2c4750aad825ac3cd60a9b0ba0854a411b216e528ac711d6133a26ad51b885ce370eb16071061a0c5330eb3f370e78a4e0350eb0af15d30721d63fca1fff0eff85a944196eed4c83aef4543dfde075de8a8779b40eb8f190506ad08300eb1f2d478c7fed77a2a17fedfdaef4543c7ddfb58ff285794f6b1efb5e7da8de953fc1cfb59bd28543dbdaa1fe50b52a4ba55b2a080d4c04823dc2ce6e4796c5a76ed63ffe14e75e8a8579b576b16137a5aa1ad5836a0c0104ce8524d0a6a17e9050c85864104e08170f3b875dc3dee0bf70b0787b75b16a1d4d48da856dc2a72155b05ad85d6c12d6176b04758291c168e0b870aa3b55843c4617130e998284b236bd73504069ee6de529c1b58bf2a14d42fd20827040b879dc3aee1ef705fb8583c11ee16e96b5ac2835242996b58f16874b439eef935047b61ad6180217e504ce85ba57a2a17e9050c858643c32091904138289c102e0a170f3b875dc3dee0bf70b0785e0414821e2d0e96873dddc6a08f6fa5ac5f943feae0b54c5a85ba57a2a1dd7425ac5cb42a5a08f76c5ae94d439ed98b58bf285ba57a2a0827040b8583c3baedd350a709fa3bc16b97350bf2b94d42fca17e904138205c3cee1d770f7b82fdc2c1e1cf70b74bbf93ae6b09150bf265cd61802099d0ea6ad4d50a6a0a190b0c82464144e9d350bf2856dc2a72155b0bad825ac11d60b470aa385c4c79ae2c8b0be287edbba6b160d0bbb674d62fca0a250fe287edd19620c76fa9ac30355529b535860085f943a82e5358b74af4534a6b0aad7c9aa14d65b7abd14fc9ac30042fca099d0bf4828642c321e19048c8209c144e0817050b879dc3aee1ef705fb8583c2f020a410b74bb8d63fcac3d50e8182c0c2b6ea3d505dba7b543baee835591a82a5417d2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x849d8506ba025bb99b89d8e4b879dc3bde0b1f054faf7d42c261fef0bf282f143a4a1525051bb9c74111d809dde8a8275bfe3b080d61a66fc76133a0bdd7fda67c77923aa28cf78ec2835f839af1d8406ab7339e3b0bd97ae6af0743b2db71d8ff2872954c3ae71d8600829242fca099d0a4987894184a08af0b37b2475cbeaa1751cb78556c16b6096b0bb5879ac1536168705a382e1d82c223e976b08878c2c1afaf504849f83544ea14f10fb885b3410261fe30ba0854a5d6221fdd056987f446fe5c91d8600829243fca0b1d0b8191e34180e16070483825ac2ed61ceb0b8d8556c297615fb0f4d87d1c29d623e976b08cc05ceeacbecd30ec2004189217e575e682c442e221e150b98873cc3de608730ab985eac12560a9d387e85fb410ced9f505337f07610c28bacde0ec200418921fe50fff82a042d0209b10fa482324299214970b2b8555c3aae1f570e6b878043a021e4941a6bdbb410c24f170e52af7b42e06478d06038581c120e096b0bb5873ac2e36155b0a5d857ec3d361f470a7588fa466020c01052485f943fca0b1d0f12830943a2e171773baa538597db1fad04849f83429e21f710ba0854a411b216e5049c85e143f29bded8600829242fca099d0a4987894184a1d170b8bb97d472dea1750aad82d6c12d6176b0f3582a6c2d0e0b4705c3b058447d221e30b06b4dd41212a2753f068204c3fc614f10fb887f74861a0ad30ba0854a4acfebc8cfb76c5f952dda1d2505f365bb63fca1ca54e7685bf42e06478d0b038241c2ed61ceb0f4d853ac47d23fcf0bf287a743c4a0c250e8b85c5dceea179736dba6fa4f6f19cedc8b6822d558da17e56bb689ab42ab61d5b05ad825ac3ad6176b054d8236c2bb60c0705a382b1c1576157b05c388fa46602e725543685f943fca149347b6852e5bf6a0ad30f12830943a2edfcd0b8b63db732d28e692d518cd1baedb16595cb6aedb534da15174fba82d659c19bb6dcdb6a69b42a2d9b6d860087f94133a14930bacb0b55769a1f590ba08556c3ab60b5b198087f7417aa096b0eb585dac2b321643054d8741c15760b8704de8308c47d2715705619c3ac3f29b96d8f35853ac12d61ceb0aad8241d34da151705acae3d59c19916d8bf28ff3c3cd6156b05b5853ac12d61d6b0bb5873ac2ab615870eed8736c3e8e09071980ab1b5d8da16594d368545c16b20c250b8b669b62fca0a0504e887cc439e616f30f79821cc3ce6157305c58252c125615b5054e85bd4182a14f8f636e61b42a71ac6d8bf2981342bfa152b36db821cc11e61cf306258592c14561cd5054e9a1043d69986d8bf2adeb550db15170502827443e621cf30b7987bcc10e61e730ab98222c1716094b0495856d445de0a9d0b7a83054184a7316dbd6c5f94133a149365d6852e5bf6a0ad304a18308c39861fdd04cc878943a2dcbad8ea1b8833175b1fe5044987ffddb5a152305c985e4c15ce1ee7056b82bfc13fe1f0575e67b6b63ffed2ad0f1c87cb5535a1ca70b538725c163e089f054f85c0c8f1a090765b8873acee360a36d4d6c7ffcf6f6d1ad0a7387fdd4a59d1ad8b81bfab43a220c270ab387d9d3b99fead8bf2b5ab42b8e17670b7391e34120e1ceb0a758ff3c795dd6ade3568305c3cae0b574ee671ab7b55a0a0f0abf873fd3b99daadc556821fc8f1adb49278d8241b155bebcd0541877dda799d2ade65687e9c172e82ad0b1faf2b3055b1fe50f82be983795b1fef0bd3be984107e0bdf75e6732b7e95a1f2d62567d2b63d4a0aa70b3b82fbc2a3e171f5ee6712b610020c490bf287f943ffef52d0e8882c442e2208910e6482b242b8e096705b385d9c29ce16e70f82874c439e61ef30439855cc2f56092b05e2874943c4a0bc70b93827843fc23fcf0f35855ac16d614eb04b5875ac2ed61ceb0b8d8766c297615870e6387a6c3e8e090711f48cc0443c670fd3b3e8219c14ce16ad34f57d4b63ffe852d0ffb8227c3ebea52d8b3f823fd3b99852d8ff287c150f9a812d3dbdabf3415ee1fbf3552828ac3c5608730f3987ecc2a56094b657a604b6189217e50ff282674112614930ad2876942d4e1c97048f82a7da69acb71051b872947f9e1e6b0ab582dac29d6096b0eb585dac39d6155b0a5d8561c12761e9b0fa38241c47d2330152168590c12861fdd056987894184a08af0b37853643dca6be70fca690b62fca0c230ba1aa0b42a9ee20d0fe7828153f99a82d8bf28524c3c0a9fcd0fe782b0c15a617e50ff287894184a08af0b37b7f362aca31eecfe6c2744cc2a08f8d7e6dededaf9a1f6705ab873fdd799d7cdf3e68309d3b99e7cdcee68305c141eebccc3e6c2a0c3bee0b1f0eaf821fd3b99ebcdc9e6859dc17de171f0b4faf73507e9d3cd8f96a7733279bf5cd0b7b8597c18fe1d7f467aaf7363e5aadcceee6f602599019dcdde40981350899adcdde40b11339b9b604d6c049335beb9b08010f4eb133418aa0a550b2a879542abe14df052ebb7d4116ae9cd8ff2b93342e121ca50bf287acc3e5acecd776685bf48f1a16b547e49dedc2f3ec84d042f7bb37559a8ecd0bcf73b3610c235a2c766f533410bea4793bdb879cd5f921ff30fe59e6542fda767d0fb1853343da2ddf4d566c5f947dead48157e485ad410be08610f0987894184a1caf04b7a85d41212e5f50aad825ac15367e0d0b38b1c941319d4cd8b568b42c4985e4cde612a48343c6dc4cdf1a6828b5e19a88cd5466bf1342c26222ed466c7f94394ad90cc466c5c0dfe99f0cdf17aa2534295a092d0596822dc3d7ef34d059f7fd363e5abd1573a687f94116afc4d0456878b43a5a1ca50e5f9d26ce7d5e74dc3a68898d269abfb4c3a6ff135989a1e3edda6c2d1c3e8e096b0bb58556c16d61607616a7cd363fca1ca559fa74d3644c6934d98e7bbb83c69b08b50b18b1533869b26975f2a60d363fca60d72d7e822542d2a15950bca8cc04483e1f470a6385dac39d60b6b0acd9435b8a9b17e54d26a2535d29afc4d0f59a4933d29b1fe50b8487295e299894ddb0687f7be29b17e56626b85343d66) (ReplayFast.packedGroup 6 0xc55052a859543caa09a70ed385a5c132e1d770af782fbc14be165f0aaf8757c3ebe14df0e6f82974116acdfd054787c14141a16e974e6737f62fca15254d9e7d7f62fca1fff4d9ea87f43d4a16a7044b879dc123e089f0a9287f94111e1f050bf285ba42fca9b3d0f59b0af5de3ab89cd0fec5f943ffed1dd4d9eaa5f413fe15ff0a738739c3eae08d704078527c2cfe1e7f047f853fc3e7ee5bd0e5b82f143c2a09150a92830943c4afa61042782bbc3f5e0af10bf287f94133a1fff4d9e8584c3d66c2bd045aa5df43b2a0b950b8a87255e62aa6e9050687ecc2ce608610439879cc14567fb70b4e856fc3eda16ad1d1b8a4dd70ea090940628d1cd09eaf1c10b8d8526c12d608eb0f1d8221d6d7a0a396cbe8571412fa1f02cbbec5f94133a1fff4d9e8584c3d66c2bd0506b7735f83a1fb30b39821cc3ce60a2b3fdb82a742d3a15bf05f687db42d5a3a370484886dd42ea171b0f8d8526c12d61d6b047585bec11f608876cbe87c0c2afa097d0616765f6133a15d50b9e8553352fb0893505eab9f415061f9305b387d9c2aae0b5705fb85c7c39fe08b50bf2b0af42dd2e79cd73ec5f95a3ba9b3d5e3e8548c3dce14d7056b8583c2d3e0aff045fa69f43a4a0ab6cd3ec5f943fca9b3d0b0987acd857a0bc5048a85494184a1e25062785bbd7f7a086ede3ec31242fca1fe50449b4775367a16130f59b0af5cf7a0a6d0b368799c2ace0a570f2b87bdc2a3e087f0abf854fc116a9fbd0b9b82f14122a15250612878943b1e1f6f0ad7afef63e0aef1d4f8e67ef62fca9b3d0f5982ba4293a0a2b043987ecc141abe54f3def96f5eb7acbbd0b1b85adc296e0bc705f38775c5b7af2bce5dec5f943fca9b3d615ebb6f4154e1497054b825dc3e3e1e9f048a8549512ba0c8ef6def16f42dce1cd716deb8af3eb7b0a490b148279d8b7a17c6f2dec5f943a4a9b3ce2dec5f95367a09150a92aa6f43a221dc7578e6a6f6100217e54d9e8584c3d66c2bd675eafaf43e0215c70bb3bdaf42f4dbebde15eb8af413621d57745e8585b9d7b0827040bb8af3ed7b0a0d63ce6daf61802099d615ea6af43fba14d90409857143a721509193166af61802c2bd04cc8798d49ea1d38f95eeecf43fca1f051677a6cf3c57b9b3d0f96abc73857b099d0fff821542fba15a70f4b855dc3bde1e5f05af85d7c11be0adf0b6f8b6f43fcad8bd0f8285a3d00ea9b3cec5ee6cf43e5adb9cf45ec7f95367a1f050f9685f95367a16130f59830359e39a0bd8bf28524c18da1cd304b38595c2dee09f7048f8597c18fe0a7f0ebf82dfc2dd21fe54d9eaecf43e0a807505c76ecf7367a1f2d414e66cf62fca1fff771e82ba57bea81f556faade7559ea22a30fffaf4f5127a809d046b6f4f63fca1fff68ee8205c12ee1d770f7b82fdc2fee080f0b078783c2a1e08f74ff0856dc16061f050552aaed5096a15ad7f8e624f63ffec1dd409e87d5c3ebe167f045685385a701813dde8aafc75fbead2f504efb3e73dc7b17e548ee829243fca1fff68eeb40f413fe15ff0e7387d5c11ae1ff704078227c293e1f5f046f859fc3cfe08ff0a7f87cfc3bfe1cb70b5282eb45b7a94f5597aa7bd42d2a17952cc68213c168e1f470a63825ac2ed61ceb0b8d8766c16d6159b478c878b42b7efa6159c0854a414120b890578a8bd3a07b08b549ee8267c2ffe1f7f0bbf82ffc3dae16ff0f7f87b7c2b3e09df04eb8543c3bce090f53ee8b6f59f39a7dd85ec85f943fcad1dd0b1885ba51e321ce10482b9554145a1e2d0ee785c1540e993dd8bf287f95a3ba17b378eea14d42fd208170f3b825dc3aee1ef705fb85fdc2c1e1e0f047b8775c2d4a0bad4cee87c142b6e16e969ea667772d6aabb50581856ddae6aefb4f8eec5f9413eeecf4e8eec74b543b991dd841385ba5b769a1dd9191bfb7383bb1fff483a853fbfdbb17e50fffb8b743d4a16a7044b8725c3cee1def048f82c7c113e0a9f496e8584c2dd20c0d0bf287f94178a1d250a9287fbc146e088f7e0e87c15ce3992ddc29a8267bc5bb0c49044987ffd91ba0a6d0b368799c14ae0af70f7b8297c3f7e167f04bf85f942dd2d2f50a4e828ac3c5608730f3987ecc2a56094b0606b373391bb17e50fff87854122adf5d04ff8539c3eae1ff70faf823fd093ad6b4efaec5f943fca099d0a49a4d743bba0bdd0a9187c8c114614a30e5185d4c3ea616e704f38735c2dae0a0f0e6f873fdff6a1525052787c153739935d8bf287f942926b55d0e698259c2cae09f7063f829fc3afe8cf50a92a9e74171db55d8bf287f9520bae85d78ae82a0c16ce1f670aab82d5c16be16ff0a9285e3d12bb1f05624e7c577a2ba1ed76f2e745762fca15256f2e8771c3d2e14d70ecb830353f39de5dfb2e82a9c2cee0bef0b4fa127507e9f65ded2e82ffd03eaadf55bce87bfc3dbe09df04ebbd4d59f39da5d8bf287f943d3a1d250a92a09743aba0ae70f7382b5c15be0aff6bce8313b04bb1fe54a2e874442b8e15a70bb382f1c2c4e1f050606bf0756e3a17a6ca2ef11743bee1d5f424e711763fcad85d578ea9e74136dd85d8ff2a9e74151de85d8bf48209c102e1d7705fb8583d093a150ec82ec584d5beab79d5e8a8205c3aee0bf70b07b5ad33f3b1fe50b0b87c157839cf9d8606bd3d5d79a164edbcec209db769d79d8f82830358999e79d8406a25334f3b1f05414e71e763fca16270f82bf0756e39db9d8bf7a0a73373b17e505e2878543a4a15250f12830942d6e0a4f063787bbdde3ae99d0b7eb3ba4141a14bf6ee682bc43f6616730439879cc14567fb7054e85a74177e0bed0fb6824242d5ae4f50fe67a6763fcade9d454eaba743cd6156b044a85a5412d61d6b041d824ec2c8ad7250f6277a7611b216096a3889ab35d3b1fe5454e879ac2ad60b6b04b5875ac2ed6171b041d852ec12761e9b11f499134162a16e51d9296533153b0c011b3185d043ab614f10f4c875ac18761e44c14ec5f95993a0c27060b855dc2a4aa49d04db732775e3a08550ed38265c2fca15250547a9276181a93cce24ec3035d799)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fff4d9eb0af55ffa1e810bf487f1c184e1fe7060b829dc2cee0af70b7b877dc3fee0a0f048a85494136e1f050606b8d335ffb08010bf287f943d3a1fff4d9eb0af5ebfa) (ReplayFast.packedGroup 0 0x1367a1f2d040085f943fca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 103)) (b8 : f 8 = true) (b28 : f 28 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 57, 73, 76, 79, 97, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 57 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h57 : (2 ^ 57 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h57, h73, h76, h79, h97, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 57/2=28 by decide, show 57%2=1 by decide] at ek; simp [b28] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b28 b36 b38 b39 b48 b103

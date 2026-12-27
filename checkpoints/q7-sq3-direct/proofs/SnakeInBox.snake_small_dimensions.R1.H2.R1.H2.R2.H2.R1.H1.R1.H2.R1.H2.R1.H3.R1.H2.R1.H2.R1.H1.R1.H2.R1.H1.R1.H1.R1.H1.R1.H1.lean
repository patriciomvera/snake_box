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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 26939175854089) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059465) (leaf 114909770817673))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 83417800140907063963435012))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 84022336846697872777953286) (leaf 84023517546408279781031942))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118209782145159) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 88520954929301) (leaf 84122774184073)) (.fork (leaf 119307280507029) (.fork (leaf 88520954929289) (leaf 119307280507017)))) (.fork (.fork (leaf 88520954912905) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 88521223397525) (leaf 88521223397517))) (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127548389367904913555996806)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57728185999397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 92919941079177)) (.fork (leaf 128104984289447) (.fork (leaf 101716168335497) (leaf 128104984289417)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460010125) (leaf 130304812884133)))))) (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027)))) (.fork (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (leaf 134702322573477) (.fork (leaf 103915996881045) (leaf 134702859460773)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 65424767508503))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983))))) (.fork (.fork (.fork (leaf 135801968418967) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356146207))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136617030250594996665729156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 127008023060679) (.fork (leaf 127007083520135) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57729259987013))) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 121510062301381)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306960662733))) (.fork (leaf 121510062301325) (.fork (leaf 130306155323533) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61029271330887) (leaf 52232104501263)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 53331750412305)) (.fork (leaf 53331750363153) (.fork (leaf 132505178579145) (leaf 132505178579089)))) (.fork (.fork (leaf 140243660158007591654981776) (.fork (leaf 140244250521373594038632592) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 121510599237829)))))) (.fork (.fork (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 52232641470535) (.fork (leaf 47834326425623) (leaf 52232641372183))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 122609976631447)))) (.fork (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 122609976533143))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))))) (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699579551)))) (.fork (.fork (leaf 144476007398866557538582734) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538517150))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 70925010329693))))) (.fork (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 132506789388457)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192074449))) (.fork (leaf 132507191877809) (.fork (leaf 132507057660081) (leaf 132506789224625))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867093) (leaf 66528305913909)))) (.fork (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))) (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511255) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528306077753)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 136905775554793) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 140204578889967))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4211043) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4506021) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4555191))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4522453))) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4538839) (.fork (leaf 4424153) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4506087) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (leaf 11544059948) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 11677687854)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006))) (.fork (leaf 11677884462) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 116561923440716) (leaf 117661435084876))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x5e6c45a78100114fc8a7f47ff979b1bd425ffa440b825f81c7e0721073f81d040ee40ee603bd03bd81df60eff43c1015101494076c450781606cb1c100114fc8a7f45cba3ffcbcd8dea12feba15440aa40aa6055381cb01cb60e9603a603bac1ef407be03e903e981f540fab07d7a3ec81f6605d202b417f640f148a0f02c1025dace5c29f9149579b214fc8fff2f3637f0914ae0e5603a403b9c0f8807c84525029fd0f108a0f053f225d814fcde6c466b97a84b8f7723a14fc8fff2ee2979b1be9407fc07fd039c81ce60eaf03ac01e001f240fe607f381fe01fe40fcf6f6983b4d0a3c0a8702a2029280a420a472197a1e410f748f5f423d029f914fe85cc47ff979b1190c0cd72f50815a0bee88a9b02a702a381526546765d92160819be8ce64218019c019ce06a21dbf82e591fb48b6f05ab0762c3b24570e024214601338a579020e3836391b2486b4035c0371c0e105eb6427117d34147485f4181f0a7e42e623ffcbcd88c86066b97a840b0459dd6e0f8337d19cc8670067381a8876fe05ca45cb23f690b7c0b6f05ab0762c09081db06ba1236391b1e8d92435a035ac0d700df6037c01c20be9a0c0f45f5017d02d0c173115740bce165506486f4117ce90c140c9f039b039bc1d54075603bf03e381fe60568053f37a8412ed73ce14fcddc52f3637c7918940e77075901d681e0c0f9603fd01fa1be580a4b0ed50a7e453fb79b1190c0cd72f50814780a880a4a02908291c0f228f766f7f07b08248a29f914fe86486ee2979b1190c0cd72f5097bcd0b640b660733839a80ea40ea7077b83e280fe00fea07e5215a0bdf80ece428f0151014940521052383c6d1ede8f5a4507971eee3e429f9bcd88cd7025d02e490d448670066f8160aa9f57b4cbdae5ee9076303b581da4071e039f03aec2f6d7a9e14fc8a7f6f3637a84bdb6872a074901d280ee80f8f07cb8151014945d480f135ed1473b03acc2f6d7a8e09248946039e17b4471f429f9149779b214fcde6c42a202928bd94888b071ddc7a8200229f9bcd88c86066b97a84bd725ebe4407838e81cdc5eb71cbd5ea12f51a11b01d565e8b1d0d072003a05ea382c15cf18200a1731bd425eac05dfa26c80c800a3a44e5a2428c64c1005bd4204cc063395e484e5d79b914fe8a0f0f735e6caf3622d3ee3d417311ffe055005df039681d2e0eea07bd83e9c0fac0fae03ec21f681f6c17b6053fb7a35141e0f166b805e6caf3622d3ee76c29fdbcd88a0f05a7829f9bcd88c86066b81606e3cc29f9192485b1065981cd01d4c0ef603be01f101f4c07f103f903fac0fec0976053fb79b1bcdc8a0f2b80078eaf3622d3ee50429f91ffe5e3b425d15f78af8057da2e7b15e6831500fff2f2f17921b9001d6214fe8fff2ee281d000ee80eeb077b81df81dfc0780478303c1c1e14877861fe03b690c0c0a0f029515ba9ad200b5ab8ff0fff2ee0979001d5e0faf07f3016a010e50396a8bc5c7e2bef95e940fb973e614fcddc40249229fd1ffe5dc52f0281ff01ff40e73075781d601dfe078003e403e481f5e07d807f303f9c0ff00ff207e7a3fed1da68a5602d705ed8af28d7a66bde02a58153c2c6643c821c591c5e8e32435a035b81ae60d8e06cd81ad81b344c7845a383f69865ec0e604a521208091c847aaf4505682ef201f301ffc0fef07f701ff81d6e0ff607fb83edc1f3407dc03ae03c281cf607842ef905edae7cc137814fc8a7f6ee28231812ec4c78443981410aaa605a205a383ced141d5c0a14fc8a7f6ee283378bb8e565044bf01d001dce0774077583bdc0efc0efe078303c1c0ef08ebb452b016b8bb988a0f076d225daaf2d5ad0add48606076d359d6b7dc29f90ef95e6e1697770a0e400976addb1898bb7f0fff2b820ff2853f23ffcbb468a57072b01d201d260ee707bd81f100f8c07c843e517691190c097602c0829f914fe851e0525829281efe876243c43707c141f71ceaca01f320922864847ff976250b640b66073381d480ef40ef703e903f7c1fcc87f4053f225d8af4a8b9243512351d0ce00ce7066f835280d280581b3b30a7e47ff82a1c0a885d7d03fe039c81d5e0eff07d781fe0b9215ad614fc8a7f42e623249bac88bbb02ef03128189e062806290314c195c0caf073b01cf01d660eb603c103ecc1fe656ff452501e49141f73b214fc8a7f46493755919660734075301df00fe207f207f595e6114945cf20f1d0a7e453fb7410ba165d47430501cd81cde0eaa03ab01f581fec8a4a078f2283ee48d75141d6f74f614fc8a4a2e9ea38ec1d2e0eb2074da1606e7e574dd0e540ee603df03e58b9215f82ba5a07fe2be015f68b9ec0ff707db81f700eb85657b9f30a7e453fa2e5d14960a4a2e9022eac0e740e7703ad01f680ff45cf50f230a7f6e8a2222c1c740e5a073701c791c8c8a0f02c09707cb8ec397aba228efb07d5dc90853fb7434b8f4dcf20ed90a7f6e79078a84bf01c800e800eeb03bf03c18b9203c2a190c57da2e7b151790e800eeb03bf03c1ab5ac29fd1d0c8a0fb83d05812bcb967ac79341c82b76c283c0b0366460b016522141f728214fe8e4645079707ee3b43dfae50429f90a3c0a87052582928148e0521076b21e490f628f776e3d9732d17ec4bb902c103f49b3ba847a066fa33990ce00ce703510edfc0b948b9643f7216f816de048405ab15e4c59fc29fdb97a5ca86e5d2359d1ad48548054b01ad01ad606e0037202899a4ea28de09b00906238a96ac853fb72a11ace8d6a435b21ad01ad60d6e06c701b801ba406e406cb84be059128546053b0526d65341005319a882e46d5a23c8132e0d6b03708a27853f372650e420741077502928b9241db2b8f48550072d81d3014fc8a4a03c521606cf241606cf5c1608901767761d260ee707bd81f180f9457de464303dfd14fc851e0525829280ec4dc730f11545e0eb90580b2c305cc42ef56ffae24d8a282c15c1f82c059da826f1675db83c3a6e14fe8a532e192100509248a7e42e623249148e052103d423d99b89257d32ba127b4c1b5486d6435a035b81ace06ca070b01c580e1c4341097c10d6d31e08b062bd7a1210583ed7224479023bc166c0640063f820b91294c46b45dfa1969117e67f608028492453fa1718181c2c784380a38190e0886b406b7035cc1b1c0daa06e9037e81b2e0e2f06b904be086b690192bb9dbe982002124514fcd9eb422302238150e08ce4679a33dd0ce00cea06af01a900b94afc305bf01cc1af9a1cca08616ba208008491453fa3ffc081408160236024bc09300932074903a981d540eab0757a3acc100e080b049396580b76e84301d1e2294cb7bc8c0e163c21c051c0c8704435a035b81ae60d8e06d5037481bf40d970717835c825f010190200a124914fc8a7f42e30291c0a420e8b474735dcc87288b5f42420b07d11e408ef04172252909b00a7602722287854fc100509248a7e42e623249148e05210745a3a39afa61ed32ba1236a90dac86b406b70359c0d940e16038b01c38868212f80c7822c18aeca84842b912b07d0c800c7f0479023bc177eac30032d220b91294bf9ab13d0a7e6dda0292c39f429fd14a65b9c45fb0303858f08e064382235b81ae60d9706b904be03cfe0a7e45cba291c0a420e8b474735dcc1d3cbb6d25f627b7ada2015a0b6340a7e6dba85ab11b548dab436b21ad01ad60d6e036501b601b740701038b01c680dd40dea038704be0203252736d85229f914fe8c926dbc02748adfa065a4523814841d16d9fd1d1d4b4c659c0c558e2cc2698b69c5b6e6d9603a29aef804d6b0735b6c2d960e8a8200a29fd0b988c9244d715685b2dc09af0417236a91b5686d6480c82efd0abc06b406b5835b813340c2603650382c0dd4070e02f62188525f03aa3030d0d70c54fc359d1ae486b406b9836a80e085b2c074521358af1d60e614fc9e7f46b3a35a90d6c8d72435a035ac1adc0d7306d5038681b760db3071781c1020325b1a2d8da2698b6580e8a426b01484747429f90a04045c0467a33cd19ec8cf743380339c19d4068e034a01a9015b485ca457b015044f956c304e5429f959028bfa06a52edb40ce00678067981a441a4c06a2055981729410a2b5e14fcdaf607452140808b808cf4679a33d919ee86700673833a80d10068e034a01a9015b49ee802e522bd80a82052174670a7e42e623249b5d209d22b7e819690c280621461982efd09980a471d170c2bb0470a7f432423ffcb5b68c4a0327032780e740e7703ad01fe80ff88a0fb3d70fff2d52a271c169e5aca4729839581d2607c603e421f28181c2c78438231da41ae6363b0ec50fff1bdb96b141ce40effb4a50c0e2d5fa222c0e420e6a0737d9dc853f36ad51c740e6e073b0b1e10e088d7306b9079fcf53d6ac50e820ea703ab59dcad56a1e081fd40ff3b3b95aa843f80b1e192dab63c0e0959eb430503beecf2d6a641cbe074e2d5003f1ad4f429fd141f0cbe1efe0e5e2197a1f800fbd67aeb52e0b4fb5230a57039503b980f7c0f8a07c759de82002124514fc8a7f47ff9695d111604460447011201266049a071d01cd00e6c0e6e0739239d8141e08cb4679a33dd0ce00cea06af01a900a3c0a4b052381c791c9c843c043f879fd1ace8d6a435b235c90d680d6b06b7035cc1b1c0d9b06e9038681c660d97071781c1025f010190c782bf0c5f360730439922d59af2c3ffcb4a00eff03e403ebc1fcc07f8b3b90a7f4507967c0b48037b72cfd21de81fbe295543512351d0ce00ce7066f835280d295ea609228a7e453fa17310c908c92452d0296c1cac0e9303e201f28b2ca476903b12294c3cfe8d6746b521ad91ae486b406b5835b81ae60daa06e9038680dc80d97071781c1025f010192d09230980c280bbf432d2291c0a4207a847b3226c814ee39f5153f0a7e4310a30b8b4140f2a6c1183cfd0a0567f214fc8c924503967f01e7e861a032d229f914fe8a47029081ea11ecc8a6a3de3045c150c84f89bdb967d51cde075607f9d9ebacf9a1c86cee567710e820782b3d7060a077d81f181f5607f0b3b959e4477301ef81f1c0f962cef57e085a7d9dcaceba3bd81f4c07f107f595e61169f676a901b0266813c2c81b221409eb2232c812406bacc820022e5db322855102a902a98154e0faa07d901748afb68568053fb664d121c0a53053f2335c169e59b92cdda2fd858f08ad664fc0edec1f3cd9090fa159aa2cdc0f9e821818b5acca81f419e24bb7b0673927e919fe0d3f1533a2df85f368c6f0599222debeec29f92bde409524fd22b590fa0843006438291c0a420f5343da35d09090857d306d521ad00d942c1f4473149c42c642d58342c6192a43258241d8f596342d11661cb310598a2c8fa3218f44429fd14a76136181d65feaf46d94845a9016900b4c076847ebb659c3f342d3ca8bc5973053fa15a0b23e85a805a382d2c14a60fd35b25b5f3acb826321b2c95bfab23ed9191f8f07164717a1ad01adc0daa035b0381aad0c29fd14a75f9a31909e7187770568046359518e96553e853faeb045fac8548054b02a68153c10194f82038bd1c648d6e06b981ad81b34eb0a14fcd92c2ca41652cb23e8cd7b2490a7f44870294eca3d60d87dfc29f9b2325943466bd6feab7f232180eec5849053f364f0150efee614fc8a7f42181203519ccc80b067383ee9148e05211dbf83d591ed68fbb6bb9a2d5abeb429f90c908c9b2bd22335cb24ad9190fc521850ed53c592c90074b0901b5eaa430a3aeaafb4545e03ff07a201daed37d78d10a7e453fa243814a6584b2c2786260150f642259036436813c1d2c205440a3a04f074b08150480d81470b566c7d0a7e45cba1921b09c58912c752175818960626062715e91190c3fb94218010d8901a8cdf4338019f01a740d5b03222291c0a420bf602b501ec11eeca69e2c5107e882002100509248a7e453fa2e5d0b8c58a744bf81304afb48edb600c23218086058c3563c21c050e048e06438221ad01ad60d6e06b9836381b540dfa03720365c1ae412f80523814841dbc877061ca35dccb1382d7e14fc85420523814841dbc87706c5115d091dde8daa46d5a1b593cc086b406b5835b80d448d46436501c580d9c06ea0338019c825f00d07068d9116c4ebd6280a8bc0f3b6c2d93d726d147b4cb13f5f569eb8fee616ad032209b03a3a33fb0484160fa23c811de082e44a52136014ec43c0427221430f57c30acb0be8a7e45cba19217f728430021b161dd0bac0c4b0313031380b9c05d12406a337d0ce0067c069d035381ab6064445238f5d90ad49a7ab0e63f9a27ae3619c53f429f958f08701470321ad01adc0daa06db036cc3a58480d6c330291c76f429fd13263a7445338139113a689f33d5f57da2a2f01ff8b0a28bf6163c32ee41fa6b63e45ab03f797754bb7f5343c80da7ae0f9ca0504eb05ae5c1688169e545eaf3f0a7f466f040650e2c8e2f435a035b81b5406b60703079fc58f0274b0273227394e920a7e5f3e229f9148e05211e9f0a7e453fa2e5d0c908ba705d503058182e060c060d15e8d19ae0b4f25e883c79141e57fa0543d81584393c68853fa32491ace86b6435a035b81c340e2f0310a18681866065a51ed014d91f24124514febfff42181203510e40cdf4338a33990ed0867003390339c14a60d1a0351034cc1a140b965d2c879341fae89375ee402dc80f34d7a80fcd0a7f45838eb045fac8548054b02a68153c10194f82102341c5e8e3243b42f1a11adc0d73021801ad81b34f172181c08870ed28d8f8af149d8bae19545e1f35545e1d6f0fffaf870400421208feaa2f0fb787ff825f81dfed45e0f09054aae1557b64607574386c7236490d6806b80380836bab88c29f914fe8a5305ab076483b161862163c09d2c148e393a1dce07c86a2f07cc8200a3ffc082857031ce70fff07e7a16b8af28d7095aea2c66853fb5dcdaeca8a9e0547815283d5eb1e214fc8a47029081ea1aeca3d9a7dc0fee65903028e16ac579c6bb105aeae13545e1fdd545e0ffd545e1fed0a7e47ff814887afc2d2c6ca28fd35b1f2c78ab298fef83be03f9da8bc3fbe14fed45e05078f26aaddd548a1f98df6851521361333c37bdac0c1be20b9889ce427321330ec6429fdaf088a9e137009b9d3a5e64d2349619d046eda377d0d6806b806b38364a8c0410050e028704435a035cc1b540d72027331da04e7411e8aedc2c782bb2a2d5ab9e4124914fe8c924380a3819ae6886b406b703198f6ec100509248a7f42e307b4cae229a3506d5236ad0dac8dae435a035ac1adc06b806b381b280dbc0716037081ba81bf64341097c10d6d16be847a048d21204120c094a4417214d0132f0d2216b71d9a080284e644e735cd509b00997200543942b9aa36a91b5c86b4035c0364aa34d1d902e64100509248701470321c110d680d6e06b9836380dc00d9706b9024690902090604a5220b9132e7b8a08028492453fa7b4c346a091a4477823c8ae228daa435a0359c0d94082e44a52136014ec9a8a0b9896ac63b109ce870326182a304767d11e7039208f50cba14fe8fff07fda295834c156eea8bc3fdea8bc39ee98f08582842d0b4f98f1545e1ffd545e1f8f0a7f453d26b7ab7ca52f61fe452f41e14d5bd453fa29589748d4da02c0120310ef08ce66789d68d87ff839c9a8bc39ea190c56972b5815b05080285cc46493594112fc04c204c301c800e800ee7077583bdc0efc0f0605db95a35165656c4076d227291b5486d646d721ad01adc06b8038901c580e1c0e2a21aa8311d191c8ccb0c85567502c00d9dea53c29f9aca0897e039001d001dce0eeb077b81df81e0c077844bb0160aa1242d1c16960ef36b2787788200a29f90b9889762a2f225f80984098604c3813100e40072203a001d081dce0eeb077b81df81e0c081e020902d1c16960ef36b1d8778853f22bfcad06568c44bb151791d768b4e05a501de1aca43bce14fc89762a2f21c800e800f06075db597410e4f17eace80a7e6b29a29f912fc072003a003b9c1dd60ef703bf03c181de68976a7f7054414fd040142e622cacacac5650426102618098807222b2e029f91db489ca46d5236b90d6806b8038b038a8191c9d670d13228f876fc2c18777429f90a440a3f076fb1a603b8c1606a554100514fc882b04bb545e82d51593c2f6d517a08028a7e42e6225f80984098604c3813100e40072203a001d081dce0eeb077b81df81e0c081e0209025d814fed5e14605818181db4d5e203b7356f01d76d60b2b1321528097c12f844bd01b290d6806be06db0705808ac13c614fc8a7f6b112299eaea4124914fe8c92454fad6901ba48dd34375357ad0d680d6b06b701b281bec071606db835e80d9004f24278a222918540451a1ab0a7f42a302a3c14fcd602aba906b406b581b281b1f50d20c62047a226fa1b810dc286e2435a035ac1adc06ca06e781c581c6e0d8f06e98389c1c6c048e58eb0191968200482063b053e86e921ba90d680d6e036501b22a1a429fd141c076e4439d553853f229fdab9855d945470283caba68a3f1db50a7e44e503b69ab9ad5d102910edf8d1310d503b8c29fd0c62434b4533acb5aae5076e86d5350cc6d75554d086055c6021c0ebbaa0104cf478088e264715a1ad01ae606ca06c9d434875da16a263c429fd1ffe545e073903abc1dfe0faf03ec1556d168e0fda6ad6214a814ac46ff0f210fff04631567caabad54e2aa9069a50f2084302aa99565879bc29fd1414c3f21ffe5569426f1561108605553079bb5575aa9c0a7e453fa3ffc0a440a3f07afa1ee90c620a67063d819191c4c8e2b435a035cc0d940d93097c43df853fa3ffcaac80f5f4529018c4aaba8a7f42e623ffcaa9c19ea0323221cc0c785553161a23cdd179e0a67226fa1b810dc286b406b581b281b1e64da14fe8fff03c8214a8aaa5557214fc8fff028f029180a440ed36aa9079087ff816a0769c29fd1ffe554a0769a29580b005552268e8790a98d8a7e9b1f1553c78e869a6a9ba17328730c397438230e68c31554f50b00d9e21ffe0fcf6a9d83b4d169c0581053f3202c4dd20a87a90f4afb8ed3056802c04769853fa3ffc121c0a562a429545d151e054a097c2d6903d5e06ca46cba36690d680d6e06b9836a80d6c0e322a8d8a8ac1fb48b462a90279fc98f01e4214fc8fff293c01e410a092e960b988fff05a5931e2a6f429f91ffe0b4b2a7a03f69aa1c0a872a5b22fdaa6dc10c014fc8fff25d201e413cfe8d67435b235c90b0406b406b7035cc901649f82789238981c5e070406738352c75988bf621a909c18a9201eea1ffe54e34218153bc97481e420b989e7f46b3a1ad91ae486b406b7035cc1c4c0e2f038215374a4bc17311ffe3c6f6a30153680f20860206050bbfaa6ca1602463417311ffe079043010302816960bbf4380a38190e08d460035a035b81ae60fda46c70365c1ae4091f61ad811f80f74858005cbb27e09e248ce7069f8352c0ac454b8456b218e152a42df80ac4166a1ffe54a946c7236491b2686b4035c035cc0e020dae071592e96a435202ea4441241a94a247e901818988f2d04014249229f91ffe4ba503c835234a8f807ba6a47a1ad01ace06ca2a49820b90900094a4477d490853f23ffc11e40a3e1ebf0daa071352788200a1c052dda86b4042dba468eb186262011d49e03c8429fd0a000a9b2a3303ffc1fb48b4602c09202ea33d51d51b1c8d93435a035cc0e2c0e2b86a505cc448fb51a50d680daa0713032393cf08c7a051982efd17ac272e1ace06ca86b7480d976505802a3182d2de5cc10c078de8bf6977507014ce194818200a29fd0b988cde2988a15400aa80aaa02ab039680e5c0e97074d03ba81ef60f7e07d381f500fac0fae03ed03ed8103e082605d902ed80b02543c428002838141e0f2e478b221ce93a429f914fed3f56a17a302c0c0c0f16696ad33c8ecb0492835a01ae00e2c0e2a780907ce458314fec0fa2d42407cfa16a8a84c52ca0ec90a7f452b542385a5caf189e79500814fc8a7f6a04238991c4e87144715a1ad01ad60d6e06b981b280dbc0dc706fb01c581c6e06ce038d01ba81b26326c42a30ca886a2d501214fc8c8e61a5831ec0f548a3e1ed50a7f45478152825f0b5a406cd27705e0242d1c9e24cc78067383398901b4ebe14fed362078b218180a54538269f521688a6dc05ae25620f9fa9c902318a75c53b4459594f1516960f9f49e78b2e10c48a0d903e7229fd74d0861403188e97d0d6806d106d501b981ba40def03880389809a40c8e5e022272918f60e2e46b581b50137684fc21c18a9fa9deb202c0f9c8f9f66d104f3c1e5c8c2b0c49489707cfa4f3c0c488a7e546a883641e5c8a07806d07d145a393c4919ce0ce6244bcde682181203519be8ce643380339c0d440d0a0358063a0a74207d145a3bb7f85958749516960f9f499e84f3c5970bc044312238991c4e86b406b58e97d0df0781e14fe8c9245478152825f0b5a4036523669191c8c8f435a035cc1c340e32031229cb0623c1d91a6f8476123b4a16a03a592bee0b44536e29b7a2d681f3ec9f8298d029f94dd2189805438f9c880aa1f3a95f6edbe19be8ce66405819c019ce0f9f4351034280d6005aa0c740a9243e8c29fda684535d452b062a03b2429f914fe98a803b234d0c0fa285ac29a522a3c0a9412f85ad2036690a08087321e0835cc1f3e8e3278090a7e4282021cc8782527407cfb4cb479742d1e63c4302ca67c890e021d434d853f229fd0ec88a560439931e10a0843c102d102d1ca4e80f9f43e8a3cb9a65a854a2116d32b853f34ca80a441eaa14fe86310533811e8164e8def437c21be90d680d6b06b981b781ba60e2706e333af8503527484430b2b18eac8ddb46ef21ad01adc06ca0f841056853f229fd0b988c92693ca17700c140c1b0307030780cb00cb2073701ce01d560eae077d81f181f5607f003fd0176017660ca7065514b9d152e0a9202950295814a40f1f476934ba115fe0c46470da35ac84460f364503527682b452d5853f229fda5a88c0b030303c7d0b0452d50463131e110e6050402d102d2c168e5274079b2283a10b410ea3b4d4b250b4452cc0769216b80b580fce65a887ec82c0815a010e51da614fed2a1076934b010a000a0e050783cd9a4ec3c7e0c428e1a470da1c390d680d6b06b70359c0e2206d606ef01c50191ed2ac4218016048ed28a7e4c640149078fd4aa00b50087202c13c6883f022c1832f805704635a9cf831503c7e121c528e0df983f39a5240621470d21c390d680d6e06b381b280e2406c8038a4365853fa1400141e4ba51e3f0a7f421814a190a000a0e050783cd9a4e83c7e14fc8621470d21ad01ace19370f3e879fc1e3e8582263c214101697166a0ad149b2139cc84309cd0438a4e90481293704ea8e290daa4e97ba9d869d234ed0ce0067206a33c5b8200a124914fe8c92663993e410b44508d285c148d911be047002390128409440eb602070104412740e9f45a3816a00ea28e7e452b10638a26c19e14247223180a9441900445218186b84ade8136d238991c4e8714435a035ac1adc0df6037c01c681bd4364c59300196929c8062142ba02bac2c9429fda430852a052b1449ca432521a290e22caca43ad22829148b3fa913c16a076b416a0767c23180b500ece03b403ae80ec40a7e42820160810e7085a0b511c62168e05a80ecd05a80e3d05a81d8f04924649346e509480a5702970297814be053003950395c1dcc07be07c503e381f2c0f97049f819580f848b4702d403e1d1d8cd1f9453f221cc0f1286060d11b0ee0e2fc29f9a3780789430311df80b042cd20cd50688d3cfe51e74503922291e568daa4e6a01ad00e02505e39328c2e28ec81731282ec86d5683a38a91adc0baf035c01c301b5c30fc186d040042e621c050e0486b406b581b441b540e26070b85ab1139c9e7845f78317c398404d24795a20bca37e8670066f81a581a64040c42b928a386798a9bd089c11a214fc850402914562853f217311924d19a46250313c0c500c53065701cf01fd40fd2432322d1c0b500e264713a1fb91dac86b406b5875151ace06e10f3f81e490a084fd368cd814883d8d461453fc124914fc8c9268b022da816d605b6073583f2d168e05a807eb23b3da2f6078e68c1ad2e50e048d6b06fb92ff28c0c299c08f4289a14fcc4aa051f87b88200a1241123e88f30483882e8303112a80f70acd20f3f9459d08028701438121ad01ad60daa06f7837dc139c96ac68b4020b910bc768e59ca100614fc9417471521ae01b5c274b051f0f5ba8a01451ca2a80791072301e201e3c078c42d401d799a3484308add0606245d8d965a24e18711721a2bfc168e05a8038f01da00ecc87626cd30401420801cc5168e05a807332d44471f41378a270888b072b039bc1cee05820439b564a8931449e897c1c591c5e86b406b7038981c0c34b986af0b4702d401c781d9c076803b10160810e6d0f60b501daa14fed11a43f422d1c118c510007edb0638627807b061efa1519abe42d1ca20008c604399434d831c51045a4f143e43a0c510e68514b9385cba1921a20c85d405d50327c0e6c058280d505822480c37c839801f980f8205828eff0a7f4547815283d5e34b91ace8d6b83f24124914fe8c926867ad278180c34b94380a1c091c0c8e074382261890d680d6b06b701ae01ae606d106db01b801ba40def0713037dc1b2e0db30717836fc1bdc0d7226418274c6758853605358196967c4252a1f0c073207eb8160a1be4b90d15fe4901219d0d5911faec18e21aba68241c4c8e27438a2675c0d680d6b06b701b781b8e0716037081ba862844368676d0a7f4236038ec1d240ea6075983a79168e05a803a821cf914ac34b220c703a19a14c08c61a4f50a3853fa2a3c0a94d5ae57f2b4b94380a38191c0e87044c3121ad01adc06b806b981b801ba40def07130365c1c5e0dbf06f7035c899484c83676d0a7e453fa140015360a8e054982a5c141c0a0f050581420a0e8846c071d83a481d4c0eb3074f23a19168e05a803a821cf9831c43df994b0a7e6832a31281cee075a07cb03fac0fd0879145a3816a01fb6876a60c710f7e642429f9a008505442d8839a81d4e0f8a07f503f291e368b4702d401fa91d9cc18e21ef814887ad4100109228a7e45a3816a096d44b93280493f4ca06c888b022302238111e072a0398239190e3c87324392221cc831c08ca61ef819e91c9c867202988262c1a36275e14fcd02603c48391c0f188f1a43af30d5d831c0e2661ef81ad01e1c86de028490ee19eb429f910e64fdb280693e69a0345015439083bbd1de4c18e21efb3c6820022e5d0aa40aa6072dc358a38a03cbd1c94079860c710f7c14fc85220f290ee603df03b198d5e3cae1c74074103a601d589ff43a1e17fe0c0627fca38e80e820e9303a603a9c0eac1a4065b0074485a3816a096d44fe4473503e281fd40fca478da3b390fd4b4b960c701c051c0e86b4035c035dc0dc00e2606dfcfaba7e993f749fbccfdf0439cfdc872b4fcc8723cfcc8445cfcca7eba2e5d0ba80baa02c1406ea7e621c841cb647141c950e7603c101f281f660ff303c932d8079d4d2e50e0287024703a1ad01ad606b806bb836380da206e0071301b901b7e4fb8439501cc11c8c871e67d58732a7d8a295c1dcc07be07c701e2596c03cae9f284f9a67d4a1f050f108f8660ff907ad9db53e8c0f188f9e077781f988d5e3cbe14fc97065d5a9137c0a1233ef078d23c396a74cf5a1d8e0768075d01d790ec446fa1d7d0430043981e3130c41d7a14fecd6e277fa10c09f008a9b054b8283c0f24078e03c48391c1d0e078c4439131d83af429fd1924cf77465703f490f2486060295021ca71fc29fd9eda846c074903a981d3c8e864303014a86ba4e8f29ec84f5b42d881cd01dec07c407d301fc41fd73d7614ae072a077301ef81f140f8e07cb016003a5920369e9a86061a5ca690d34800e470703235b81b2e0872238c01d790b5c12f82e0d0a7f679c93d150a544f44471d01d301d4f3cf61e373cea14fe852a279e2d7481f3c073007e50160a79053ce90b0125b60b033cc614fe8e7703ad01fa10f22852a1c26021c83b5429fd9e0c4f284445838e80e608e4642950e131d1ed3c9910e51c629e400788078f03a1c0f18b5d29e174f0e448713c449e3435d20398cf19a6b78e9f9fe08e1307fcc07e603f22d9de406c339c0d6127ee1cac0e931c2607c19d1d93c2d10e41da208008872021b021981d7474b608008b9742a8815480e580f7a07d549db853fb3bb50e580e5b074b01d300f7c0fa607d903ecc1f3c878a4303014a8141e384c02c10f114763c100109228a7e453fb3ab108d808da046d8126012640e3b074903a981d540eb2075983a791d0c860602950283c0b04384c039f2243d0d00868243380339c1abc0d470c74017299d5a0b7e03a8216a8279e1a0921aba675c5c86b13b07132389d0e288e2a435a035ac1adc06b8036f037d80e2c0e3703708382c0e3406ea06f5036b81d36ba8c05230e8b97eb0e9b853fa19219d368c4a0327032781cee075a07cb03fac0fd087914303014a8141e05821c263870853fb3a2c9d068a57072b03a4c0f8807ca03e0a1e210c0c052a050781608709847690ec50a7f471d01cd01cec0e4642950283c0b052406118c058223b48f4408e304d9f273903b2d0f188fca074f81cc40f840fd20d218ff989bcc1f9214fcce4503c903c780f120e47074383c6c0ebc85ae2725a2ffc697287014381238191c0e87044c3121ad01ad60d6e035c035cc1b1c0d9b06e9037bc1c6606d406dd81c701b2e0db30717837b81ae412f819d1ce47853f337987568b48003c32140a03ec18189c7e4e31473503a9c1f1535c20b988c924627818a0195e073c075b03b59191685ae0713267a90d680d673cff040142493389c9c0c89460208038f90b5c351126f30e668200a124914fe8c92446f811c008e404a103a081d581cfc85ae03a7336880e88cde6061581d45251e13cf0a0bb06380c428e264713a12390d680d6b02a5037d80e2c071a193040fba701138011f1c384c0ed10ee61fe08ebaa6f2337d89bf8384c1d9505c60763216b83cfeae434f3d0d67a6d1137a11d8c8f2b42d7079fd18560d6746b921ad01ae60e1a071301c109e9ce130710a8a7e45453687853f3373d0b5c05aa03b323b299bb20ebe4503935d93130f9ca14fc9c5946170a3546d0e8b7e02b102a2c75541dbf96432e4366e3137280f802e011d954d7326e38b8066d1d3688795c12490b988c924380a1c090e0886b406b5835cc1b540e26070b835c82d588c8e61a582fc89b42cda642970297814be0530049f819581ea48ec64e4ca30d9813c100b26bb0f2b8947ad8f818560ebe604f4d7683e00ba6c947c32490b620e6b03aa03bd80fe207f6065583f2d0f1c8ecf4303100450b5c05c6204f136013cfe8d6746b921ad01ae606f4070d038980e08058449c0135d80c428c2b1e6705cc42e3135c80b08cd760799a716539a84d734e648c8e853f2281c31310282394071660de8acfb1bd5384c92db05ae910b0648426f1359d193e0650039b03aaa5e8d34f514ae0e53072b01d201d2607c407c981f280f828873053f229fd0b04433a63b48d2e50ec4bd100380a38191c0e8704452b016b80d680d6e035c035cc30c48d8e0370037481bde0e2606cb836fc1bdc0d72097c1320c0a441ea29a6685b1039a03a981dec0fa607f592e91901885803a59040045cbb349112fe04c0071f839fc0ef40873053f216080a084b6f45fb02a29e60416049a36872a074901ef81f140f9625d2274b2406531f268cd31dd700c124514fc8a7f6668a140015360a93054b8283814160873267e224bc1c760eb3074f262a0581e873e46030d2e50b5c07014b8321ad00da206e01d5a9137e652d33e90e59331a14fccce5462501ce81cee07e85607a3018697298a80380a14880ed486b403d8216b82e0c86d10370018c408f50fc608008491453f331e1088c088e04478392d0e4888cb4679a19e90ce0067203470346c0a820542027b226f84ebc29f90a080873264013320998a8c4a073b03ace63c41cb01d2c07d2812d0491453f229fd9946892f074f2b03d315034b9439f21c051c0c8e074382229580b5c06b406b701ae01ae6186246c701b801ba40def07130365c1b7e0dee06b904be0990605221d17341068d30a7e453fb32090e7407e85576ad2e50e028e064703a1c110d680d6e035c035cc1b1c06e006e9037bc1c4c0d9706df837b81ae418a803b5229580b5c12f80b833320c0a441ec287e029fe98f0851e74a1088b071d8396c1cef31e208d80e3a03a601d6810e71e6230c4d2e60b5c1bd44b8334b982e6232490b104c4a46250313c0c500cae0657839d80e780eb3075b01e080f940fb307f503fcc16964c5e42c04983853fb1e600f24860602950322d0b040e264715b1da40d680d73076b2359c0d940d930f3f84be06b8247df0fdd0491453f2192197468bf603030d2e50e048e0746b581ae01bee0dee260da24d81ca60748074981dc81ef407c407c583e4c12540c9603c422c38169608730282016088ed20762453f22a28147e27c307b32eba90d288ce706a3817290b7c0b7e07c3216b25fe42e5d0c90cbfa45d5817580c9c073a075901d681fd60791458702d2c10e60582053f21410313026a4531c833dd80d6076a467503f6d0d4805ac051f817291eec85be063d8121059fc10010922cbe642050205812640eaa074322d2c10e605820c4c0edb45f8a8d26434a219c019ce0d5e06a3afc382002124597ac8408020481118111c049a039b020181c8c8b4b053f214100b0408735f9f064865e62327c1e3c8b4b0463029f90a0805820439bfff853f32ef915161e04053f22d2c978885040f150a7e428201db0977e05828139058293074bb503c503c6c0ed80b4b02c11202c93f0480d75d50b4b25d821602560c16088698f3c608008b9765d312e9512fe04c00439813810d12c0a60d150873810d08738783058053b90a7f65afa140015360a9705070283c1416049145a592e4c9722892f07432160810e6b0660f10887380e94b8d439d01e450b052dba0800849165bfa102008120446044701cd8100c0e4642c1021cc119c98985f7f4b7c47ef8160a560c2e5d96ea85d405d503c790b04087380d505822405927e096de4b6d488ac9fa83b6221cd5ced2dac901af3a295f6f12a0b620734075303bd80f880fa603f883fac1e66878e4439c714a4b521688964085b1039a03a981dec07c407d301fc41fd64b4e42d603f590b00480b2406c7df8767a160247f4402d964c900b46d5236ad0dac86b406b5835b80d9406f1038b01b381b6e06ec06f381ba81bd44b38097c4b31853fa32490b8c0536032d2186838b2161209248a7f464921718153e8a7a029e0196912948c2a19a9058486d521b590d680d6e03809932a07e040082c112c3914ae072a074903b980f7c0f8a07c703e589016480d23b483b190b580f87644bb2bf453f429f995f4846c071d01d041d26074c075381d580eb4480b240691da41cfc85ac03a8b225d573a8a8b8f2d3a5208014aee4445838ec0e420e56072d839a81cde0e77240592b1190191e620c90cab4257212b690ca00eaa078f221cc14fc8504573b04004248a29fd101e049a039d1205474a08a562495071ea56092b491d2c0f7a07d901e2993f0087393f504916567a1262469d2b290ee4076c4439878095ced2b0c958c8873219d479883c41202c901b225e0c908c9e926d075203bd01f480fe82955478da1a891a8e867006738337c1a94069492950491453fa192109bc052a24c6aff98953a8b67073381d480ef407d214aaa1fa90d448d4743380339c19be069e034a120363b642e5d0c90ca7945d581898189c0c9b064f01ce81d6405d1064b83f6d09228fff05bf0158854ce869e469f234fd0ce00672067381a880d080d2e034d035580b90857205b90582115f48937445d061885cba1921933a4a6542ea02ea8182e060c039b017401fae8b7e02b1015f11a66869a43390339c0ce2480d318104914324328150a580a5b072981dc81ef4092a064b032681f0c8b7e02b1029f91ffe0f7f6510928ed1a4c869443380339c19be069606990354c19ec0d4702b9015f10b948afa461702a2c08b84036030c23ca917b41c594ec09e7f8200229f915ae8ada455781560944c040c422d128b4324e88cf467922a2dd5b433cd19ec8670067381a581a6405728f410b974675a76fd0cec0bdb680b0a7e45cba3ffc0860480d466fa19c519cc9dbf4338019c819ce0c2e068d01a880d500d330697871640b948572079522a2c15f488c704eda275d1794184208008491453f327f5111c0448039922a297cdd202c93cd27da31d0edfe0800c9f2172f0d264e8515ef820022e5d815049f042a88154856bc2e5d912e8ba607792158816fc18c05d550339c1a8f278a086049e107cd81dda406d21a453f41001172e843624e9a15440aa40b9e02e903ffc81500ad645ff23539814c353e08008a7e45cba3ffc901a897f026082e7c174c0ef242b102df851aa49b54338019e01a3406a20354102050b90866a066b02a1815160b720c9621840116e04ec3a47064847ff81a581a640d5306af1022d0ae418e806a32be6d0af8867202320231c08b80c2e030c2346c1aa41c59064983b6d0c20276a08008491446d8237809300eaa03a82158816fc0b32434f234f90ce0067203510357d7fcd25b49304497b5d1e8e8f010e40ec7075d01da00ec4480b901b0b97432422eac193c073a0759124d43b5525d41d8e0eba038f01cf80ed122960800849164b72236811b60498075548e79d283bae873381d480fe9253209228a7f4324325210b6205b205b30399c1cd40752075381de81f1407d207ef81fd01696058002e421a891a8e867006738337c1a94069424a503c6d0a5448bb07672e915e22ca2d49018eb320b020a7f45cba192192688bab064f01ce81cee0eb203ad03e581fd60b4b249a81da914ac48bb2469079184392d8e853fb2381121c0b4e247f124ad9258852a921718a81d0d490d02002124514fcc91d420401024088c088e049981cd8100c0e46421d2fd0a48b22e5d0c9085d4032803c790874b63a788aae9d24058100110dc0867021d01db00f14103214fe852a921548ee0200323d51c740741074981d300eac480b1d2947698248a24cc0e54c11208008734075303bd80f880fa603f88b6399016e94a91dc04916477a24cc0e543a3d60890872788b04004248a236811b6049807550e8f0121e86804341219c019ce0d5e06a3aff98248a29fd91a0846c0497812601c760e92075301cf914ac0b4b245d83a193d0a0873581f0a7f6462229588e308ec705a583ae80e3c076803b11202c9018a772903284de246002d2e45d4222c1c74072a039a01c796b25217a9108489d6451122b8916248ab477b01f101f4d1f820e420e56072dc7e083a083a4c0e991f82914848a65ac92295c0f7d1f821d8e07628fc10ee61ac90eba873781d581f1c07f11ac90768a4391221490f0488e47d301fc63f04100114fca8d52054102788fbe47be454591f10c745222d1cde0f8e90f348348fc10a7e4503814081e56900b0f414880092504924218121c890fc84a10251485ba43c121d91cde0f8e03f8921783b4439580f8921d290164834901b0a57242f0762839081d041dcc0ef6242f0eba836b01c502d58c843139d1e604e92a19a81abe86b14339033a81a660d3e035501a62421502d82d58c850139d0e7e4cf0b02d81b1c8d934b56227390d680d730380838ae421c1005817048434713238ad0d680d7306b381b281b2612f8024831d9448fcc29c2e641245172e8fff02b102df80b9085720c962582115f4895e045d016690be0186208008a7f45cba15440aa40aa605538396c0e9807be07d3020381d8e96f55ff3063a10fa08d5e46afa58fd0ce006720547815281a740d3e1ad21625a404a2d2c902a1115902908731c8d481244398788a408221cc78f5202c901a88730ed935e708012ca808010ce654efbb6785a5920090e680ef603e203e980fe2eeae172e864863ca11fd517540c17060d019400e6c0e6f03ab03e387a761da28fe08a57039503b988f301e260800849163f2a10201116044604470223c08900933071d4782a19d11f850ed89e025833479823e4a100114fc8b97604f102a051aa056205bf02b5d15b48aaf02ac02eb917b61dbf020621168119e8afe4545834c9228a798214fcc09e20540a35415151efa119e86b2422d019d808188d0b541104004248a2e5d76ce1e60604e21a891a8c8d474338019c819ce0d07034b034c81a6e0d3b02b9064548f408ad3056302b1c175c840c42f10a95c0b1888cb44751f5d820022e5d15ae98c042ac02f6c0818845a211b0a7e42822cbf9dbfab099dd54100114fc8b9742a881548154c0aa703960396c0e980f7a03df03ea8101c0ec743c525bd51516b066100c080a024a2fd483e14629a3bd01d991c7c0ec674930a7f425f0110809248a7f464926fcd0a5c0a5e072b83e1d153e9a4b153d86ea85bf015886d7463020b50f1ba132e09ae105d18628191085b2dc709ce427321331d5fc32490adc8ddb46ef2377d0d680d6e035c01c580e1c0e2a4e612cac46eda1bb91bbc8ddf437821ad01ad60d6e035c035cc1b1606ca06d38371c0e24071606c501b480dc206ea0387036481c540daf0623a5ab1139c84d2639a22d7825f0049042881e78864931c9c0cb48ccb066786b8d191c8c8b45ab81438143e0a374e81890b8249229fd19248ca605350317859088c8f45ab82d680c848a2f05190b2454eb22a7e14fe8a560295075e8eb9051c826f11abc8e20c34c1d8d0fff238531bfd14fe8cde21a70ed7a38410d3076bc14788e0ac34c1d9f470361a60e7e87ff91120597ec6fe0c540ed3a37d91be9869c3b4a86983b5a8dec8b4b1b2cb1ae635c51bd186983aee14fc8a7f4649215a01696365942d401608168e0e3e03b201d99313034b861aba2a3815260a0b07132389d1d7e86b406b58a8606b648701038b038dc0e340cf3433d233d919ee867003390339c19d4069606a50357819dc0d1b0350835480d1406a413c7815040a8444500765215c864c0065a58ba86500172699cc0cbdaa798c540ebb853f214900ec834b945a381c054d0c86b40713340a8200a1731121c313c21fe91a51098404c4076fa3c2987f846a242d743c2853f228fc597ec3c245a3811e80c621a260513a6698323429fd877085460547278e853fa173119248fff2232b19d5189e06280657032bc0e780eb607fd21ec519bc2cbf453f2168816960b47032323f490fdc8a3f0713238ad08f40f77435a035cc09089dba08028a7f47ff918b01ce6075807c901f601fce0ff207afb18e1152c054e054f0b1990e2c8e2f471921ad01adc0d7306bb836381b3606e0037a01ad81b7c0d9a231c919284d582cbf61e081688168e0fcf47ed211e8326ab5821320048e87ff8171815fe463d05852b2fd878205a205a383f3d1fb4847a219b848e87ff8a7716b800b471fb50b5e87530a7e47ff8b2fd878205a205a383f3d1fb4847a0318828fc8be81eea14fe8cde2314462382d1437c844d8113814fc858202a0aa79a2da22bfc0ad004924649316f48c32460942970297e2abc124919248b6a02db01fc81eb6a9e645a5816881f96847a031890ee5164cb4b94e978def84630626008d0c60242d1016b80b5900d614fcc5f1439c03ab81ebca9e061e082d1c1f9c8a3f03f6211e80c620f734242031ec4ee4191a14fcc5e243a3315b553ccc3c105a38d2e51d3e8a3f03a8a1c050c620e8f463db5c5853f229fd8b92a9e661e082d1c86f88a3f054d82a4c187e45d04727a1cc51ccc8e5261da011ea073d120987684499423d018c4561e42441edd0a7e453faa7998782437c451f8282c187e0f3e47a321e790e4cac3e14fe872e074d03df80fa807aa54f321688169713568abc08c602b4116bd1efd137609248c9262d222da80b6c07f207adab2fd878244ac42d143f8853fa32498b328cb207a52282c597e858221e081688168f085a0802c56222baa2ffc180c34b94380a1c091c0c8e07435a035ac1adc06b806bb836380da206e0036a01b901b2e0dbf2224115fd081c04118a050a7f62b8829fd25f02cbf42c110f0489e68b470505b43da224029fd8ada456b43932282c597e85826ac90a7f625b8746853fb158c0f3c8a0b165fa160887820b4766a344a4597f04924649214b814bf155a09248c9244f51152d0a5c0a5f07bf03e3c1ea4acbf61e0816880f84847a03188688d144cb4b94e9786e082e6232498a5a8bba032c01ce01ebc88c622a0a302e1c2c29f914feacbf42c110f040b440b4707e721fb108f40631051f83dcd09080c7b0323308591c568a9b06b9c3e78249217311924c4cf460582ffc180c44dd05dfa1c050e048e064703a1ad01ad60d6e035c035dc1b1c06d10370037bc0da806e406cb836fc8a128b6a02db03d6d597ec3c102d103f2d08f40631164d04014463062608a02840e0208911201114678687740401453fb13d110360e4f42680b2fd0b0443c11ab221cc51527137e25f00a7e453fab2fd0b0443c105a38d0f5147e0a8e0549913981e9ec21d0f5943945d5a87bf089be07b643f2231eccff411e80c6228aa14fe872e074d01f500f54acbf61e081688168e0f9f61f321f450a940a9b845b0401424922318313044bc225aa20a8128e081b0208111200ad02cbf45a390f041ccc87315700b01d84454124914fe84a203a33112087dc854a87b544ae43ea01ea9889044af21e0c3e6a2500a7fa253a3d6d597e85a287bb0c7b02420aed859fd12094f6a263f453fa16888768449b4547815281536097704bd43d8a24382d2c08028a7e453fa1608168e3564451f81f91151c07b6463d8121078de9e6a1521a1239627608564d3f04014c388b80108f443b580f90a7f623b8b2fd0b0405a205a382d2c676cb56443d6311c07abc2d78875a436102c090ea90f588b46876f0a9b0547031ec0908359984390492453fa1b281b3e094a453b2c6487ff81f701fde0e7b03d923fed1f340ff703ae03ffa2254124509248a7f422601138126e84ae04a5223bc0a68408512b70400445981031098c275b44f584e082b41111d0b44b2fe14fc8a7f4545015040a840a3f03de22318597e858205a382d2c1fbc8fd34242011e881f01ea422192152815370cba14fe848e46c72363d0d680d6b0380838dc0e3441a0450583d39543035b24679a33dd0ce00cea068381a9014fe8c9245470282c1e9cbd11550c0f71d19e6867a467b219c00ce40ce7034b034c81a940d1b034509e3c1f8e8572164a0196908b83175063f87c9d19a489a602df0138113ac664a345229fe14fe8fff03c0233787854d2e51f9687014318811e80d680def164d3ab5145533af42a333eb8200a124910560416046f811c08768123a1b26123a080285cc42aa01558103e0bb216290f9f8318811ea12250ee4597e8b4b1f972cc421e08e9f8249217311924894a5ad210efc3d5e0d9a46472323d86960d730318038c83ace065a431d10f08177e87d147cfa2d1965fc1de11696b2fe0902146a14fe8a6a062f0d690f3c42c193ca4168931fc11e965f431ee1c2500d43d6cd6ca107477c61b1c8d93435a035cc0e0207160715a706853fb02a915370da686c23d5e08028492453fa2a7858cc87164717a38c90d680d6e06b9836380d6c0d9a0c9bc38986b9835c8c9bc9b10d34c17310c020604177f0401424921c051c0c8704435a035b81ae60d8e06cb835c8123e84904477823c8b7bc2d7a1bdd0d4da9d43249191e86600537a31ad08f01cf40b2541a114ff0a7f42e6232491836060e075703fdd19bc0a560310238690e1c86b406b70359c0d941937097c26668f31bc6f853fa324909090d7e25f01d5121ad81908647429fd19bc9bae3426048e432d214da08bc124914fe8a4e3dbf058128e514174efbbc048dd60c92851b27a18647429fd149e0c8e537b8c8f82d42cbf82d43b6582c12d00853fa18c414a4323e153e8a7f4649228a90a228c66133c850a880ca1c591c5e86b406b7036a81c0c9d2e14fc87884282288d8200a1249120e048204172252916ee08a76cc50fff0fc30a7f425c02a3c097c097704bd04be13d5e06ca46cb2365d0d988d9a435a035ac1adc06b806b9836381b6c06e006f78383c1c340e330360036ec1bee0e17038e01ad81b7c06da071910ad0123c84300c9b879fc0b020a7e6181a993875bc100514fc8c9247ff90bc50a081d06428103c7c0f208f2643c32993159280c2b032d2d6140c3479ce1ffe42e6216ab0b7885c607fc077f81f200ff00ffb45a7acbf853f239e91494391a0b98c2cb45d990b5585ba8f7a84df2949053f3099c297a07fe07f701e10834eb2fe14fc8f1b03c403c780f220f2643c501db019ae0b4f8133040142e630ae8177e8c67051522899107404ce05e982f3c0a14882e44e9018856f60085739c905cc46492306c0c1c05d80304862182e6232491ffe090702420b2b90a1427410288a2899133c099b04cb831983a0c429c460d818381fe48bb30310a31190c128b060fc10a7e42e623249177e89d2032d30a4910e60f2642908f0f85cba19210b02426346190645d16761dad2140a2eac0bac0c9b0327032780e740eb2212c8791a13c03c6c1c8c0788078f03a181e4c878645a7c07d853f309a084e6427145250eb7853f2292873d509bc55e109ae0fa40faa07dba2d3e0034192184cc8c9f80d50a7e452507cca124ab2fd169e3fba1ffe07fc073903abc1dfe07c807d783f980ff042490f210a7e47ff909250ff887fe46190645d19ae05be059b82cec3b5a059243d322dbc08b8671a1ffe0568165fa2d3c83143fee0802848e42482241c847686b406bb81b8058c4222a08028d67036f020b9107635824370a37191ad60d73071381be80c8c8b3a164f0a7f454784be16b4806ca46cba1ad01adc06e006df41eb8200a1b481b6e09e74279220f8268c1425a9d4123908f02c2c435a035dc1c4d07fe14fc8a7f60d721ce01d5c0ff7476923f390fd887e0466f0295883b086b406bb836381b3606e00713107c50a94054620d8a100509080c7b0d1e212390c8c88f3058f0222910ae085602d0228e959621bf214fcc1e646cba35b81b7c41af423d018c40c8c8a26463d850a8200a124925f0193560eda241c09040489044522529106e76d2091c847a208bb3b686b381b280dbc12f820d8211e80c6241bd20e3828990a148484063d812390c8c8d9346b98e2b824921b850dc48d6b06b70363c1b3c1935424730398ab34124914fc8a7f429a025290904048e46c9a35cc1c560646463d828fc7b9c29f90a443d7a14fec1a7073f03b5d1c7c0cde028f343d8200a29fd83408827073da337814acd59208028492453fb062919bc0a561a1ea237c08e0040e020881d451d3ec18e048f222291aeec18c80ed0d8e5acca1ad00e02d2e609248a7e453fa3f1d0eb80fd347ef304184f1e051e20b5a2a58153c10194d0b21c591c5e8e32435a035b81ae60d8e06cd81ad81b3440e604a5212083d48847a029107b28200a124514fc8a7f42e6232490a820a3f029101ef10f648484023d07a90826886ca46cb2365d0d680d6b06b7036380dc00e33036001b500dc806b6070301239123cac9405478152812ee065a463f828e910ac082e423006e2c105e0837041d0a9e51454892606338d010177e8beb026d0d73058be3cee08028492453fa324925f0048e46c72363d0d9086b406b5835b81b3e0dda06fb038dc0e3406ea164a0196914ee0c7f054fa7c9d0a68094a45c38509d322f03ea08028492453fa11e011e6094a453b02a7d1ba486ea435a035b81ace1d764364020b910ac64da08008d4a46a5a1a990ce00ce7033b033cc1a140ceb1eb088cf8a72065a842d02b3c2d0c100514fe8a96054f04065342c87164717a7a910d680d6e0483836380dc006b606df0d6084174121024742ddd9ccc16056c7410050b98c0bf04e7213992f1240d4435a0359c1b4e30fc13a4820b91376842205f98adf853fa36381bde06fe024824be112f4097706cbab2b91adc06f63383047a205f89d2d1ace86b6435a035b81b1c0d9781730daa46d721ad00d7006ca06c904be02484381930c0692e1b5486d646d721ad01adc06b8038081c580e1c0e2a096b879d8310c29fd3cc6d9061a4c869443380339c1a8f022e3dd00ada4563be778c3d07ada032c35293a54352e2bde3b671db6bacc9f39061e83d6d00361f65021a0c90bb834351219c081148c93204021700c48c29fd15349ada0b00f16e0c908d5e133fa31b832941609e67c29fd19249cf445bd267982c09e6082dc0315831122e4a0b02d71214fe8a5203188b90d191e8a9374b70d7760390d7b87298a2343c441ad00d70070107151417853fa282c141d01aa807c1246172e8648460b0305c1834f91e80b68e5703a501dd01efc0f9607cb900cc807e2a3b0f1340554583101507fb68f0603ed4043a029a3129fedd01451e0cff6e080285cc6022a15500fa807da146a898fd806c044c0797230ad338415a07fb68e7703ad100fc581e1e4609bd008a19e68cf74338033a81a0e06a405cb27ce42e54fdb4200500306ce01f92804607c242002a3544c7e87c04467a113008b408b702062748811360b964795a2dbd06e50030f2ec29fd7ffe4006200aa2a687fa4c017200c100351f2cfee61dccfee61dec0feb801b400f2003a3bd81fd6ff6e1f9685ae5c870ee607cb3fdb9f913f308679a33dd0ce00cea035220029ffec00587d93ccf85cbaffe50bac3fb91ff2883a03b542e5d0ba8f9c2172ebffa45d5bee09e67bee0820022e5d7fb6897f02608ffc87f72ff3a7f240776476da2c184f2820de470d21c390d680d6e038081b59334cff3c53fc2e5d0c90bfdb4313031380ffcb5d107edaa99d16fc46920800a8d5131fa233d08b408b702062c3a11134ec9614fe852a0529ba3282d636428200229fd172e897f026081e0408080ba603c22f1b80a5406061fe00eba9c260eef946a811a17f24201446a3ad74419cee95208008a7e453fa2e5d190c0cd71351861e87ce43f7c44bf813040f023c6e075d2294c0eeca8d50234211307f268a7f46158fe6c1dbc899305338fe6909e8ac6758f10a4714fd0a7f44c98299c47c886b406b381b2927a43b6d0922a8d5131fa233d089c1f5d4248a19211a0e8d0b5d55219c00cec04b0068d01a880d640b9642e08194933480cba09d9040045cba19217e44051e1f982312c0c4c05ce03250fc7c0f38bf3245fb0fdac119eb5cd08d104004200a29f914fe8fff0679a19e919ee86700339033a81a0e0d1706878346c1aa406a405cb217290a820542052581484148e05be03b523dd97e70040c44178226c0c203d7044eda252c16e404e843f4227a8746084d804172b2b91ad48977053b012041ad606c00368011844b7c1001080404c807ff81840547ca9e64d48bf040c892c811f3ba9a9115b6a7cd467b233dd0ce00ce70675035680d5c06a41f8585ca85cba17441734fb0e172e8648428f0fc0d17ec26a4456da33cd19ec8cf743380339c19d40d5a035701a900b94bf0b462581898322429f9172e864845d72eea817963e7e0c8913ee0d5d0b9743242fb9118960c4e1f778233d08d0845a0200229f908188832044d010607dc2858c554d034e93ae0f5c214fc8cf3467ba19c019d40d07035202e59148e253245b93d70853f2b20475d40a474c670a7f466982a6819bc10195351861e80e2c8e2f435a035b81aee0daa035b0381858f03e7205cbafabd0ba20ba605cd0fb0c74649e7f04e729d2c2d58a7497cfb0a7e45cba192117ee26a4456d2eba80cf48cf6467ba17c80ce40ce7067501ab00d5c06a4032222e590cb87afe08028a7e45cba17317d369e7f1d19283a00ed40eba05d72f9dd0bc0084705dfa1111107409ca44d9014843b0c100114fc8b974324227394e9616ac53a48729c7cfabe7a420302eb9590226a4456da9f3577540cf6467ba2f2c0ce00ce70675035680d5c06a40322217291994648214fc87bc451f07b2853f2f9dd0a421dc208008b97420622eb95902a7021a949eb41a970a7f45cba19211ffe0ba705d501828182c0c170306030681cde075603bf03e380fac07f103fc23fcc173605d01e370f4400ed0bd3b426f0294c7b643e45480ca1c591c5e86b406b7036a80d6c0e060f3f8b1e0325230fc03cd2f5103d2410010922bdde1efe233cd0cf48cf6467ba19c00ce40ce706750337c1a0e0d32068d81a900818882f07dfa793914fc8a7f44a58f7200f34bd8746430335c172c85ca45b9016f80fccbe1e563c27abd14ce0a470f5d247b450b029fd74b20fd745ab0d7616c7c1e7f421e0359d1ad486b656582b2b90d680d6b06b7025dc090406be0373037481bcc0def070d01c400d8006d00379038bc12de8ae61aff04618248a29f91ffe08cf42342f7a1124c089a02270253c3a4430e8500a217210ce00cd706930353817fc0af715b504914faea29f91a0e8d0a43380339c19cc3d60466ba8388200229f908043dd5466b8782119ec8ce7056398c09351861e87b86079a5ee2219c01a0e0d321ee3a19e90ce40d1b1eca2660853f4124508d0bd49310f0cf33c1104ea1ede2341d0ce00cf30351080502344782119e6867a467ba19c00ce40cea069901a480d48f65e08008a7e453fa14e0151e05481eac8f5b919e6867a467b233dd0ce006720673833a81a0e06880347034c80d24069403520f6340818bd93466b82e597b288b7254fd1e4e09230ff64c602181815940fd742d635da8200229f908043d7b5ec1a335c1fec98c043030d745481c29f9172cbd7045b901f990a420ff64303384c853fa3dc91354053a04f707a4853f23ffc17ec0bfe46430291d295c1245414e24de09228a7e4467a11a17ac48d07433801a887ac08cd705cb2253d41c410015410782608008fff06930353817fc0adb53e69f1f853f23ffc19be8ce64f5b219c019ce0cd70679834980d440d4e06850233d08d08bfe52b504004467a11a11164089b08190a7e550c0d6c919e6867a4338019c84d1c8d1b33050492453f229fd1e3c8504160ca2fd85292b4b9466f029581c0c8d6e06cb862604d46187a135222b6919e6867a4338019c81a360542051f814881ee487ae5e8b87abd14ec053a04a521e9112969a3a14febd140533879a820029d6c158e103254309e8e08008a7f45cba19211ffe0500054d81538152e3cf142ea02ea8182c0c17060d0327c0ca007f845078282c141c0f1e43d221e6954302a201ad92103119e688b303382c58853fa3ffc79d0897e077383bac0f008a0f151d8eda853faf2e5141e0a0b05070f3790c90865103bd01f49e25c124514fc86485e68214b014b40a5b03b903de812540c9603c429f2115149f0e7996840045cba15440aa4ae5614fcba6d054501001172ebcbd44bf813000ed8ab9045fb013810d1298780d152a3b0785a1e1951aacf2214fc8a7f47ff83fe81ce60758077f81f201f240faf03ec03f981fce0ff20769aa8ec0f208a0a028303d2d1e6eaa181ad92626019e68cf6467bad9c030f406700673833a81fb48d4a035701a90172c85ca45b787f4c0b7c0fcf45ab0f1d81ff68a471640814841ebe8adb456d21ee908f40aae02b081210091c8d8e46c7a1ad01ad60df6037c0168516548636031506449e398f1bd30e279fe0b9889c7030103028d1ec16b1aeac3ffc121c3c6803e403ebc1fccb63a78a83c581e310b6391f560fb3788b0a5703e301f29e20c1dd01dfc0f0778830b074eb10d0706af1d2585438a7e877b83e280fe00fea77e50a7f432421400141e3c4a432881de80fa40fdf151d8f1b9e2426261d27429f974e285240f113c41452b81ef81f14b63a08028a7e453fa17311924bbf244bf01308130c04c4077383bac1dee077c03bf0f0610b103b9f428f029180a400524052582fd81dbe8771476d23c2913948cde06d5236b90d6806b806e381c581bf60e2a1d5f0b211756428da0ef09898053faf00917ec18a81dbe03b691e14852a04e5233781b548dae435a01ae00e2c0e2a1e020da1c779c32490b544ae677543b7c0785229f90a3c0a460290014901dbe9a26076d218c4590886060715264c04e54124514fc8a7f43242eeb90b620b6605b3839a81d4e077a03e903e9c1fbe092b04970a5550d448d4646a3a1a910ce006720673833a819be067e069901a781a940cf2069d81a080d280d4f067b8eedc1f9487de428f02a1c148c052002920292c1eb48f6f478da3fb90c620606066f0bf58732284d6026c03d1d753635b21e653acc545a8b2047762b6ba1dc798c08c93aa24c08e862ae76f287c407d32d8e94ee078e820022e5d76f63b7f456da2b6919ce05640565033981a96a69608008a7e5d5882a282bde3b67056da2b697598855806a5210310ce0084f035108000487c1001172e8fff056982f7815940bfe42062178808e8090f4597058c85cb217290b700b7258c30d0a06a381ac1524c292c53f434996b921a5208008b975db7a15440aa40f7a07d502b5d1a4cba580d293b654749ad8e86a52352d0ce00ce7035101ac17e1c3399206ca94e09228a7e43242b6390a580a5b072b01dc81ef60f8b049501258192c0a8a053f229fd0a3c0a870523014800a480a4b03d423d990f1087cc466f0181875c60f7f57eb0ecd80f82b99143188eb1009b00f3f5d4d83ca96b64867a467ba19c819d406a1035226379d9421a091a0c8ce70675033d81a8e0d2a0467a172908b404004206215614174ebe875d4bb24433828388200233bc0cfc06960699035280ae43b045d85a33d919ee8ce7067501a900b94bb100206223fd0ab00b2f15af040045cba213c10963ab7318104004467a212c081888ff42ac0158856bc1001121e8474020622e5d158e0ad7455782eb917becff21a4c8d27434a219c00ce40ce7033f033c819ec0d470467a172975d83acd121f040044259d1482002eb3115b68d4a42ac019c04f9a103219be8670033c033cc1a1c0d1a069301a800d4406a805cb217290b7488cf423422bdc1ffe0ad7551382abc113c84c8566f0474324f040045cba2b6d15b4855805578103115962eba1ecc84d673230b0758d10b071638ac7884d90bbf86492171818ee0c7b032d216c018bc323e17b64236295e172a592a10061e348ef253b90c5e4cf306804341219c019ce0d5e06a3863a10014341d1a168670033b01a880d6418e80b950a7f4649229e809f8065a4309062186d52640c36b429fd14ce09931b5582739746888f7051521b810dc486b406b701b600db809d35c5f04014249232490c62274b564a0196918ec3a771d3da23dc11ec082e44a52215c08540b870b430a2a451329b0c71cc142a14fe854a02a335be853fa299c132613ca31500a7e5d1ba2a2d074429f91dd407d6078b2141151dc2cac0b5413cf165c2323d0c488e26430a01ad019248df6038b0754c32d4389d334a28aa0ac4590a0ce00ce7068383579ae543bc90ac4630210dc0867081904914499b044820022e5d0aa2055207bd1886853fa18180a54d7421b54139a0800875203bd01f4852aa86a244370219cde1c21c838f421c839f421c83b1429fd0a7808bf3df10f1b03c503a1968048190200c26a84f943adc5b1c3b5e745a871656470e2f8249229fd1924b9e84443879fd0878087f06b3a35a90d6c8d6f435a035ac1adc06b8035f0366c0da20daa06e901bd01bde0e1a071981b901c2e0d9706df837b8139492f81cfe215180a740a77053b01969129485bc023c0256d73fe08ae564a067f426941718596088aa0b090a7f454fae7d473e2904244ef814d91b64124914fe8534083e2ca382e62142409a4851a45eb02f5c122e048402449a8f8200a29fd0b9884e646d5236ad0dac8dae435a035ac1adc06b806b381b281bd60701035d01b380df006ea06f501c381b2412f80d1e22d6c16ac0b0f1ce202a7d735eb99f05dfa1330133419f03aed04014249229fd192485c602a3029dc14ec065a44a5216f008f02c1f44ada2418105c88a7041f81651197c058458ed0a7f42e622a7d733e0bbf5cd40b290ebb41005092484810483012281294882e425602af84234124914fe8c925ccb875d93dec8481063f1ef3853fa324914d40534032d231f93514100514fe85cc46430e130727439755bc1a1c591c5c8e2f435a035ac1adc0daa070d038980dc80e17035b036f81c0c04e644e5220e86d16082e4284b8548248a29f914fe8b9743242e5186f5c38231c0a2e3990bc0389405b302d9c1cce075203bd01f481fbe07f414aaa3cc90d448d4743522281c0ce00ce706750337c0d3c0d4a034a033dc175cb5b20467adae81e8e845803f5214e83df0a0ce02d50e0e80d68d962092286484dbb216880b5438e645b302d9c0b6807f403260dad83f54e4c90e2c8e2f435a035b81b5406b60f6504e682e62deb870288baf1c958e27c6ba0e45e132c0c2704e5236a90dac8dae435a035b80d700d670365038580e1c0e2a0f6507c200c428c8b4819831dc61b429fd1924b8fd435a0359c1b160701070b07b2809cc86d646d7235b80d70070e07150322d6d3c0c77032d267f50a741ef84ebb21178117c242e14fe85cc46d5038681c4c04e644e52322d3d948bd3063b835a90d6c86214312235ac1adc08d206dd8385c1b660c3644e937258200212457158840a040b0236811b6046e075503ac8100e073e4487a1a010d0286824683219c00ce40ce70675035281abc069003490351c1a5418e802e522e5971688648438b238bd36ec86b406b7016a81b540e26070301d4113948b7f04c50da2c0ca48e8b465d8197050bc2e5d6f5c381442f002eb915660ad745ef0adb820022e5d70d837ae1c0a2e250713e38a142a8815480e5862ba70e0304471330b5a0f1a063044e728b0617362e579c3da1ad05b1c0768075d388a84cb0309c13948dab436b235ac1adc0e0b06f501c39a5dc29f91d7c8a070c4c0e20c0ecc85aa62630a7f4f5b0d9c06b6408cf475fa11600a747be2080285cc46d5013991394883a026602f4c17ae09961b86b84b853f21ce80ed48a8a41d10401453fa17310e2c8e2e4717a9af00d680d6b06b7035dc1b540e1a071301b901c2e0dbe0703013991394b68b0284820e80888842a028e2146918f40c77029d02efd17a6671e0b5cd766192485c61c1e013990dac8dae46b701ae01bd4070e07150322d18ee065a43091a8c9bdb8e0a1c13c10050b541d49463d861c41c4c8e2a435a01ae00dbc0dc706d702729107404cc041721424085414720b5cd64a1d360eca43f10c1116c7416886bb20c8f471521ae01b5c04e64f1a016a0168e076803b501c780e7c0ece626705cc5c05813991b548dae435a01ae00e020e2a6d111e341c0421ad1bef4100509248a7f42e6232491ace06ca036f0371c0e0207060f6502efd18f42c844713a38a91ad606b806bf01b380e340dae04e5220e8105c88570215017e93e4e851c461901518151e0a760284a286c0cb4b26004a52264c0b78660e080285cc464921b441b5406f4070d038981c6609ca4645a20e818f40c7705dfa19690e048e064703a1c111ad60d6e035c035cc1b7606e4070b8365c1b660dbf06b907b28105c842a1ba72264c592809d21bd837b3820022e5d0aa407d2316b05c602c2030d8623c29fd0a747a0e08028a7f4649218c40c5c0c5f032d231dc14ee1ef6435a035dc0da20daa06e90389809cc89ca4647278d0107405ae02692de3c105c844448212b2c111a6236c44ef8a9f8200a173110ae042a051d21b911b948d6b035c01c081c1c1cfe23f30a7e453fa32496ee68631031701ea10cb48c77053b87bd90d680e260647216b8148c1d8a09248a7f42e6232496e9e04e646d5236ad0dac8dae435a035ac1adc06b8036501c041c2c071a037501c381c54369e0645a31e818ee0bbf432d2184833fa853a0ebb2b1f812949d0344b3814d8f7c4db55ba2c124914fe850902692146918540536053b07508663417311924b72d04e5236a91b5686d646d721ad01ad60d6e035c0359c0e020e0b06f501c381c541eca05dfa322d18ee065a430934bb8200a1731107436f545e98133017ae09966e49053a13f50401453fa3249118c0f7f5b86a1ad01ace06de06e383858105c85090215014710a348c7702a3014e80cb499fb59302768070dc29fd192486be0362037981bde0e2607198322d191e8c77063d816b80cb48b761930229b808f808ab1649277a1161e86f246b706f68200a29fd0b988c9245dfa1c050e048e07438221ad01ad606b806b981b441c340e26071981b901c2e0dbf06b90322d105c8c770215019696d7605090269214691854053a338f04014649231e859088e264713a38a90d680d6b035c0359c0dbc0dc7038301c681b5c09ca441d020b910ae042a02fd2147118640509432d2b2507bfc2e5d0ac80ada42f7059885cba16000ac429554351219c01a64069e06ad015f15072166208028daa46d5a36b90d680d6b035c0359c0dc20e2a04172322d11ee782a14fe85cc46492323d6d160c8b44e5231dc18f40dab432d22efd1ad60a6a03090382c0e3405ec458f999e82e6218c4099819ed19170b9745bf015880b9486a246a3a19c019ce0d37034f01a5031808b0b1533a17b856d474b1374c337d19cc8670067381a881a1406b06b8d0cf3467ba19c019d40d0706af01a91524c8338282e8e2a435c036b86cc284306ac908f612b709ce427329d2c4e920a7e42d401d81147c1d860b503b2e0b988daa071302739191e8c8e45eb1240848702d2c168e0b4f1b25b63a82e30584853fa337820328fde47e9a38bd342c8d6e035b1e7f9ac90d6646b14854a6b3b07044c31235cc1ae479fe6c6e07e458590fd39aec83f1d5fac0a7e5af9a79fd6b24043c043f8359d1ad486b646b7a35c91fbc8fc7435a035ac1adc06b806b989e510d7c0d8e06cd81b981ba40de606f7838680e200e3303720385c1b2e06f20717836fc0e0812f805730d7940f6485091af4229fd0908048e423c0b2b914ec0a9f5aff028dd3b940c7f032019c7853fa173119248a9f4ee5018850c340c33032d22efd1574774e14fc98620df983f793b2420fc4ec589d2c09cc87b253a4828f83de410d810cc103214fe8c92564a011e83c00865a42a3029ec4c92acae457714ad9ac935d59ac92e018c310762c3b2464a66b32d62a3cfe933e1c5f05ae5c0305ac616505aa1721a61c5859c226cf04ca8a453fc2c1d60d4351ce92c19c019ce0d07549718e854931e3b0c8d28d54c9b06600cb51a09282f05ac3aa305ac0f3e9d51853fa1731192485c605350c7050cb48c3a061902efd0b0884cc3515040042342233d11369e4614fe9eaf1ad204fb50e2c8e32435a035cc1ba40d9a3d510a7f471321c510d680d6e036501ba8f54429fd151e12f84f5799d786c72364d0d680d73038081c581c56525e3cfe8d67435b235c90d680d6e06b983868f37c6628123e89070a4085254a4bc10051074083709e90401420e020e8091c85114242050a853fa11e80a6835705a5ca1c051c0c86b406b7036381ba40d973c0104924d0485e8433ae1566091d0a7f4f578d2e4282e99d7038a24be0ee1c100514fc8a7f45a5816a0168e34b8440d810400e628e3e47332d44509bc35335a5ca1c050e048e064703a1ad01ad60d6e035c035dc1b1c06e006e9038980dc80e2f06df8d4e06a34854a025f0222835868631023d028993b60142a18f60484146f0a7f42a302a3c682033af676d0a7e453fa6824282e9bf34bd0838990e288e2a435a035b80d7006de06e381ba81af6088a425f0d4690a8c1ac3423d066a9091c85160a150a7e453fa2a7d34f68c7b0242028dd091c8a1a0a130e47430306824282e9bf3550785e841c4c8e27438a21ad01ad60d6e036f0371c1bb40df606ff81c180e2c0e37037081c680dd434d61a76229fd18f60484051baa90d0a1284e10318811e81454854a091d0a7e453fa173119248e524285028f81c9e847a0cd52b2d15922054a0270813300cb4848e45dfa31d818641917459d85fa853f229fd0a8c0a8f1a66839490a140a3e0cd50e4f853fa173119248c7b0242029dc091c865a423d018b80a12051c44d902efd0c240621466322c6ca5e417b11574705631261732687a8ece47e521fa9696434ae1e3706060d04861c433aec11a14fc8a7f426f02318693c0522051f83d691ede8631063d8121068d286464547829d9a234173169008c0605ff82efd0e02870247032381d0e089862435a035ac1adc06b806b9836381b360dd206f7838cc0da80dbb038e0365c1b660e2f06f7035c825f0ce8e3412141755078675c1c4c8e27438a24be00d680d6b06b7035fc0db00dba037881c581c6e06d206f38382c0e3406ea06f531f9863d8121068a48e264713a1c511c569d45435a035ac1adc0d7306b381b280dbc0dc706f581be00dd40d93097c028dd67d614260b98864646472317c17fe0bbf4381261891ad606d4037207bf051d412491c4c8e2b435a035cc0d940d9304a5211e02474173162663351460302ffc177e87014381238191c0e8704435a035ac1adc06b806b9836381b3606d106db01b801ba406f406f781c241c3407100713038cc0da80dbb037201ba01bee071c06cb836cc1c5e0dbf06f7035c866f2b3fb03b32d0283af429fd19248a77063d819690c5c191a14fc9e3a451f818c45efa1d860d4c2eba0d12868a43380339c19ec08cf42342116987441168429429fd25f0186257bf8ce8c13a61efc19eaa151867d6050919ee229f90a4433b659b807ac8200a18c408f41e00024722c3c08540b27441d882e863b02e1c09040646424722c7859fc29f91e349e00028483c3966e00a3e1e1f0a7e453fa2a7d675e050919d60cec1678a0f0e451f03c3d18f604840a3908cf445b18fc82910ede8249232490b8c33b504a5211e0091cb3544242016f016ee053e430b0333c0b08311a676429fa14fc8a7f453b028fc0a443d3e65cc3c6a0c62047a161c06468200ab8bc105c84d10215013c9091c8c2b023c1c118249229fd1924b398054fa29e80a78065a44a5216f008f0cd5208028492453fa32490a8c1de70417210701076048e59c202c3c164e85924645032fc39e8065a44a521868f7dc124914fe8c9258eb01208090809d204a5226e814dc26b70cb50a7e43c623b2d0fc88b0e097c0754566deb2a263f50484583d0401453fa3249153eb35719ae820b90838083a0247212080908053e42850329818ec0511063586468200a241c10ae0b3e42d0231ed63e429f914fe853a654704014ef9095b85bd2c2482002124914fc8a7f464921718661487014381238190e08a747435a035ac1adc0d7306c70366c1b6c0dd206eb837980de80e1a0388038981c2e0d970379038bc1ae40c8f46472cc381f3c078c477783b2d0fc892f80ea4818f018ec1d514eb3831ad3cfa0f574330032f8197e0a9f4310a14100a700c3644f5014f01294858444a58b09054f28f2f42010226c3b4411a214fc9a0903188cb9478d4c4ec65a207e4478d21d995c8699dd0df9a79f465f692f84246024580d949ea42f470a7f42e30cb8d65c813ed47132389d0d680d6b06f581be01bfc0b0f1973218c408f40534053502c99164e8ae716f70a7e429107ac99708a7e853f2cb7d36ec0a3f1edd05c609f6a38991c4e8714435a035ac1adc06ca036701c680dd40dea19360584853f2675c63e892f815078c8bc647c149747132389d0e288e2b4cc521ad01ad60d6e06b9879f40db006de0378837ac1bec0e16071b835f80d9c06d206db81b841b9c0de7037c0382c0e3406ea06f50364c13a60ae6194c2c5080f188b0e195109e38147e1eda09248a7f4649215180a680a6a18e0a25290cb4848229c90492453fa1731192485c619202b90d0b08b25e19362151864f206214e7f0c9ec3514065a461b22dd814dc063c05f707a08129488ab024102bcd0b40858e091d0401441d099f82e623249598a86620575830980ae80478032d22efd091c8592459b99178249229fd19248a9f593001969199e0a7b0310a252915d60aee594f0b76031726b1853fa173119248c2b0310ac948153e84f257178333c09a28baf186d0492453fa17311924853605358196912948c760667030c83514848205dfa277817ae0b3f4eea048e853f2c7e83c641c591c5c86b406b5836381c4c0e170ea8a323d191c9e7d13a2a18f018ec1247338f05cc5911a1c590d680e260647a3239282e063c03c622efd0c60c7ee292e8e264713a1c51331486b406b5835b83cfa0d7f036c036e80dbc06f1071b81b480dc20de7070581c680dd40dea18fc81e3163f68a7f46492c8190a8cc70e09248a7f464922a7d4f1c0a7a029e014280cb4894a4477ac91853f214887abc17185c86b1d602c2227498d6429f91d968eba076381d795c86ade80a0ba38991c4e8714435a035ac1adc0d7f036c036e80de20716071b836280da40db706f381be01c16071a0375037a80a08c6ee09248a7f46492c72d0a8c0a7a029e019691294862e061519858249229fd19248a9f4535814d812949e360cb531c145351d528249229fd19248a9f429a029a8f78429f914fe8c9242e3023180b08b16f04e90c6b01d7eb18c451f878e90ec2ac944cf30401453fa17311924b19a461d073f862ac8c33030d02efd0cb48aba053502dd80bd89de8441f099f853fa173119248621461301850177e865a431e029e819a49f0b4e0602e1c2304124914fc8c92422e0233d19e68670034b035280ae40a3f0f1d21d8559280631063d8196962ea06214669215d0170e1cfa12950b9742e6230b818641101582a8bbf8200a124914fe85cc4649213a8185606214617073f862aa854a18ab0274c09e489e742bb02ba8107c0953066302ca90cb4847c461926658ee005cc853fa3249629e0ebf4f9b81868cf6429fd08b808cf4679a19c01a2e068e04e78c4f009f08760429c0299c54fc29fd0c621e00423d0ac3c0a8c758a0a4429fa1ace86b64c3881ad01adc07e44713038bca4bc1818613c840146492171861640ecb475d03b1c5c86987116f406824282e99d707132389d0e288e2a435a035ac1adc06b806bf81b601b7406de037881c581c6e06e106e70379c1c16071a0375037a81b5c0ae618598161161c8845c075fac3f161ec8aee02bb020dc0c429f370417273f80c341de7371b040142e621399139c89af04d718ea8200ac3bc0c429e570615878a93d2220ba19248c3a030d07cdc0cb49ddd05bb1de882002124519be0d074e8d04004248a124914fe864846492c269089830bf0467a33cd0ce00cdf068381a581a640d5e02b90c14d0b7c05c202e0824dd0ca4894b044d01138196c094a420623af90cb488470615829ec3514991720850a7e46492281c0a040ebe475fa30ac32529f370eee818855ef02bce5facbaae14fe85cc58522c251097c04420cc50762c09cc89ce4d258323d191c8bf2325b27470ceb8a83c25f00c474b03b08383f221d9930e21e7f37e730940765a3ae81196b07e4a7a8cf39845a38190e088d6e06b98365c1ae412f80f3f9a4b8ceb8a83c25f0308346b3a581c0d6812470c431e7f0ea8a66281b1c946d541304914249229fd172e85cc4324232495bd018710d048675c282e8e26435a01c581c6e08cb4679a19c019be0d07034b034c81a9405721829a16f80b8405c1049ba194912960cb604a52196914f619404c8b830b8177e8afb42f002b185d741001080285cc42bf22be9185c056105638188524ea840c4613020bcc6b479fc25f06fc2080084914204010241116044604470223c0890049a072d01cd8100c080a024a0bf510c0c302842d102d2c0b500b47039821c790e6498710d04879fccdfcbfe01cbc88cb4679a19e919ee86700339033a81a640d4a06af0346c0d4206a40c7402e595f860b9742e6219211924873042dd232d819760cba135d81c9118562f9b0399216a8279e1a090310a505d185c0e26457da1ad0158c071605d7219690bc00c32177f18e85f870a7e4545829f919248e5e4465a281c0a040cf3433d233dd0e488e4b4338019c819d40c2b06af01a840d480b9657cd8bf0c0e64873042dd216a8279e0cb609478505d0c428e26430d236d85838b1c5650c29f91c8cafa045a5814105f8e8d5e4358219c019ce0d2606a589e3d7e2c63a05f7e232e15b68aaf537f064845cb217290b70567a14fc8b9747ff833cd0cf48cf6467ba9d950ce006720673833a8155e0d4a06878346c1aa4068a034a01a90175ca78f056d22e5917cc05b80270218400a840522135d8992853f21cc15f2e85ae0292071e85bf015880b94907b15f505cc577ca2fd8180c0bff05dfa1c050e048e064703a1ad01ad60d6e035c037481bcc0e330372037dc0e380d970379038bc1b7ebdfa3cfa618a5ef8397a18f6191a14fc8ae617a6014117bbc2dd8ea94bdcd1abc8670067988cb8c740bd6d185c0c3b061b8bda0172c8b6f0577a2ab84eca232e14fc8b9743512351d57588670067382e680d10068e034501a505d5e2b6e3c7a0a7e453fa1921192485ca45bf017040e6486524ca0232d80cb48a77051f8728853f22e5d0c9085a805a381c790e6492f802820233919e6867a467b233dd0ce006720673833a80d1c0d3206a50354c1abc0d1b034901a841acc06940352063a05e0c2f23057d215b1171c05c10559a2f2c0bc8065242a1065e85cba192119248fff056302eb95e142f0e457b02e4d0b748cba065d8324c196c26bb030c219690e4890600d09872882bf265010a701f3758630c1f061581c91131c276a0c908c92461702bed0afc856102e081949196c065a430d0738d0908758614fc8b9742e6239790a0808ce4679a19e919ec8cf74338019c819ce0cea034401a381a640d4a06af0346c0d24068a034a01a904f1e18e8175ba16a0168e071e43992b7a034121417471321ad00e0c2ec102b621584158c0bae42f002efd0c782ec64617030cc0afc9d6142df2bba8310a17e9185609a61631872485cba2acd15a405e602f202bed13b40c2e0392230ac310c29f9172ea765456d217293dd029bf457b017980a820a3f135804e08f650ba6c0802928f0cee86c510c428e265683a1ad00e2c1d3744cd0735c41741e2108741d8a080285cc46492ba085c8c86b4038086c511c4e8e2a46b581ae00da406f80385036b8139ca74b05e98185909a4862e03308108008442caa14fe8c9242e30735018540c8e4d8a21c051c0c86b406b7036a81ba406f406cb838bc139c865a44ef81998153e9f080b09040142e62b9190d6807010cb386c511c4e8e2a46b581ae00df0070a06d7027392f120bd30417218590840055c27a5040149478659c33ba1b144310a389d1c54ad0746b581ae0156e0c5f0705836b80bd8978931d30e2616d3218b8647cb364118c2de3453f225d80a080873171b21cd00f880a7e42c10b7f960ccb66009248c9242c10b8b50a5c0a5f33630401441b9efd82002124514fca76a13a389e604d7e06244623a307c185c1380471321ad00e2c106b170721118111c088f03922392d08cc8cf3433d219c00ce4068e068d813e10a809aee511a2d94453f21e8908b808cf4679a19c00d1c106e029103dad561e3d5a121c6fce37e69c1834470b4707eb2b7a00c488c4756f9a1ad01c4c0c8f4318814887adc17311bec07010a0ba389d1ad606f816f3217310bd00bd239490e1a5666070e85dfa17d817dc66ee08028492453f232495b4285b105b502db80e680ea603e203e98093c0654065581e3912ec2dc342180b3b459fa2db703122311d5b4c86b4038081c4810e42d074e4c0b6a0767cb6f559da9e7f0767a16a03130872e14fc8f33450383ef95b6e85825b470401567e81891188e8c261683a1c050d680daa06f303898139c9ce0441f02aec2bc420b911e670260b988daa03849c908f3f8b400767cb5dd08602d794f3f85ed85b2c2d9816ca2295d379c3a484f303a6e0e5427981cbd2d8d43df03e281d8c858202d40626107449da84e8e2798135f81891188e9cf0471321ad00e2c106b02c08739c5afc07de5af5040045cba1548154c4ce25a003b2a0f1227981e2f2d5a13b509d1c4d7e06244623a73c11c4c8e274715267a80d680d6b035c05ed80e2c06d206d7016045ab6078a074301e201e360e4603af2741810e4b4024e96b32208008a7e46492295c0e540e92077301ef81f140f8e032b01e2512ec2cf742c10b3b41e56853105038b3f40c488c47460f830b85a52843604330103119be8ce643380339c1a34068c1698a36a91b5c86b4035c01c041c544e0209cc89ce44d30262809dc84ec422709a68274410050b9887c046130b4001d8cad074380a1c090d680d6b06c7036a81c4c06d4027322739191c9ce045f7826280840081a0417876cd146609bb44f5078c408d088cf4227022dc08b440f60b98938045dfa38a917de06b806d704e682d406261347c16a0763438690e1c86b406b701c040e24b38e59e40f52431889d2d3a66323e0e02a747435a03d491c4c686a39a80c8f46472b36d0e0286b4070d07354623c10880840164a0b9886d6038a01399191c94170cfc02fc832149d15323064a61ace8d72435a035cc1c340e26038219ef86b3a35c90d680d73071301c10a0bc1ad01adc0701038a141782e6274dd2e7a70662de2324a080284924238839f933541d1a0b04a8ee09248c9245b5016d81eb6863154850c4749e781f4535fc6698289418c4191e99a6144f0d731b9706b64f381ec88200a4d04249410050b98855405550ade821a264b823c095b848d21458513411e960fc27290a18146a4ea21eca164ca1ad00d820e1a13ac27670c7841b280e2c2758532198f0841d04d0853fa1851629c2dd960dc29fd14d40c5e144d06b406b7036a80d6c1e7f09cd0492453fa2a7d146e853420f90a7f466f01818645c2e5d17f40bf7175d0a7f4e7a1d548249232490cd0096e0a7d05cc43002c7282e6231190c488be706038bbf8380a38190e0886b406b7035cc0d820d9706b907b293ac48980380c29fd5874324a090225be131c1382107428aa0922ac5a0c910b9744d30137109c08bda33170b7f02e017f582002337c0d1c040c426a09ef85352122823d029fd19bc063102d702c9d1bde86f846f9a1be90d680d6b035c035cc0dbc0d8f0713836981b8c048e432321340144e85180a150cdb0336065a853fa2a7d144c8a2e0a1505cc45dfa7be8304413e0725c173119248c26030a1df9824921b280dbc0dc704a521425207c339c1a969e3e115426684ef4213d111dca88a25f0246a0da806e40f7e051a855d059493ca280c853fab03d19bc2a7c14a4829f914940fb7075b81e1151dc100109228a7e55cea1028102c046c046d0237812640e3b074903a981d540eab075903acc100e09270c5401cf91514afd614fc851e05250ae8875bcafcc297a3ade14fc8a7f45cba2958575a858802a1028fc1d1cabd145fd82abc4eca0adb42342233d1a4c8d274695a19c00ce40676068b833c81a360d3b068b022790b18898e05e3813b109c089eb09d12bb305cb217290b7005be15daa19c01a4c2bbe03a8216b018f604840647238990d680deb06fb02c3859fc2e5d0c90a76b05bfa6b582d6031ec090805a14f1e0c8e832423578acf41a891a8e86700673835280d28a6fe57443a7a0d448d4646a3a19c00ce40ce706a501a480d28278f55dd0a7e451f814881d1cab0f1d17040045cbaae410aa2055203e903ea81f640ad74693219c01abc18e830f50400453f22e5d55da897f0260013040e420741077301de81dec0efa077d81e040f040404020302e7c55e08c86028f02a280a840a3f0292014880ee08eba476f2ac3c1ddeab3615a121a891a8c8d474352219c00ce40ce70675019f81a0e06960699034dc0d3c0d5e069d835481acc068a067b815c809c084684467aad0d0922864847ff8249816e404a602270a96d11fc0b1a43088161915a6065e032922dfc0b3486642c111f5d09230fff05cb217290b701fd34338033cc1a3406a80234280510c2013b2565e0b9642e5216e03fa6862c43380d578248a29fd0c9086a246a321a910ce006720675019f80d2c0d32034f0356819e40d1b0356033dc0ae4062c5579011a1192604ec076da2279141c0a67049309e3811fc283e1de504014249229fd0b5c0631023d061c4191e8e264713a38ad0d680d6b06b981b281bd606e1037c0364c25f0048e424081210120c094a4587820b90a681d6a164f0648465b862c853f229283c242acc56dcaba518940fea07f9a9e685cba192154088c4b0627019381cee075a07cb03fac0ff405ce0c4c09a3c08008a7e43b521478147e0a4a029103dd90ffc87b05552a211c080404004c3d0aac85502aabd05cb235190d488672067501a481a760cf702342233d54b6084e54cd040145b782dc80fd085ae0c38818c44d90882e4f3c2a900f41412b81164149b0467a33dd19d406a402e5217001fb685ac063d812113b9c10010922aa944f5b010310ab02a61154d0829c126eaa651a0f0d464352219c819d40d3b067baa628200210050fd085ae0c38818c408f41e784713238ad0d680d730f5b01b281b26040c497c020bc33e0123a09228937422d195a855982b1c56bc52f43ff4505d1adc1c52080084915537a19c019be0d070206224dd08b405c233370491433c033cc324e88cf4673222dc19ce7a120ac4a96215662b5e0ce00cf3069d0a95c2344226816e408ea023422c59295c19ea0922894f02530b1785bf059882002156008301632155e2eba19be8ce643380339c0d4406b005cb2a7782e5435781a8e0b9642e5212450c908b7f02e0189a8c151f278647a2c991c4e8d6b0df1049144a7812a02774100152042a2c545a8a5550d448d474352219c019ce0cea066f81a5019ee27ca081929e408010a7f452b2a0986158299d3314100119e60d260234220c856bc173117ae158214fe8a0e03cd21318113604684cce89da8e7f88cf8248a337d19cc86700673833cc1a1404684c4408cf870d21c390d680d6e038b01c500b58525e092284684467a2268faec100114fc8a7f45cba192153468a0b05070a771182c0c17030603068193e079a43d221170220288cf4563833cd0cf4867003390337c4d1c8d1b0206222680a64276e0800a90214688103119cca9df4d47060a53b90ce73a7104914af1864882002a6cc52aa29ca14ea074951a0ea9d11a15040046af21ac10ce00ce70693033981a96040c53c7a6af94df074951abc86b043380339c1a4c0d4b13c78a6fd15642b6e4f242e5e172e8d074685219c019ce0d2606a589e3c15b69ee805590bae820022e5d0d448d4743380339c19be0d4a034a09e3c15b68ada4f7402b1c175c8ab208190400453f22e5d0c90a951466fa19c519cc86744338019c819ce0cea067981a441a4c0d3a0351034cc1a1406b0034e0233d08d0845814aa89a8d31500cd70c742305c0c180e6f03ab03e380fe20b9b07fb21da152b4a978056ba20c94bbca560248c2b4c09228492453fa22dc08b8057c4b04024dd0f488ab342df02e3c322a0fd744a5812980b580b174315079e11c4c86b403650367c25f0094a4241014f04b7c124515b48af7045b861942e4412450c9085b205b305c88200229f9528e294914810103151a28a4a1fdd0a7e45250ff68200229f9172e86485469a100852048c16060b83068193e0e6f03ab03e380fe205d0149282a280a820a3f1352261e819e68cf6456da19c019ce041a034401a380d1404e044d5a117027c429f914fe851e0545028fc0a48052204df861e81ee4876843d72a42c08d0867a467ba19c819d40d1b0352027680b94879a453389e3816fc3f5e08008a7f44190226c15ae879a453389e380ac43f5e51eca8b513c7a35291a968670067381a881a1406b00c74081985cb41001092286485473a16c816cc05c846a3a1a9119ce0cea034a033dc15b6883208d10400453f22e5d151426a44c3d033cd19eca765456d219c019ce0ab2020d035280d140bae45f304e08679a7429169c100151981032518227cd4338035281abca286172e864854572a2d451828c1703060782119e68670069928a38248a9e3d1a948d4b4f25a19c019ce0cf3035101ac008d098e83e3d04914324216c816cc0fdf02e429a6d3c7c9f350ce00d3206a503578172e864854498a285182e060c022d02b1c57dc1001172e98e81352261e819eca765456d2339c08500acb034502eb90bcc13820922864845b3016d008b40ac715f504004248a29f914fe8648449b0295c0a580a5a052d839580e900e9303b903de80f880f8b03e303e4c0f94092a024b0325819340f7f428f02a28147e0a4a0292014881ecc87cc43b121ea119bc277b1416a2bfc4f8627c8141c219c00cfc0696069901a781a940d5a02b909e3c50a6040c422d02b1c119e8ada4f4e8cf682002100514fe84020417823f8507c0f8642d6031ec0908278e4647215280a8c0e264cc521ad01ace1f27442b082e85cba2df80ac4059a42be217c0639410010cf00cf3069301a88324e88cf42342172910640af715af0400453fa16004f8627c813f001f055000a78f45fd835290ce006780679834681a4c0d3a035101aa01aae046842e529ea10c5804ea0533822794f1c0558020c03e1915ae85960b190a7f425f079f44d581ecb0c7821c051c0c86b406b701b041b2e9d6208008a7f53f7810310ab00adb53b281a5108d08ce7044d8351c1e5485ca453389e3816fc3e1a08008a7f4423810084f9a867006a509f8c1e548c2b0533899e031249f5d131c0aaf4fbf05ae4f310400456da9d941a5688cf433b010981a2c1382172e8bae456582b691a4e869443390339c19e40cf6324f0400467983498119e884e15b50a7f4505828381e7ea7a31e550b97466fa33ad0ce00676069301a800d4406a605cb29e3c0b748adb4557a79085af09ea5326e8d67435b235c90d680d6e06b9838981c5e07044e0d27184e290b9747ff826fc4d0685e10c21040053ce010314eb6889b068da43d423441350116608cf4e7f84f6935f89d1c188ea76631e10d72481f275193b60bae8459840c8f740bae93ae8b978249229fd18f6048402d6032391c4c87144715a1ad01adc0d73036501ba81b2612f8024722a7d11de992a0b440b4705a583e190f828c7b0242011e8191c8e264715a1ad01ae606ca06c99e9e82fe1ee882fe1eb793a389afc188e905e4e859cf085cba33cd19ec86700673835280d280adb45fd817f05d7413181136275e12a423ea080284924f84063b811ae88d65357094a86b3a1ad90d680d6e070d038bcc7845ab14d86273a08029a2b0b992737192520cd081905cc4623a18910bec799208028422047905118200a5ab1139c8997042f082e864929cad0e028e06435a035b81c340e2607178311d0c488c8f4647232f890ac17314e0486b4038b09c810e288e2a46b701ae00e1c0ddf2cbf0c8f464724b5c4e369c0d188f05cc42b8a9bec2b8410050e028e064b3396508200a9c090d6806ca038b04be04e0c8e2a4715a587d0d700d7306ef8364cb08c173119248c8f537c8c8e82e62376c1c4c057142b82323d191c85ea02fc0bbf8318031789f3c173119248c77063d140e935f8311d39e08e26435a01c040e2c18f01eff0a5613621bf38200210c536dc10051b540ddb0273215c50ae0885e31fd0d6746b921ad01ae607042de1086a08190c9242e309afc188e86244e78238991c4e86b406b581c040e2c06f806ff063c039fc0b2643308b7b853fa1da914ac1b54348918c1326f040142e62265c0998635a24d219dd4b079f2e85ad1b76820021245088c088f13b7061a13f726ac20330bae43292352d19ce1ac20c28331a09f026ae158e2b6a08a008bb105d07164717a1ad01adc0d8e035b079f42180428e0b0498da0b047ada092486ca083e1f278479082e82c52163116e423ae3dd61a8a09228a7e4338a33990ce40ce7068f03428126e88b6053989f28c3d20cc8248a29f91a0e068e049ba29cc116c13e219ce339a14fc8f1a429207668248a192114b604ec1e55040045cba1548154e0f7a03e911fe853b865a8200a38691c3686b406b58359c1b6e1f21105d040142e622aac1f6c263d4efb274b86f346320c94c22a84adc23dc41745850b2cc2efd099c0c670bd9040142e6218851c348e1b435a035ac1ace06d806dd01c041b6e09e7427a2274d099c099b04ffa2efd136c20ba14943a1a08b8233e4c8229fa10de103214ec252a14fe8c9246e98386c153e8ccf0c430e1f46b98d8785250f178215088a82c088b4c234410050b98855405558af2843907c44fe8c16e85cb461e815b49f9715b70a7f42e62324949cc2532454b02a780cdc0cda1306a2ee818360c1e073701ce01d560eae03e303eac0fe00f5e45a78264c09e48db646dba1ad01ad60d6706d58386c139c9ecf4218079fc15fe17b610740ed292a5230ac4c120b4f4bdd072e074d03df80fa80fb607cfa1ea920328993038b238bd0e3086b406b701ae01b540db60370095391b7c06da04e5213c908f409d34288a1358285497941eae8fcb03e101cc41fa40e9f04c98961080cc100509248c9252e3a297c0a600e5703a503e5c1ea489930279236d91b6e86dc435a035ac1adc0d67038081af01b5606e20c94a27290a229e7f0f650215811ee11124b6425b344c983d4c1c9c0e8b03d881d181eb607a807ad040650e2c8e2f435a035b81b5406b6070308d34c94c96a52cf4100509248449044b0251c0e7809e7480ca51b46db41005092488df0238812881d6c0746480ca14450e2c86b40dc1040142e6232494b08258646278314c0f628512437021b850dc4a0f1035a035ac1adc0d67035e036ac0db809ca44e7213d13cfe93ee4afa0f5b203307164717a1ad01adc0daa12a721ad9232c10054ad0847a1090879fc139c8daa46d5a36b90d680d6b035c01b781b6e06e106c9013d10a22891a422a067c0285429f94a9c86b4038b04065206a0734075301f101f4c0ecf425d08618439609ce46d5a1b5941f08d6b06b7036dc0e1c04f4431121150186686b208028d7706d5036d927fc32491cbc07de074d81f000f9c0fc6072f83ef80e9c0f5647cd83dfc0cb4899305a781c591c5e86b406b7036a80d6c09ce4f3fa0fb82e6232494a568c1b061582d3c4a4a3eea4a400b4f1292094941f7487c24a2f24dc463b05cc45db03e7d49b889ee14fe85cc464921838183c0f5e4310a299c1326888a440a0b4f124903d5d0e620e9f04c98100514fea49203e083e781f940e9e039803d5d1f960a67127ca1ad01aee0daa06db08f90139489ce4f86813d110ac045408890a7e46b381b2849e821d21d970a7f497c079fc38b289ce46d5a1b5941f08d6b06b7036dc0dd404f244fb8a9f8200a29fd0b9884c204c30261c1ddc8edf44e5230ad138412491924a4cd4297014c01cae074a07bf03e5c1ea487c044c9830ac09e4a29344c50401453fa91e848fc8c2b1249215401cb4072e074d03e9c0fa807d6040f820980f548a6704c9892ad1c348e1b438721ad01ad60d6e036501b601b6e0d7a036b0929d3e1a09ce497c0444853f2189115fe097649330a7f470da1c391c3c8d6b06b701ae01b6e06d606eb013c913948a9f44f989d38310a30b80ac40b7e0b21217293d4c15ca08028492453fa1731490a88df0238812800944074645338264c452688560924a47b44a38393d13262293109e21ca83e70397c0e9c23b748f10fc64615a20582e629191184e0c2b05dfa39780fbc0e9b07ab23e6c1efe070143822264c0d680d73107da36a81ae41e7f139d0a7f522d23d6d1f7ca19e45338264c437223e4435a21ac853f21731488e244d44cb0264c177e8f53072703a2c0f500f5a10f0076090ed839780fbc0e9b07cd83dfd07dc29fd0b98a43607ab2299c1326047a109088f913cfe06b404e721c041b568bbf46b58319cd0bc124914fe8c9251ed084f01c9c0e8b03d701ec00f500f5a11fa215180a6c0a6b1207279fd08780d6746b521ad91ade9d81435a035ac1adc06b806d501b500dc80d970717836fc1394894a432d2142419961ae342408a37853f2324938b289ce46d5236ad0dac86b406b5835b80db0071606db81c380cb48624430d02bfc0f3c89d304f32117012ec0502022608b4c4674173147c886b406b381c040e2c1e7f05dfa64a51b5686d6507c235ac1adc071a03871db886d5036d81c3409ce427927fe83cfe89d3435b235b86d9c10050b988c9244cb04109177e843c0380a1c091c0c8e074e2ca1ad01ad60d6e035c036381b540dd2036801b900dd00e1706cb836fc2d58900b097c0216810b6091a461b24349199e0cce12df0a7e453fa17310bb4236442650264c1ea60e4e074581eb81eb607b007ab21ea01eb40c2b116228ddd0a6c0b7611c921ad01b540e1a0310a189118660bef057f81e7909cc843004bb0140808b822d3119f040142492359c0d9406d80380820b93cfe12f80c94a71651b568dae4619835ac0d7009d306db81c681b241a12466325c791154059004a52120048d410051924a36c0417279fc13661c594b56230c81b54946d0cb50c9246b3a1ad90d680d6e070d038bc20ae188614fe8c9251a508a4c45008f53072703a2c1eb60f5643d403d681ad60d6a06cb036c81b6e0e2e1151214d80cb48c320e2ca79fc2f6c21cb0ec10a7e453fa324918560c2a072f01f781d360fbe07ab23e6c1efe0a6704bb08c7908f42327435a0359c0d9406de038b079fc25f0065a44e7236ad0dac8d6b06b701b840dd40511454fa29dc285436a80dc009ca44e72144513641e7f428527a486b7c83a8765429f914fe85cc513da1768176c0bb7117c039780fbc0e9b07dda1f001cbe0fbe03a703d591f360f7f05338264c169e20fa45ab011e841f89e7f46b3a35bd0d6806b806d501b801b7e09ca4288a26c8285430ac45260f53072703a2c0f5c0e4f03a303d6c1ea407b003d621ea01eb40b4f115ba132845888b5611712386927048b3214fc85cc4310a189118660bef057f81e790a04045c04bb08b4c119e84300ec596ac8679a33dd0ce00cea068381a9031a8172a1c34870e435a035b81ace06ca0364079fcc9ac100514fc8760425d086180c489ec80387220b943960d6e04d981b58b564124914fe8c925140235ac1ad40d9606d9036dc1c5c22a242a3014d814d6065a44a5230c8170e06214c8ba667c70d4100509248a7f427a213c908a808aa04e9a20b912948c3304d7822fc0a781ef90c4304014249229fd19248a6704c988a011ad60db206db813d109e4844902980274d186609af0310a64604e5417311b560e1b04e522fbc310c100514fe85cc508ea30ac44dc84c204c30261c1dbe89ca4533888846d5c12491924a25f4297014c01cae074a07bf03e5c1ea489930279286e4435886b41b6d2205112d81ea80e8c87ba08028a7e453fa173114ce0993110ea15400aa80aaa0555815581cb4072e074b83a681ef60fa703ea0207c104c07d145a7888e00ec884ba10c3018913bec870e4453035b81af406d6022209ce823d02d584440222d435a036d81bde0e1a027a216490aec1892192486ca036c037d80e2c12f8032d2754c3bde062144e98386d325413ca16ec0c660efa999e8200a12490b98a1ee446f811c4094004a20288a1b810dc286e2435a035ac1adc06d8038081c581c3606dc071b02efd09e49db813a70a7f42e623249189e0c53039e01ec514ce0993028921b810dc286e2435a035ac1adc06d806d58386c0db809ca4279276684e9c29f90b98a18410eda265813260bbf47a9839381d16076043d403d683c1e0701425d086180d680e1a0c490a7e50e503d4c1c9c0e8b03b021ea01eb41e0f025d086180c48870e50e5835b80dac273a086083a608028492453fa299c437221b542248104009e88db746b581af01b560e1b04e721891160e11120b988454047b884c427a41005435886b406bb836a81b6c09ca44e727c34ffdc10050b988d670380820b9177e8aba0633817b11c168d6b06d58272910ac273a09248a7e42e6232490b620b6a05b701cd01d4c07c407d303b3d09740b5210c3018911c348e1b435a035ac0e020de705dfa2ae8577c2bfc10e483a209248a7f42e62324942d68b6a02db039ac1fac8f5b45ab0299c1326047a1090879fc139c8daa46d5a1ad01ad60701037c02efd1574164a0b98a16144cb0264c177e8e4f03d62410916ac043c30c505cc4649284f01c9e07ac45ab083f13cfe843c06b3a35a90d6c8d6f46b9276050d680d6b06b701ae01ae60daa06e9038280da806e406cb838bc1b7e070404e524be0177e8aba02f6218c80cb49a1335c704014249229fd0b988a67023d07c7442548449044b0279d1b6c86dc435a035b80e0206e20f5c0bbf9090879fc139c8dab507c235ac41ce871a05bb199e86b3a1ad90d680d6e41ff0a7f472f01f781d360fbb43e001f381f8c0e5f07df03bb80e9c0f5647cd83dfc14ce099305a7883ed16ac047a107e279fd1ace86b64f64276050d680d6e061d036d83d740db341e51d8b139d0a7e4765212e9075436a91b5686b406b581b601b6e09d309e506e04370a1ad01ad60d6706d587b284e7421c80b041f11419905cc464927ae90d680701038b02efd0cb48c273b2f0c2b058306248583015681856744e14fe85cc4613830ac0f9c0fbb47e3a3ee9177e8cde0295016a8d04c226849bc29f9172e8fff0fe8a818815ae8bde10532823441648cf3467b233dd0ce00ce706750292c0a480d5e06a781a9017fc8b9642e522e6c0b9c627a08008491453f22a1c119e8468420c02268126e895e02581d0f82e105ca90468100114fc8b9747ff8823c172c86a246a3a1a910ce00ce706750337c1a9e0cf70c5402a1c149608cf45ff22138173e103214fc852441090a7e4683a19c019e606a202e522a1c15ee233e15ee648e08008491453f22e5d1ffe0a870525829183d6c20664673833ec0d040d4f05ff22e6c0b9c0b9f02062213c109c090f4467a253819e68cf7423b219c019d41fd33a0f0cf606a398728222262b441742e5d178c0ad30ffb8100109228a7e4fff880ad140e1eb60467a11a1089c203c05cb2172930de98f702580341d0d088d0a4338019c819ce06800348833f815668a4b0292016e00b1218c04c5ca243d1096745a08008491453f22e5d1ffe06a246a3a19c019ce0d0706a7824dd315008b2020622e9814962ffa08008491453f22e5d150e0a4b029207ad8119e84685006080511a8c8d4743390339c19e418c0444f22e98094c040c4425890f8248a2e590b94894f0c37a22791a0e86700cf106814341219c819ce0cf203490351c113c8ab345b90b9685cb27f4c2e5416245cb4100114fc883205438468842b044486d5036d83b34272a08008491453f22e5d19e6867a467b233dd0ce006720673833a8149605200292019f81a0e0692034101a9031808b9642e5217400ba20ba602f707f4c15669eea02010243d12be08ff449ba2dccd74c2dc80b707afa08008491453f22b6915b69f8a0fdaa2abc15641f994679a19e919ec8cf74338019c819ce0cea05230337c19f40682035201031172c884f0487a253823b4100114fc9f950fcca33cd19ec8cf743380339c19d40a8702900337c0cfc06820352017293f40040c4fae0213c487c10010922840204198243d12be0b2f11ff0a7e4543810013d6c7e3208008a7e4683a34290ce00ce7067983398150e08cf4f9c046882002124514fc8b97432423be80f020404020302e7c3e800a87029007da51a0e86844685a19c00ce40676067981a440d440cfe03590233d15668b9642e5216240b7004b00e8b06528248a7d553eb88d464352219c819d40692067b87ba9119e88e7045b893785cb217290b12186f4559a19e90ce41a4a0922890f4fa502e590b94986f44af82cbc19e698ab4338067e8248a1a890d4886700675019f819ee08cf44af0158847fc1a010d04867006738341c1abc0d473a490b722119084e3e3f0492453fa32490a8c053c053d025290cb48b7728310701470321ad01adc0e1a071784064623429fd0dbc0dc7051d228ed0a4c14261336045409e908320819094f172d0a7f42e6238691c3686b406b581b780e0206e105dfa133818ce784a0d2898a706738351c2e542298185613d20db00dba04e909fe8249229fd0978097b12950a7f4360a36190d6806b8038b03758f76420e8278c7b8c200c25a8669474bc707c79c84ffc1b601b74750e0dbc0dc702848a3684a5229b832d414e854fc25290cb48c7605c38cd2880c8a9f83380d4a8200220cc559c1600158c2b6a14fc8a4b0525075e842b04dc853fa14d011ec28aa123e99f420f90d8e06cb838bc12349019032d2120414ee094a429a1eaf8380a1c110d680d73343305cc46492306c0c1c188a216a42be0802887e34490d67435b235c90d680d6e06b9838681c5e070420bd0a4718b5049143242341c1abc57860dc01e9c46338a2a82b20ada866fa33990ce00ce7067981a881a1461ce14fe8701470321ad01adc0dd206cb84be054fc292c38f41a890ce01a5a0e2c8e32435a035cc1b1c0d9a097c048e8673869482e6236a80dc009ca4288a26bc09ac0bbf42852381d0d7036fe080285cc441d01070139489af026b02efd0a1443620b500b4f1daf1e3b1b8f050414fd0d0a126f1dd608030401420e020ec5954100510fe773a08028876021f082e835a01bd02c2429fd14ac323e14fe8c92452b120c8e99082e8eb98e1a835b273a080cc38981c5e0704053fa14a8c62c1c051c0c86b406b7038981c5e759e0bd02efe14fe9937452b15f885cb217290b84644a119e88b7022d07488172c99120b950401453fa324910ac08530e99213f914f41d9813a50937445b81708cc04100109228d4a46a5a1a990ce00ce7033b033cc1a140ceb0467a24dd1164103232d4232e1bec86b41c4d0a7e4f0681d79148c3c3a170e061a32730a7f429506304c64433cd0cf4867003390345c1a3604e809d90492453fa173113a41e1b04ff227ed08c0896604d78271809380bbf454fa1848537c29fd0b988c92453d014f00cb4846003090763027f41451145485260a15076045a907b2853f214880a481d82145e289e08b4103208b4233e19248661065f0591853f2141078dc29f90a081db209248a7f4294011e8153e848e429a1566832d22efd344e38be3a242bca1c6c8b2a46b70df2841b81239085420ba14fe861a053d01885153e8e1e435c0dd685730af38200a29fd192488560429874c913f4861a04e9214d832d410050b98883b055d020b9177e8c333a650856042989fa858d8af3853fa2dd80c640a6e029b1dcd821e082e859522bcd11e622ae19248c2b0613019880ae80a6f431a1cfa86b701ba854fc35cc719476e0830c19c519cc86720673834cc1a5e05720af90c924613018850c34662216ee256e14fe891e42a6091b853fa29380908247a092485cc44fda27f917e40460425b012082d0c29fd14a67572120e2cfa14fc85313adf0d6b0e3504014c3105e24ec9c38c91ae6366a0c4284fa09e50c2a0cb5061a0c430490448fa11e0ab3420b91ace86b6435a035b81b1c0d97326d09af177f0a7f46d5236b931c886b4035c025e81ace06ca06c91d5182e62359d0d6c8d72435a035b81ae60e1a071781c10203267d60dbc0dc70284851a835a0dba86d521ad06e3c19c0683c100119e69d4143380263ce84410050842042214550c924647a323918bc494e32a410020a14289a0800849144470392d20dc1ca21bb68ddf435a01ae01ace06ca06c904be0ea8c29b8663474e86494186832d410050924891f424821208120e094a4477082e86492323d191c8c5b24a70e2649c1198a84e909fa82de094a8679a19e90ce00672068b8346c09d0275e19960cce0b3d06b031d10a7f42950273925ae99b21b5d04014429821584ffc1ad0380c51b480cc103119be8ce643380339c0d440d0a0358063a03a182e5a113c233a08008491435121a910ce00cea066f8341c19ee040c449ba2268234462ad16fe172a16fc23fe0af4862446f3a35ac70dc1729121e99841a8f189e0b95146d1c4d067006af18e8866f840c835205ca853f21410140e3c2e09248a7f4259012d054fc43e83474173119248c5f031710588249229fd39e80b2a44ab8254854fc124914fe84aa04ad0a9f86492323d191c938043170332c1c0c865a46b70e2f853f2281c0a043c9e186c8c9246670332c2d0c323d27008631062f81c050d6806d106d5013484e74231839829cce4713238a90d6806b806b381c04e4d4173119248c8e49c02332c0bec0701438121ad01ad60daa070b8402c61b472e10e0286b40368836a81c4c09ce4647a18c4e1dc17310b8c1380438a238a91adc06b806f501c381b5c0ddf04e725ab12f120bef05dfa2f4cd46429f91eec8a3e0f610492464922da80b6c164627008e26471521ad00d700d6706d719298e4187c082e6272391c4e8e2a46b581ae00e140dae030b22f4c4e74323d191c99f80a0b8317c0c84861644d981c292d588d6b1b57040142e62716438a0881a047982aec38b806214623a309815d61c6905dfa1c051c0e86b4035c036381bde0e2606f7024790b248c8e459d0b0f82e6271890d680daa071305ab117e4323a14fc8dc70e2f028f87b3c26c818f428da1c34870e4d241bfd8615818851c34870e435a035b81ace0701036b19298200a707d0d680d6706bb035fc1b740deb0380820b938181c3a470da1c391ad60d6e036901b580e2809ce4647a317c269429fd0b9886214623a30980ae80aeb05dfa1188136616ac46d5a1b591b5c8d6b06b701ae00df006ea071502a7d191c941702fc02c3c10be84880b2505cc4368836a81c3409ce4310a2f4c269429f90a441e26185613ca0b8c062442f622adc2c241af80da20db6022b1a818c7e870e8200a27f910b427ee0b988c5f055f0309817a60c270647a389d1ad606ba06bf022bc423438690e1c86b406b70362c0e0206c8038a0505c090c247a36a81bf0439e1a1f853f229fd0b988c924dea2306c0c1c073805d9832a833d40c8f4647218c41ebc9bdd0310a283c0a443c7e1c34870e435a035b80d9407120364064d83478190a08028492453f2691108920896044b810401276093e0dd903949378217a10248211e8147c393e0818867019bf0c924380a1c091c0c86b406b5835b81b1c0e260363038bc123e8c8f464724adc2434324936ec1ba84380a1ad01c4c0c8f4647218b818ee196a14fc8a7f4bd0867e1123e849047132389d0e288484023d01ad01ad60d6e0727a369c0dbc0dc706ff838dc1b6e0dce03750142437188a0f02910e478663065a8dc48e5f830d030c826e429fd0b988c9242e306dc00cb48a77063b82e28153e8a364669229bd17de10c4030d02efd09b8899613cd07164717a1ad01adc0e26070319f8853fa17310c5c061405bb0323d251e0e264713a5e8433ba06b406b5812410c4286de06e38379c0e34047a0579a33190a120aba02a302efd17de05f6146d04014249229fd0b988a8f02a502a6c12ee097a0d3d2112408940896039c01cf0103604100d658391d35c219dd0d8a238991c4e8e2a435a035ac0d700da7036f0371c1bd60716036901be00e340dae04e725ab1364689b205dfa317c17ae04cc028486a44146e8c7735f105cc4285066a836349ae30310a2f4c09a48c2b1cbf0c924d85019690c5c0cc645bb0e5f82e62323d191c93ed462f81c59177e86b405f9036a8b56432491c4c8e27471521ad01ad606b8036f01c580da40db706d7014280cb489ce4cd5068480c24134a0b988c924cfc238991c5486b4035c038580e2c0dae032d25ab109ac09b20cfd8bbf85cba34dc1a940b0b05d7215908ff41868186426ee0b988c924380a1c091c0c86b406b5835b81b540e26036a036ec1c5e16ac4647a323917e4062e032d231dc199609fe13770a7e426f06b090e0286b407130323d0c6205221c9f0c9242e305e8433ba1a7d47132389d0d680d6b06d381b781b8e0deb06ff81c581c6e06ec037c037f80e341a8b072926a39194c0c770d4e2121009100b0f0d4f82dec325e8b26462f866dc55fc171835320b8a19a5091e451ba11e8284c17310c340c3205dfa137018be0aba051d2121009100b0f164f0c924d42065a82c20624851f8a7e82e62188518640bbf462f82ae82f6418b81cbe8614330d05cc4278a279d17a6134614fc99f8051f8e5282e623249343e19ea097c21b291b2e8d9a435a035b81ae60e1a0703038c827da8c1b0307062187ff83fe81ce60f9207f9067a834c01a444d2812f88200a29fd19248a9e03360336c0cb487164717a38c90d680d6e06b9836380d6c0d9a32d10d9746cd235b81ae60e0633a307014b76a1ad0b58c1ad01adc0701038a19f88b83194387ff83f3d0c0c1e321ffe0e87430307588b830bbf82492247d092089060240811e03050252a080285cc46c7236490d6806b806b3836b82d5889ce426c026c8c75429580a501eca1adc381a0ee28c7b1de70877105d04924649214b814be66ae0b988c92462783b5933d4323e0c62323e1b540d72319b06e114550a7f454f04cf480cc1210d07c29fd1854053613cf0a7f463f829dc146e8a9f45338509864921c051c0c928f435a035b81c4c0e2f06472323d18ec482a090828ea0b988baf0649232980c24671e0b988c8e4cf70c8f889b86218200a1241123e88ee0483082e89c00c47862f831e85dfc19690a6c2a7e08028e264715a1ad01ae60d6703650364c25f065a208028492446f811c048f438690e1c86b406b701c580e284fb60d948d9a435a035cc1c4c0e32292f0e3227db05cc42b8a15c1156e647e09228b7304a78658521f4233a186c188632a22e4e0d949828435a0241c99cc23cc2ef4247a32869417497c2607c7134124919248b6b02db059e824922518128e0e5f458318f0835c0e2a853f2149014940522076323e691ea48631023d0323d144c8e2746b586e18248a29f90c908532053317f5835a0e3786330cc6833d219c868dc100119be0686034b034c8081884b142b90213c57d42e5d1726996142bf22be932da85f104c70bae8715a5190a45419690c640b76198d05bc198d0ce70d0508ae12b70532022709db85cba1921182e060c0afd0b0631d70491453f22e5d1ffe086b02630226c32da05ba42990253809dc883642f206108324232ec197413ba19ee8cea0d49171e30430ddb46efa1ad00d700716071513ed832421a581a640d5e02b901949185e15fa08008d074685219c019ce0cf306730233d08646512080086a24352219c019d40cdf034b034c819ee05720467a2be91094086b0819186c0bd0864e0200c1921192485be02e081949196c065a463b0cd28bd4982189e68401897c05c789a441731323c64460e2c070e20bd06b81b5d06f806ff177585eb0bbf8248a6414324435ac6dbc5ab131b4273a08008a7e420621168119688cf4503889e82908c7382b30bbf86ef21bc11adc0d730387036bcb64c63c4387418f81864334a08008b974553858682dc190d85a9815c508028b5331ff0491432422dc8126e8d0b42e0819d80d64194a0b700b722feb06b406b701c580e1c63c22e44055c105d0d6e1bbd08cf4234222cc089c089b208d0d5e4359219c00cec0cf30685986f86b706d6831224310623c29fd12f6045211af055a0ae30bbf44cd082e853f219210cd40cd60ca5049246d5236b90d6806b803650364825f0094a4241091f8200a1731132c04ca05dfa26cc417433cd19ee86700675035780d48189e172d04014b562273909b00997105d04014220821ec41743249191e96070905862185ad187185cba3ffc0d280d4f056d22b5d178c2ffa172e864842e80174432941001172e8551039603a581f540fb2312f1898310d0d67435a0d77853f2243d0a4023fe0a4829fa14fc8d26434a219c019ce0d07067b0351c30f62e5a0922864842e101704126e8b730ca50a8a14fd0a7e432425ed82bfc621a180c0bff177f049143242341c1abc0937432922dc818ac52ca2960162a116c044e126f0a7e456ba34990d28867006738341c19ec0d4705cb21729150e61be1a4c869443380339c1a0e0cf606a382e5930de172a1ae4903e30d904914467a61982344359d0d6c86b406b7038981c5e4fb60960094f126f17734c2f238192e0c8d6e06cb92f8853fa5e6c2f6a17b604630607930501851450781e29297a0fb74bd097bd8200a1245092497bd46c72363d0d908d924bd081ad01ad60d6e035c03edd1ace06f1038b0379c0df0071106f501c381b5c082e457305f3d11e605c205bf01f410904094a44a5824dd1a0e8670035102e5916de5fc60d680e26191d040143652365d0d680d6e06c701ad8092088f3105d06b40d950401448fa36391b1e86c846c925e840d680d6b06b701ae01f6e8d6706bf81b281b3e06f1038b0379c0df0071106f501c381b5c082e4479829fd15cc17cf42e102df80b8207d04bf1a19c00d440b9645b7852f42fe28a0f0f15093743292342d0cec1aca080285c602b4052f40b08878a455d8273916548997041f0266815e692f40c69049142492192119248fff0683834c81aa60d5e049ba194912960cb604a521969284e84580230a2bed13d4186214fe8c9247ff817290d44867006990354c0af88afa4617011700f42861845058331c0c4292f40cb5091f49a4011f80fa08b7e02e52468c599425d853f45ea41f6e8a7e4a5e81e292d6286b4036505c791b2486b806d717808bd08247d2e3c84800365248c00d680e2627db0d8e46c9a1ad01ae60716071593ed8200a29fd153612f843652365d1b3486b406b7035cc1b540e26035b038c827da0fb74bbf05e0c417410050b9896ac442f026cc280e2b7e14fc94bd03c525ab109b0527214fc94bd03c5259e04e742c180ab80adf4bbaa1670587c32490b8c4daa14fe9762454d84be10d948d9746cd21ad01adc0d730713038181c6416f009f681e29297a3ede08028a7e44bb05c182e6c174f435a036381c4c04904479811e8105c8f53435b235b81c5e13ed05238fb78200a359c0e2c082e4479812410d908d9246c9a35b80d700d730387036b81c5613ed07dba56c514fe85cc450785ab1139c8c4744cd16c4853fa5c690d6806ca038b05c790d908d9346b7035cc0e1c0e2b09f683edd2dc414bd03c52283c0c489338188f05cc42b8215c5159c501e0924891f424821200914c36381c4c16b1048fa1e2908fc048004830241c246007b443e824fb41f6e8873063782b5d16668d264338069e8200a12490e028e06438221ad01adc0d7306c70365c1ae4091f4248211e011e6094a4240082e82c4057bc15ae84302d3b066214df05cc46d503868b64c10050e028704435a035cc1b1c0daa06b901241139c8420105d16da4380a38190d680d6e06cb84be02d62445614fe85cc4b55021cc0f148a0f08fc05ac50d6806ca0b61a1b211b248d6e035c01c381b5c06244623a5ab1139c8bd305f78bbf8200a1249123e849042400216c11cc094a4b56245a80dac8dae47dba35b80d70070e071504b5c623c10051b1c0daa048fa216c14fe8a0f09cd0a7f42e622a6c25f086ca443981ad00f148daa070d0273909cc95bc0c490401453fa17312cec07d04aeda12e012f40a9b097c21b291b2e8d9a443981ad01adc0d7303c521b101b1c0daa071301ad81c0c0e3204e721399292e0fb74b3c820b9235a09b3048f22efd099823ee14fc899705238f53853f225d809228b7e02e521a890ce0067e069901a7815f48b3242cc22578145623fa0d680d6e06c70376c1b2e0570497c010b848fc15c10ae28c47431222fb817a42efe08028e1a438721ad01adc0d67036501b201bbc591608028701470321c110d680d6e06b9836381bb60d9706b9015c5105c92f82c2b0b7e0b04241ec2e5429f90c90866a066b0335c0ca48fb746af2357d0ce006720693034e81a7c16254715a35cc1b26162b42180ad7848fa124108fc08e6059922e3c58b4323d191c862a031b01629171e166208028e264715238ad0d6806b806b98359c1bbe0d9320f3042109210401436403778123e842e0ae10e1a438721ad01adc0701038b01c5096bc2df82be4359d0d6c8d72435a035b81ae60e26071781c1096bc19a819ac065246af219c01a4c2b5e1ace86b646b921ad01adc0d730713038bc0e08525e09228648469321a510ce00ce70683835781a8e15df05cb2172916e405b8049ba2e183294124514fc897204b98937853f217312b3a8907048fa36390d908d9246c9a1ad01adc06b806b9837ac1bec0701038b01c381b5c0e2b05870525c1f6e8cd70adc853c52b7414bd03c52273909cc8bd304d98bbf8ad90a7f8649230b829c8065a465b029fd2b608a0f0a5e878a8200a29f92b448670069301a8815ac85fe03c5225d809cc85ca442f016f859f419211a640d5e02be21704329429f92902148a0a4a8525c1f6e8cd70a90a55602ab48c2e09018563c2462189208028492453f229fd19248a0b030f01e851f3689760ab2819692aec082e46b3a1ad90d680d6e06c70365c123e849042410239822d4252a09249076055b015c51bb686ee46efa1ad01ad606b803650379c1b24057a448fa2de80904252a0c908cc7022e02bed1a648d334338019c80d440d5f08ab0b968aa20553c7cdc100509248e1a438721ad01adc0d67036501b20a3b41005160c0620470d21c390d680d6e06b383778105c8ab60ae30a7f42e6232492a568a0b0507830f81f368614061301969177e863e02b3015c11bb68ddf435a01ae01b4e070606c9017e9123e8484136f05cc47cda2c18184c0c4745dfa1c390acc0d6e06ef05708200a17311924949f46c72363d0d908d92435a035ac1adc06b806b381b781b8e0dda06f5837d81bfe0e160389038dc0e22071a037501c381b5c082e4587052cc298a14e80a760196929e294f40a5e81e29139c84e644cd02efd0c7c0bf30b4106701abd05cc4a56218f887bc29f914fe86214507829283c5429f914fe92f40a6e06218649253900cb492f429c30c9246658333859fc29f914fe8c92432d2534d141e0a9303c5233190bfc097605b782b5929422e5a14fe85cc4a5e2151814d414b50284816810bec06414a5e830d90a3484d60f150a7f42e6252f40f148a0f04e72265c17ac31aa149429fa09248a7f42e302a7d296a0b3e44b70b8b82e622fb8567c527453f41629172c8d3b43390d4683390d3b8575895b853f229fd141e0a8e03c5233490bfc097602df02b590b94869446738d47853f2247d090805210f6904014249223c811de4d060b98941219250401424921c591c5e8e32435a035b81ae60d8e035b03668a3b4100509248e264715a1ad01ae60d6703650364ca3b4100509248701470321c110d680d6e06b9836381b2e0d72048fa1241105c848225e705a209e70518428c4146c271f06b40e2d1201464924cf428cc0b4f095c8fb78715a4d5d1ae6090720df043028bf0a7f454d93cc8200a29f919249413443d021d810a60856042b810a8168e0b4f05a5825d80fa08fb747cf24f3c288c8701470321ad01adc0e26071792b98249229fd1924941747132389d0e288e2b435a035ac1adc0d7303650367c0e0c0716038d037a81b26048e423c02529284e065a4a14a30b827989101050587a182e624928a12429fd14f60b8712df0a7f4649217180c408621454702a4c12de8b8702c22196916ec062e198d05cc4647a323918be490228184e3e191e8c8e463b018f00cb48c5b177f0a7f49e622a4c2808140624130ab7177f13e609ee13ed8200a12491c4c8e274715a1ad01ad60d7306b381b280d9c0d930417220dc11e6048e45a381f410904094a44ada2ddc7cdc339c67b4173119248c8f4647218b818be12040cb505cc438b238bd0d680d6e071303818191e8c8e462f92ee864921c050d680e260647a32390c5c065a463b120189c006218649218b80cc22caa257e324a279229fe10f44f2214fe92ec09e3a3378904c110041743249277e8701470321ad01adc0e26071793b3864924d24271a843009d6818851c34870e435a035b80e2c071405a382d3c169607d047dba4ae47cf4100514fc85cc4649230b8272286b406b381c58105c883a041d82d3c16960976088083edd1f3c87a1496ba186818660e27432d22efd1ad60632070585ec871304e3816963e7a2700482626f8062149b901f410b480b4607dba3e7927008e2649aba1ad00d944be20b988c8f46472317c908410051c34870e435a035b81ace06ca0364020b925f04c0626ce92f84365236690d680d730713038c896c41649164e8cbf16f7040149a703e790b4c0fb749ab84b5d0e2c8e2f471921ad01adc0d7306c701ad81b344d3e08028e264715a1ad01ae60d6703650364c260220ba267a134846c9a35cc1c564b62266a482608028492448fa124109040478047982529105c8d9746b706b6838b248c10d68048206c7091f8617041ac22021e8608028492453f229fd192485c6093484bc91c4c8e27438a238ad0d680d6b06b7035cc1ace06ca038b038dc0d9c06f806f50364c105c92f4032d24be026028430021f01100106e041c041d8123912ec0b4705a581f411f3c8c760241049d012948c4742c222bac12b6859242a302cdc66941249123e84904477023cc12948f9e424102d183e84124914fe897704bd094a830a0f9b8477094a82e62323d191c85e805dfa18f0900c100509248a7f46492206825ac897704bd02a78129486ca46cba36690d680d6e06b9838681c4c0e060719121b8904a485c649429f912ec0401453fa324924648430043b021e810ac0857021502d1c169e0b4b03e823edd1f3c8cde094184a3c256c0621470d21c390d680d6e038b01c50191e8c8e43171253853fa1731192485c60617044040f42861a061982efd18be0c8f47132389d0e288e2b435a035ac1adc0d73037881c581afc0de7038d037a80e1c0d930573019690c48848e42c2211e016ec0aba066322bcd0a6c22ae19248701470321ad01adc0e1a0713038bc0c428c8f4647218b890ac324924d212754617049d122020701470321e850d680d6e030d038981c5e498624c0311e0b988c2e088081e851866106b45dfa1c5918be06b407130c8f8649238690e1c86b406b701c040e2c07142419120a191f0c9242e3049490e028e06435a035b80de80e26071781611191c8614063b065a82e623249247e1247435a01c180e2c065a430902efd0c7817ea0b9885c6037a038980b088c8e4613018f05dfc17310b8c0c760904238990e2886b406b701c181bd405fa02c2230985dfc480891442c187cdc12490e2c8e32435a035cc1b1c0d9a2401047812950c92448fa36390d908d93435a035b81ae60701038b01c381c561019090781885169e0fb74647248501996196a0b988c8f46472316c0bec2efe19248b4f07dba323d24100cbe0cb50b4f1f6f05cc4647a32390bd0063a177f10c41f37090705a387d084a5211e0248419210d3c0d5e02cc22dfc329417e85dfc29fd0e2c8e2e4717a1c611c6486b406b5835b80d700d7306c7036a81ba40e1a0368036ec0dc806e803800385c1b7c0e06036d036682370062443112334c19b40cde02a4030b81f6e85810200a124914fc85cc48d68247d1234914402d102398129484ae08bc825bd08b0085a045f82bed09cc07a1461b234d90f14850202fb019d814740d1f083707b4853fa449c188e8cd3066d033780a900fb742c0845552344847e04830241c0f6887d0463782df80b480b3342e52451434f4100509248a7e448fa24690b4408e608b502529095c117904b7a116010b408bf027301e850f1485020617846290ce00cf3043988cf8248a19211a0e0d3206af024dd15f4865245bf02dcc0fa08b9645ab035191f3c8672069d8b168248a17180b7c05c442e522d580d448d4647cf219c00ce40d07069d824dd16e42c5a0922864844a5823bc08f00f5347cf2315c0b188d3a469da19c00ce40d0706af03518126e85ca45cb22e180b70194a0802849248a0025291296114442160241c10b607d044ff82df80b4807a142e52435d0ce01a8a123e891a42d10239889b41731095c111403d0a22fc13fe89fe44db02749184e2efe0922894b0477811e01ea68f9e462b816311a7486700683834c8126e8afb4258057c82e6230b80c3810f4048d244110b0210f9453fa12b8222807a14832822fc0a7809d204fd226b810e61e2a09228a7e42810117015f68d324699a19c00ce40cf3034202339126e844e03cb230ac7cdc1604220210fb0f430a7e422e01408119e8afb483d0cf3887c05cc83380cf38869230cc177e8c261f3706720cf504014248a124914fc847e04838120010b607d044a5213981296078a428202d1c0b040873056ba34990d28867006738341c0d3c0cf6049ba2cc90960233e0bd0289e09228d070699024dd11742bee09248a7f42e62324912948957047782a7d0a120ccf061b214f90bec0bef0a3905cc4649230980c28416208028492438b238c90d680d7303608366811ac88d7421610908200a387d21168d7302160361c46b4100509248e1a43872387d0d680d6e06b98359c0d9406c806c390978200a12490e2c8e2f471921ad01adc0d730360836380d6c0d9a046b2235d105c841e044f8246912ce252a1176091a44ab094a82c00afb82e009378249238690e1c8e1f435a035b81ae606ca03640361c123488d6446ba25581176252a0902252a0d4486701a65082e4248210842b8c1005083c083f0248215c51b2486b81bbf0d93123f0a7e45390269c4f94173119248c33030d02efd0c24196a0b9886244623a309c18662efe14fc8501209305cc464921891188e8c27061502efd1864196a09248a7f43610365c0dd4070e046b2235d0c48845102780252912d62a7e14fc8a7204d384f68200212450f140f1b2073040142e621328132c400e1ae61c120800849143df03e280818893746732339c685416c40fe0406609248a7f4649236a91b5686d6435a035ac1adc06ca06dd01c581b6e06c203750405420320a9f429e029e81294865a4228830a808d489f613cf0a7f4649233680cdc196a09248a7f4649229ac0a6c054604a521969117c061a13ff040142e62273909cc84ca04cb026b8135e0bbf441721c111ae635ca

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20502 24597 == neg 8 ||| neg 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 28 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20502 24597 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b28 b36 b38 b39 b48 b103

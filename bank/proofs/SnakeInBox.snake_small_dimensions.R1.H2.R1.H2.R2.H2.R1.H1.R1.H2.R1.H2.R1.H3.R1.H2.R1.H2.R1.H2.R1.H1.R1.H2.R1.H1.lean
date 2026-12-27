import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 91819355463811) (.fork (leaf 1122313) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 118482109776551452418818180) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))) (.fork (leaf 25840603750407) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146))))) (.fork (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697059465)))) (.fork (.fork (leaf 88520417976457) (.fork (leaf 114908697043081) (leaf 114909770817673))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516339658901) (leaf 117108525703317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361547) (.fork (leaf 10671579275) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 121506840682651) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 126945623549545180858433668)))))) (.fork (.fork (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57728185999397)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 129204361732267) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 25841409253391) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 131404458746027))) (.fork (leaf 131403384971407) (.fork (leaf 131404458746023) (leaf 131404458745999)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92484965266054652776169490))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 29140480991253))) (.fork (leaf 33538661720085) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460787))))) (.fork (.fork (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (leaf 135801968418983) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67623924949019))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136616439954784637960077444))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 1630279))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 1646665))) (.fork (leaf 57729796874309) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 59929625501773) (.fork (leaf 51132727140365) (leaf 59928820162573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1712209) (leaf 53331750395977))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327672045637) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007206611) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (leaf 121510599237829) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317907539)))) (.fork (.fork (leaf 52232641470487) (.fork (leaf 65427317907527) (leaf 52232641372183))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804653084887) (.fork (leaf 135804250415255) (leaf 135804116164807))) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142661511833270045606740120))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 143871470702081848601379020) (.fork (leaf 143871470702081848601378972) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153))) (.fork (leaf 70925010280529) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899561)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329300565) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 69826975031351))) (.fork (leaf 113039213253971785714155574) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 2039929))) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833459))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725))) (.fork (leaf 4210959) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))))) (.fork (.fork (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292945))) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4309353))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4506021) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4555189) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4522423) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4538837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153))) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 12550766636) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 14698315828)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 14698332214) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))))) (.fork (.fork (.fork (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))))) (.fork (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))))) (.fork (.fork (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39998783592))) (.fork (leaf 40133034092) (.fork (leaf 40401535092) (leaf 5866057))))) (.fork (.fork (.fork (leaf 48861127243) (.fork (leaf 49666531917) (leaf 50471936591))) (.fork (leaf 6243057) (.fork (leaf 6324987) (leaf 52619682389)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6587163))) (.fork (leaf 6595163) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e970b408523410a638410bd64b72610da16a30a2187e0c410129c98bb88709415121d890f324bb262d461ca30a518c8843f061d130f9d87d8c599314ab0e7d4d3262d461f130e8982c32519317710a7a89ac42ee93f498a1287eb415461ffd04018280c3d1e1fcf05a78783c3e8a09f90ec2871e412720b730a29825ca5c9317710e12858c42fe216890e448ea824493142504298594c28a61e5305798a126285631089824c51f4153120498a12876142e5209e913c4c52cc396614530529871cc2ae62d898bec824e26b1314530579496262d0239898a298214a531317850b524c6262f8a1d5890c4c728c29461f831b44c570c3ec52689847d873ec165614ab0abd87cec60e12c898f838756412b21d7d0e744a226284a0a690fa28ec227e13086d0e4c87a64133a08689d84c50943b0a172904f48f42629660ab30a298794c3f961ef31884cbd442d492109843687ffc295a0bbd0f4e8fac2741317ff0aef854f412ed22098bff8549c2a7a15e69a04c22143a0a1f4e9c04cc40417f928098a5587cea60131f570be1828da7fe33a7105bd4bfc6384a08850b8282bda77e309610acb4afc612c21c7699f8c5dc42d460a850f428e4c26be30961052b497c612c215069cf8c25842a4d29f18600825843eee1cf71e88826843c8126f18595820ea75e30ba90a0e4abc62bf21f450b5248bc614a61dd29e78c20043e421ca10b40493c63b6237709c78cfdc4384928f18e128508c3b8a2a709fb8c21f42a8a1e989bb8c709428461dc50a7c87994148a1fd89eb8c5a8c16761f3b18e082cac2956157b0e7d8528c394609c31720499c63dba26309d38c52ac38f52a7194e882c3415f217950a744b1c610da0aed0b518298c3b7a27309838c21b429462eb10e514bec616e61e789bd8cc8843bf927b18fff852b4122a14430e51855ec3af60b2b0f9587b6c17b6093b0eda8fac63c5a17749758c510c6d630bc30a0e49ac63d1216309d58c21ec38f60b2b0a55823ec16f63d209a58c7ffc16ce0a8d0a134a2c611d60aeb059587aac2af616fb1e5049cc62efa1efc9d98c2e34392d2b31855585dea6663142504028301417f217170b378e4c62f1e29318521850c439461eb91718c75ec6c631f2b054d498c639ba1cec9d18c590c28252a318fc285a9264630a530bd9488c611521cec9e18c7ca428292c318a168504a68630aa30f7185b8c3e3128318aad85d6c16560aab047d85dec7a4127d184e18724a77a30c010e30876843c8123d19310830027ba33ba10ae94b74616e20aa3156887ffa73a31f2b0a8d4a7463f86157d0e4948746288a09e29f68c20043f5a176504da49b463ffe16cd0acf4ab463d9a09cd120848b462ab60b5b1668c2cac295608fb0e3d8834251a314530ae94c346116216809068c2ff460821dfc97a8c509415461fff0b4987a4c38c533518600879843f421e4096a8c5a8c394632e11f2087bf252a3164d1e884c54618021c250bfe8771c2fce16b70a378287c297e1dbf0e3f853dc3bbe1f050f3087e842c9a3d110f204fe463f5a17ff04058552c3aaa1e550f0e82f7247231fad0551825b42ada1c6292c8c5fcc281614530aa9820cc2fa634909748c3004650214bb0f55871843b4216ab0f204f2463a560b2b04d54d24616e2157104b885c246123144905f84824617e20bcd0e314bc46387a17dd0a0e49c46180232810b308a00266231c63048985a927a2316ab1680874ac11560b2b0a55855ec39f63d209f08c55ec29452e118b3e87bf26c230b2b0475498463ffe1d2d0a968c84616e20aa30fff877342b9a241185f88718c2c660b5305154804616d61f6b059587aac11f61f7b1e904af86284a0aa306028f6842bba1e2312f0c738c73c316130e314a7863fc60b4498f0c7f24384921e1843d871ec165614ab059d823ec16f63bc09970c74ac115616ab0595852ac3d56157b0e7d852ec778120e18e95822ac2d560b2b0a5587aac2af61cfb0a5d8f2827ac30b71055187ffc2fe6080b0a298794c10661fcb04258b1842f5a0bad1530c27343d9a226185f882cb438c52c6185b8850943ffe16c90f6482fc260c31eb10484481863ffe16cd0bd6820d450821f8a9dd0c514c3f952ba18b518744c3e26150c9ed0c5094180a15dd0b2a8248c281631a18aa982f2a4343148b052987e2a5d431c250fbe8f604754308250f324aa863fe632a185298522a454315d90e124f28610da37210b514d286165608fa9250c70943f8a1f2d0e644c28610da1ca30a518510c568137218e518528c13861dc30fb185e0c28393d21843685a8c394614a30fc18510c624332410fb1484862d461f830bf182bd26c432bc10b51498862f4216610f204a88610c21e409910c21b4394614a30a218c502684316a51210c731417e1382184848790439d614ab04554ff062ee21c250ae482f2412113bc191a085a8a5783087b0e3d82cac295608fb05bd89706394614a30fc18dd02638316a3059d87cec165614ab043d855ec39f61efd0e518528c3f062d409a60c5a8c10f61c7b0595852ac167608fb05bd885026e8309c30fb149d06283a1dc30fae4ad063b86141c99a0c2ef4283923418a518d5045a831d130fb14d50610da1ca30a5185e0c6283155d0a0e4850639463e419b208b9062bc61f629b20c21b4394614a30b4e8c9063d86141c9120c54b438c53c418fae8507258830a530a45871d2488309cd0e3a4e10628a6178a9420c294c2a153041843685a8c177a1fbd10404de0617fa27819ec0877f277031fbd0fb14ae06284a1f450534821627b03086d0b51875f416fa141d0ede87d8a630314250ec285ca43e312e81843682ff43bfa17bd1540c75f4283932818436828f43fba141c9640c21b42d460bfd0efe85ef410fa20818a0e8fc062afa1f629780c200416e21c1f045f8d40256030c010436856a43b5238009680c7aac297535018b4082fc42ca629018f29870ca62031c250b518764c2f261f629b00c5dc4384a16a304a2855143d4a09090fb18724416fa0b589c00c507450031e410a5d87aac2d55) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d305298554c166616b30a0582fa43bd215550a6c823043d5138958a90853a2512b0be9184ac514c296520958f9a8747a7e2b1c250b22870c43b7127158400850942ba61d330a59855c417d21de90ba088052722b08010a1287f2c28560a2b0a298794c16a615d30e99852cc2ca616330ab8825c417d21de90ba08f164402b14d90f544ff9669220bac97f2c7ffc13963a250ee54ef963c46092319f2c2d0c47cb17030e314f79610da16a30a5e872f413f939e584b087584292d31e59d728b5143aaa0b5504f28599c4a893ae58a1287eb43ffe17250b1285494140a0c050ffc8d1942f5a0bad0b66877342b9a31650eaa8717472ca27c50a298532c13960b8305114e596104e096104934c596154617f30ff98502c28a60a530aa987f2c39960bcb0e3182e0c4c493465840082dc43f5a0aa30fff85e2c3f16084b0a298294c3ca60ad304d9821cc1416144b0e6982ccc2f66150b0e658202c3b9624250eaa82d543c020b010478873c42cba1c5d042e85b942d520a23056a85c44170608590ae68538c38320a350e8c87f82464b1d2b045585aac165614ab0f55821ec39f614bb16404f89638960a5305f9876524c4b161305114e89628a61e53042585eb4175a2c258ee6857344f892425840087eb42f16084b0a298794c10a6080b132249f1616e20aa30fff820cc3f9622609ee2c8d143ffd2dc5854a875526b8b0aa30fff8512c149614530f2985e2c285634c49b62c2a8c3ffe17f304058514c3ca61fcb04258d3162f5a0bad0ae688902518b08010fd687ffc2aca1d650a778795410161e53042588d162f5a261105d64b51615462bf90fff4951610021fad0f4a871742d023e458f118214c28a609ca9322cd11439da14dd1922c755416aa1e9504f285a02688b1ee50b6e82d52708b1ee510024a1167f821e649822c30042b4226f89fc2c20043f5a1fff0b6685b9440c217ad05b282b542f16145305054961611f616fb059587aac16d60aeb1742cff043ae136858a1287d3c140a15169542c30042d460b7d1ec087d8c167614bb0bf18578c16561eab0eed85aac66f21e409382c2dc415461fff0a258292c28a61e530bc5870cc285629058bd682eb43b9a15cd11304b81610021fff0ae985fcc2f1609710f2a85eb4175a1c211a488765428660a5305f948016284a0aa30fff8264c2dba0b5515fcc5fcc1016140b0a298794c2aa61fcb042582f2c2f5a0bad0f118573473c136f99dbc8747a4df314610f204ebe63c822af98f608f36265f322490b4048be6384a1505047c8f5c4614238f99a1c87a6a51f326d90a124c3e62ffe14b304a5827a417d21ca90eee4ede63ffe1d8d054b4cde618020ac10f6082bd25af31fad0fe5899e4285539798e7d852ac11562e7890bcc300414c231e8973cc300413422a20933cc514c3ca614b30525889e639da3c7984ee8956258f31c2504428728a48f31c250b5182214428130798436823ec39f60b2b0a55821ec3e762a810efe4cee65992310091dcc2494164a1ca517a8889243f960a2b0a2982d4c2ba616331c5c4dae62f1622b904254eae62af61cfb0a5d8dce2457314530f298214c10660bd31c5cc200416e2157104b885d4411a238589b9cc70943e0a2d509d9cc720c3d512b39859d87cec165614ab0abd873ec475125398b4e8507272733e39149cc21ec62730b2b0e958ef427c7316b51de8822ac2d5614ab0f55873ec2976310113c04b0e6107634398595855ea487314251acc8585c2ff20bb6901cc52cc129632a90eee85fa24fb3142105f44ef663e5a0b7d13e84cf6639da1ddd0a258514c129535d98a1282e1416a216a50538878e42f7217d8976cc774c6db30a530ab949b663b0a1d189d6cc2fc438c61c45116cc5b142d493cd9860085b04158238d8926cc22742fd138d98e1287ffc295a0b0505218728c3af61f2b054d82f6c12761db9109082bd42c8a1e2c92acc72a42fd139598e648242252b31ca91d2c827a4177217d8972cc70943e0a295119a84e9663f5a1ca9049c858742fd13c59840082dc43ea20b511c2cc5a043a620bf0982cc7eb474d217e89fccc7ffc76620a5e9bccc70643a3127998fff87fec171a17c699ccc8ba43ec52399934c850927b330b3b047d8f6026b33142505fc820142a2d29998484820e438621eb89f4cc20043f5a1c29194c49a66180a08050a2b4aa6617a21570994cc20043f5a142904f48715a693317710e128741428621e650eb88591460c12f198436823ec39f60b2b0a558556c3e7635e89e8cca86462020bfd043d851ec38f60b2b0f95852ac3a561f5b056d82d6c40312a19847d873ec15f60b2b0a5582aac2ab61cdb04558536c403316d512944ffa63ec6141d1bf4ca02439f527e98436821ec38f60b2b0a5582cec16b635e98a0e82e5439a939e99714854d253d30b2b0e954c7a617421e4090f4c20b417113ee9859582cec45a136e98aad82cac167608fb188088b4245d309090b7d87aac15d534e98f7e821f43ec538e98a7a87dd43bc609429074c70942d460b3b0b9d87cec16561f2b0a558246c2e361cfb1c7887d8c16fa318894b4c7c6c3d361fd90fbc4f9a62ffe175e9734c7cac13353669859587a6a4cd31d6905f44e9a665521edd0e764c9a6284a09bd042285c6258d314f712d48baa248d31fff04db82e34382d30698fff82afc171a099697d4c7ffc3c3e0b8d0f8b4eea618021dc105e0876e2475316a30e518528c1086374092d4cb0a43c1d39a98fd682a8c2e7a1f3d041a87e7a5d531e8f1fa4829a43f9d3aa9925485a8a55530b7d0fb14caa659521fac9154c50b412113ca98fe58718a595317e90fce827a249531d130f89878325153142b17a84c2a615a214889054c300410da25290b0a87854142a17550a0e879042b6a1dc30490874324a530c010e6a854d42f2a1cc10f204f8a616560b3a9714c2ff46c530adb0f95851ea745334a10abd4a8a628a61fcb17a8488a63c9216c50e314b0a629ee172905a7490a62ee21c2504a482d243cc9202997a885eb27f9308010fff87c5c382e) (ReplayFast.packedGroup 6 0x8a91d7ec248c4bda17e8997ec211438c522fd98be8200279fb08010fd68574c296627151bde825c42ae217e90e76850842e823b7d8f2585a0416a61d5291bec52cc2d6614530aa98214c72fb08330be98e2e262fb17e905f487ca45cfb1d690b404d9f638ba1554933ec514c3ca6144b05598772c78fb1ced15de82fa268fb088304918e1f6139617cb0a2982d4c10a60833156e4def63f5a09cb138a8aef614ba1e2299dec56b439da3dbd952a85e2a5b7b1fad1e5e8514c2ba609cb1416873b414961e4b0f2982d4c65793abd8fd685ffc67b132bd8e198754c71713cbd8fd68214c1066144b1c5c873b43fa6282d05a985f2a5e7b158b0ec58514c14a615d30e29850cc71713d3d8fd68dd7428a6085304198512c71721ced0be98c9b46551363d9166821b24c7b08010fd687ffc28521c29046b858dc3a6e1cb70e0b826dc106e1de90a5982acc2d6614530f298554c109617d305e5855c4124617510b81821d44f8a15ac90eec30042ee20b910b088248472b13add8ba8855c255bb1fd31c5c4cb7615461fcb0a958544c38c534dd8ace87ea249bb15b70a0b88f4251bb1e530b294c376284a1577040287a5a5ebb0ac50e314dd762ffe203893aec54b447213b5d8e2187ae256bb1f5b0a6d82cac1556087b057d8e0224abb1dc50fb14e57647323595057b4c57616e21fad0fff85124165a09710fe982d4c2f96282d0b118248c173a16c2922ec3004138215c10adc4c17610da16a30b018540c3d71379d8a0e8757439a93b9d8b6a8e7a2573b1c9b19cecd9a439f1239d8ae985f4c28a615530a2585acc60b1299d86008748439a9219d8b6a854d27d3b09110f204ba7628a62fb09b4eca4041495269d946882dca753b0c010f0882ad417fa147b0e3d859ec3e5614ab0f558546c2b56166b100682e442f521e210bb04ac762ee216a3054282614165e147d0f0882ad4523b1e99171682ff2423b144b19868292a5c3b08fb0fb14d8763862226c930ec5dc42d461e11055a82ff410f6147b059587cac11d60adb1afa82334399a1d3497f6c5a842d0137ed8ae2824224fdb1c250b518516c28f61e65044987bf25bdb08930f324d7b6124625ed98d085aca73db0b910b3d87aac2cd521ed8a5587cec59012eed8a1287ffc139220ec9d76c30042ee216a3173c8d3d43d820b350a9a823342da928ed8be685eb261db346d0f20483b63f5a0aa30fff87a844edb3b0d1db6cf3343ba60bd30be987f4c14a61e530aa982d4c3996084b0a0585f2c2f5a0b5504918738c2e3a0b829936c554c2d65226d8a88887a278db0ab50f08874d268db1e2105c8491b63c221e989c36c7a64620234a1048d481b67a5a16b89fd6c73ec295608ab182249eb615321c590f324aeb62d461d2b045582cac2956087b0e7d8fc043df929ad855c879943b8a08389f56c21b43836147b040c82d743df92aad8f088e7a2655b1fad0ab88574c2fa61fd30a298554c16a6144b0a0585f2c39da14dd0eaa871743c452b2d8a5d87aac2d5630449e96c726c5a5b0b2b1a96c74ac6089252d8a3e852d417f9292d8fd682a8c180609b49f16c7e347ae12e2d9ce8851ea6c5b08011d868ca3412e12a2d8fff85eb4175a3dc517e68514c5c09242d8bd68df341759282d8fd682a8c3ffa08030b114bf36584a1ffe9be6c7ffc139a1ecd13e24af362e120bd099e6c77d4156123cd8a21876727b9b1ee505aa4b73610f6147b0e3d82cac3e5614ab0f8d82a6c16f61eb90b9182f0c10712acd8a058cb362aa617d29166cdd3428393ccd92668b3363aaa368d05aa493363ffe17f304058514c3ca6083304258efd26e9b0b3b0f9d82cac2956087b0e7d8c4042bf92d4d8e1287c6c3d360af90b7c858143fb1214d840082dc43f5a1fff0e768512c38960a4b0f258514c14a61e5305a98574c13e617f305f9870cc3aa6157104b88e2e45fea1f351eca85554384216810eca87544531b173105f84c6363ebe1cec90c6c7eb42ffa15bf0e764da361002157104b887d04651b1c210b4048a363ffe1f351d868c3d42fe6080b0a058514c3ca6155304198212c2fa63bf49d86c214c2ca6330d8a298794c38662ff49686c709410da16651afa823ac39d60b2b0a558246c10f61f3b0acf82ad43c22147d100687a6417fa0a9d050c85dbc11be141c9006c784428fa099897fac7ffc2ba6178b1dfacff942f592bf585b88509429b23fb512da82fc26beb17710e12877242f92090898fac20cc386614530f298574c13e617f3138a8594c2ae214d10fa88df5269eb0c010f208f2442ec128f58ea882fc261eb08010fff87cd464892f758e12821ac14d60b2b0555823ec14b633549ebac2dc4284a0aa30fff82fa47f6a1cb3055985acc17e20a530f298554c11e61ef3042585f4c2d4a09710e22851243dc615ac983ac236429b216f69fdac2dc4284a0be9055985acc3ca615530f7985f4c5b6b16a50584855c24b6b0b710a1287ffc29b20be90e5982acc2d660a530f298554c3d161ef3042585f4c2d4a09711c5c8211428920bad0ad687cd42f9937358b60872624e6b0c0104d58db544aa93335840082dc4284a1fad0fff89c5428a608530419854ac2d020bf10ea8855c417a617d318ca8794c2aa61c5d042e8212c2d6615ad05f482f343c4a151311c84df5610021fff0b4087a543aaa15550f9a870525bab389506004d7563aa225d58f9885a0273ab145314eac574c2ae131d5996a89b5243ab1f1b0f4d87f6411f136d58e6085d824dab14250a6c85ca4655132d58a5985acc28a61553042989356106617d319ca4a356284a1fff05c2877343bc214889baac24243ec609c30f968724a66ab31010f3248d563ca61d0b045a4b55612121c910e6449556180209ab048d85d842d8209989f2ac7fac3d3614e9057c499562f162425152ac514c289532558a12870547b2a14a90ef485fa42ad21d25182ac5f643c71205584e585f2c28a60b530429820cc3fa633958ab88f16412e13d95840087d04382935958a1282814180a161694cac70542aa931958400850943ba6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa530fa985ecc3d1617cd0bea87cd416321c1905cc859a43c9216810a98825042982155114cd8d66c3c521d2905ab87d5c2b72160515ce4d66e2abe209b1e4d8c26a53370c01043687d9411ca1ce504b7823bc39de1cf50bc68f46c3bb53c9b860085dc4384a1e510a538ac6c154d309b85af88c6a41371c25043685a8c2a06174f04178ac6e2c0a339d100d48c6e2c8e2d1a9e8dc9bc43a192d1b908d82cac149e1c25100d858143d9d211b8600821b43ffe14ad0e95820ec2a760b3b0f20850743a3e1f950b2f8797c115a301b8bc682c3240371deb0e4d87ea43b7137eb840082dc43f5a0be90e5985acc14a615530fa987b4c2f661e8b0e6585f4c2f9a0b8304ea85f5417aa166d045482c64383208590fc482c4412e216810ee88530241d708010a1287eb4154617ff0fff8c0ac6dfa3c2b16d5850a414520c0704808fa6429661cb3055985acc28a60a530f298554c3f961cd30bd985d2c3de6084b05e58788c124617030e318784c2c2616a50ad687e142d9a15bd040882c625b57166718d54d6ae72f2310092d5c7eb42f16267d04254c6ae16de3caa90d5c509413961dcb0a298794c4f8a1ef315184caae54620bf09155c731416d13cab92558990c148e3c429255c200416e21fad05518d7f439da0be90a258712c1496145305298794c139608b30a39850ac3c4609230b818718c3c260a130fa18fc0c29c21ce10e8087e6416d13c2b8fd6823b429da09c70ef3855b47e05302b99198df2c138e1de71ce94df2e10020b710a1287eb415461fff1725872043f2214510e28878044ee609cb0ae582f2c28a60a530aa98512c3f96152b0599855cc2be6148b0b598502c2fd20be91bb9859d414ea089d0f6685b3439da1ea90e31820542cba0a5d0a2e854e43aaa0a250e568544a5c97080105b8850943f5a0aa30fff8adcc110216010e80853c415e2277304e58572c3b960bcb0be58514c14a61e530aa982d4c3e661c730e7982c2c28961fcb0a9587b4c166615730479857cc29161ef30e858212c2d66140b0fe985fa417d237731df987b342d9a1c631c05851b42cba0a5d0ab4851743d5217d91305872b41226152d0eaa85a947da20815051c859d24c1714250bff87ffc175a15130512822d42a721fb50aaa4e02e284a1fad0e76872a4388a16a505628531416d13bf38fd687ffc2b5a3ef30e76872a4113a1e750a3a82744136a09f504b84fbce284a1fad055187ffc28da15690f3487aa461e609130a9685a947da20a39053a4c3ce284a0aa30e3187b145311377384418ece24ee7092304418b24a56e71fad11298c5cc28a614b304e582fa43c460a5d15914c5ce15460853041982c2c28961fcb1e598f1cc12463a3311f24f1ce10021fad0fff8572c3b960bcb05298794c2aa6148b042585acc281615ad0bf482fa4436616810eb48288439da089d0aaa8e28a43670801055187ffc2e8208c10e3a879d4136a170311204f2ce10020b710a1287eb415461fff04e687b3417e21c630b628e8cc2b961dcb05e58294c3ca61553047987bcc2d6616a50bf482fa4388a1ca91b19c52a45cfa1cec9d19c788c16862b229919c509415461fff0e5b8fa6429661cb3055985acc28a60a530f298554c3f9608f30f798212c17961e23049185c0c390634129ce9c20043f5a1fff11298ff8c2ada26430bf482fa414ba1d690a2e8788c139615cb0ee58514c14a61e530429820cc16161fcb0a458212c2d02174104608c54c2b5a1c750f3a826d42e06275c98a9c2dc4284a1fff04e687b346f9a0bf111c885b1465b92253840082dc4284a1fad055187ffc2aca17650a0f854042cda2c9304e58572c3b960bcb0a298294c3ca61553041987f2c1666148b0f7985acc2fd21ea90e41859d428ea1709051c87b3458452c938a1282a8c3ffe1e23049185c0c390629130f5485fa429661cb305598514c14a61e530fe5823cc3de6084b1a094a44e284a0aa30fff874cc166617330a298294c3ca61fcb0b7987e2c29e634138e318784c2c2616a50ad68273438893fe3840087eb473463ae315918272c179614530aa98214c289616b30a05873b42fd20be91f71c2274155236e38aaa828842d013ae3840082dc43f5a0aa30fff87ff418060a0305368a0b46bfa09cb0ae58772c179617e905f48514c14a61e530aa98214c106609330599855cc29161ef304258502c7b4609cd05f88d18c2d0228630510872b43aa93463840085d04118216749431c2004284a1ea90b4087f04144214210aaa879243f6a0a250a9c4f68e10020b710a128da8c3ffd39a38fd68e28c14da169f16de855843f2d36a38ad6829d428ea1f410f5485b4414720bf10b2485a92494731011e414e28e3ffe282315918272c3b9614530f298212c4846242c9591c2dc4284a1fad055187ffc124620c3044185c0c390609cd0e768512c149614530f2987dcc15e61c330a158eb6258470bf1116c8718a484717ff11aa8772a50470b710fd687ffc2d9a20c304e58572c179617cb0a298294c2aa60b530429820cc1416144b0f698542c291616b30fe98e2e415aa1ced0bf4872a41106089d058e82aa43cea16350e848274241871fad055187ffc3c460923044185c0c39da144b05258514c3ca6178b0a158e7842b5931438fd68ae0c12da156d1e218990e2d6638430aa985c0c179609229e21c7eb417d222fd052e8f91270870aa30a5985acc28a615530fe582f2c38c60b430f114ae0e3abe3f0299c1c5ad4156a149f12c187e7a6b0708910f204960e2dca20609cc1c7ca42bc217e9058c8c8c439652e838fff85b343e6a17ac9d41c216c550729e9173c4ca0e3cca0b2b042d4f20e650220d09641c74ac2d560b2b0f55821ec2976328105fe4fc0e10020b710a1287eb415461fff1afe85fa417d21f291efe8514c15e6178b04e58a0b43c4609230e7685c0c38960a4b0f258294c3ca60b530a99870cc28561d530e3185a043c2616130a1087f042d4a15ad0f248222417e13dfd8fd68512c631935fd8fd6852cc2d6614530aa98512c1796282d0e764dbf61106) (ReplayFast.packedGroup 6 0x2e4f04134b2be2e420c010bb8870947b9e0a5104a88702414120bfb0b1385f9c3fe2141717a8889242c9a1fcb05158514c16a615d30b198a8bc110a0b050a138ce54294d2a2f8b5187ffc295a25870efe82ff45d92157b0ebd82cac3e560b3b047d82f6c127620d116e4823d42fc61e2c9ee7c7eb41546318f0a7687ff410060a0304e38771c28de14bf0536855b438fe394f0ae98774c28a60a530429820cc16e615731f8387094110a1505058287e5c3f9e0b4f053c8f1642a712d4f84b882d4416620bf09ca7c709462a22e59132787e5c5c9f088514a888f424c9f09710ab88e13c6b1e08530a298dd745b1e302712d44e13e100217ff0419870cc28a61e530a598252c6eba16530eee85d044fb2168096c7ca63c3849358f8e128ce54169e298f85828fc1a631f0c010bb88709410da2f51165d889243f96082b0a15870ac1456145305298794c2aa60b530ae982ecc13e6090b0a3982a2c2e161db30f05858cc3d6a32f70fb082b842dc216090f048581c3d021fc70b268bbdc4b0e1dfd05fe8bb242af61d7b05bd82cac3e5614ab059d823ec17d60a9b0e358b72459020b910eb0855842f4a08070ab88ce542aa214870edc8fbde133a1fa8977bc7094110a0b0504038ce54290d32f7840082dc44aee14e10e7085a1c168e29390b51877f417fa1e7d055e87e646ff617070e8382df410fa17bd1abbcc1e43ec525778e128d8dc74ee1e370b5f82214160a159719ca8793a74ef1c251b5b859bc136e33b70a2b87414120a2ff10fa7850bc47a23fb7964188c94157a150f0b948a2246f3133b7840082dc4384a339504b8855c43e9e16050a1787cc416622eb7947a85a026d6f1c25043685a8c110a1f050582859347d323e371de8874ac2e5608ab0b558b20c16561f2b0a5587aac10f6157b0fdd873ec29761dfd16e48f60416461d13109bc55742ef93e378b8b8ce542f1d363797ab8ad5c786e2a378a5d87aac2d563bd09e1bcd0dc29bd2c378b98825c2686f164d181b8b95c3bf928379a1c874aa606f1fff0e3d8961c29560b7b0a518c1c461421d430a67872bc396235d78e9685fd24baf0c01043685a8c3ffe14ad0fb1822b42efa17e30ede8557416ba1d5d19bc879043f5209211f8a82c343fb21db50e7c8c19a5eaf0b7105f88542460ae2b578f1b85afc2c9a26570efe8b95c167614bb059587aac2af616ab162b4b95e64423657989c855ea4caf087b0e3d82cac29561d2b05bd8b15e39460a430f278ce5447a21596982bc5dc42d4633a70a6f859345fce0a850b4287a1429ae3a97043d871ec165614ab0e9582dec39460a430bc78ce5447a217169d4bc70943bfa0bfd0f3e82af4762e0b3b05958216c2af61e650e518290c2f1e33950fe485c5a762f32210abd85dec16560aab0e9587a6c2eb6301705978c8445c2e3351043b4b85e10da20670afb850642f7a2e810a0e8743c2aba0b5d0bcc823e414d214ce980bc21b4142a0bbd1bce4bf9e2ee21c25043685a8c52a225870efe82ff45d92157b0ebd82dec2ef60b2b0f95852ac155608eb0f8d85e6c3db6083b059d85eec11f6096b05f582a6c17b61c5b0bad8242459023d8116e487d8c2efa2c710ff185f8c2aba0b5d0eae890a439aa1515172c88f443f5232670f328b5342a9234669933c5dc4384a15c50a648d19e10720b0d0b5c876d460cf2e49047a4819e3f5a3fbb0bf082b543e321635048e8f0c2674f16a30f318298c4b4e2e590a6f4969e180217710e12821b43ffe14ad1f4c8821c684e17a50a6f859344b0e1dfd05fe82df42afa2ec90abd875ec16561f2b047587c6c167608fb04b582a6c17b6093b04848ff045b923c830a0e8b2045e0e1e2d0f4e8267410720af50b5c82b042c612227843d82cac11d635f49a13cbb1c283220270a878c09e464a3bd09013c5dc42c9a25870efe879f416fa2ec90abd82cac11d60b3b047d8242459022f070b7b827dc7d8f0a690bcc4bb1e2ee216a3048c8831c29be164d14a88961c3bfa089317648851c2af6361104844831e10da16a3047d873ec165614ab043d855ec3e761dfd05fe8744c2afa141d0b4e85c8c29bd21478e12821b4650e14df0b268bc1c4b0e1dfd0abe8bb242af61d7b05bd82cac3e5614ab0f8d82cec15360b9b0e2d820e45b92141d0f3287074168a23bb1bae4961e69823ab110f08dd32630f1fad05348a22413d20bd9048e871e4173a1cec9943c2df43bfa087b0e3d82cac29560b3b05bd8aeec29bd2087857b8fc1e52a23bd09783c570c2946157b0ebd82dec16561f2b0a5587fac3d36083b059d857ec17761c7b113d8834417fa27b10b3e4e81e2bd6081b04cd8928415f208910a744d01e10da08fb0e7d82cac2956087b0f9d8cd0417f937fb840082dc411c21ce10b8c4cfee3f5a1fcb0a158514c3ca614b305258feec17d217e90b83879a4446136fb845485fa24df71fad055187ffc39c60b0319de4f3ee10020b7104e585f2c28a60b530429820cc3fa60bf10ab8825c476f71d5118684adee3f5a0aa30a5985acc28a615530a2587f2c17961c6304918788c160608c30e76499ee16fa1c910eac4a9ee2fd208a9163d489ee3e5a17b114784b1ee10021fad0bf482fa43e521e690b3488aea7f77165305598292c2fd23bbb84548cb6a5777164d1e904ceee2fc2326891ddc200418020b290f94826e42d020a310be087902437708010fd685fa417d21f290454855a412d222bb9dbe873b279770b7d0aac4b2ee7a1214249a5dc2dc4284a0af10bc487dc45a7608450b528892415e61ef30a298794c28960ab3136d4b4ee284a323b0b5285bcc3de60a530f298732c15661dcb0bf48248c2e523fda991dc50942b0a1d8517ed8514c296614cb04e585fa412463fdb845482e0a5fb70aa30fff8214c126609b304398512c3f9627c50e31856b4175a1c1305668f36c179615530b5989b6e2fd208a905b78cb6e3f5a22fd0e764f36e15461e2304918750c2e860a130fa182d0c3a0637eb0e3482dbc10020c010e1287eb410da1fff0e76870741152171d0a8e85fa43966)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab304059ab0416aa6a610bf49158611821680bcb0d9e848c4261210bc58a954db4151618b7296d02c2c31729147c5058645e2150abf30c20042ba6090b0ab885504386956618a3e878444c3a39ed05fe56986110a6c20b530c20041566080b05f4828843aa942618fda87052f8c3087b0e3d82cac295608fb05bd8293479414461840085094180a15dd05aa823042fd150618e1287e34bf4140618a1287d147d8d5fa18a8293082df4367a1315053e863abe62a104af99e8695426ac136d09ce84106643a12d905ce868d4271a10fe590e8613ca14530bf982d52db431fad0bc58212c28a61e5304298202cb34330f505aa87b9439d971a1840091a843f96142b0a298794c296609f30bf98594cd9421680a350c2dc415461fff17a88a41295430a4b138294a863ca628a8b150c2ad42b3d42a185b882a8c54c21ffeb650c200416e214250fd682a8c3ffe0b550eaa87a5414420be90af482294113a0bad0bd6873b4149627050f298705428562a60bd90c2cb417e15b21840087eb410661c330a298794c296617f30b298292c2d026ac105aa875543d2a0a2121105648617ca1cecb490c73b417ca1680b890c7094a243088531605848616e20aa30fff85d343e9a09aca710c23043ca6080b05aa598862a721ea8a310c2dc415461fff0ba687d343c7e09ad1ede9ab0284431ced044e857a2b8437bc1173c5b086129a4c2192c38c1fc3bfa6d41106851086289a77c1047d8d01c16561dc31f0854086284a1fff04c99eb042d4a35890a2553f067dd2155abbe0c513460fe3ca11ff88f20af78316ab168098602d7831571156685552e78308010510850842aaa2acd04b85770612e215710a1085d042d0155c18ae9827cc2fe615711eca82d52d3830a4524e0c51f44c3a3a9ca8e0c5acc3d66155305a985f4c38162ccca760c7eb4296617f33360c5fa4113a0b54bd60c99c43f595ac185aa9ab069a821faca560c574c2fe62ccca960c2b54286962c184a690b067a222e78be60ca07c3f595cc18bc59550410954cc1971f8ef42e98317710e1285f0c3b620a4d0a51855ec16f61f7b0595852ac3d5608eb0e2d87dac7f821d710f3285f446fd94741847587dac5d095b418b66851d2d68353410e76827747b995341856e8b712c683307f12c3877f459026d419d148bb229a8309dd056e873b2aa8314530f298214c17a65a40aca0c7eb4115217e9050e87462a28316690b405850629be144d0aa687d7ccf016e4185b88214c2ca614530f298574c38664d80ad20c20042ae2097104688c342a48314b1053c58906100240410ae98774c2fa6145305298554c3916148b0b5982fa42fd234630b40822c414421ff4a020ce2e42ae2384f04b85be0612961d4b0a298554c72f9678185b8889245ea21fcb05158514c16a615d30b198e6fc106e1c170e1b936062ae209710b9885d4417e14581845885cc45d6d59818b518210c2a461f630abe87d72c3031d2b045582cac2956087b0e7d88342ed03080105b88709474fe4c81378087e442de21ce70ef38205c5ea208850fe58e754104d4c8185b88709413e208c704e38791c2f8e2f51044282c143f961ffb04438514c29a229d4b780c2dc4384a0aa325808721411ae1eaf0fd78ec7c14dd4b018e1290c04136e1f05199f50c06384a41010ad7851bc2cde224917a8822142a0a0b050fe585c5c299e178f0a298574c403d41018e1287eb46efe62010e36825b4177e1edf0ecb854143e0a0b050ee785ddce002094eb100c70943f5a3cff0a8287c14160a353f17ff829b42ada1ddf0fcb853dc169e70018a688cb542ae240019d378fffe731215d297ffcb2ec44922f510fe5870ac145614530aa982d4c2ba60bb30ed9858cc5dee32ff0a138585c2a2e246f136f8c09c3c2d32ff900f8e2e42c9d3cff8e3f8515c44922f510fe5828ac28a60b530ae9858cc676d377f8e12822145fe21d05048287f1c38fe0bbf0fa7850bc5ea21fcb0e158514c2aa60bb30ed98fedc49b93a7f8a6f8b8fc437e3bd10bc882fec2c4e09a70b7385f9c40fd307f981f85a8a40ff224917a887f2c1456145305a98574c2c66156112df8e2e42ace3bd092dfc509c77a139bf854b8e2e42cbd31bf8ace821a2437f1f610bfd8581c3d0e1cc70ee38251c44922f510fe5828ac28a60b530ae9858cc717220bf8ab08201a7e7f1c251296851f4148a147b1ce887a62667f1d370e5b8b2ec7d312d3f976c854e26a7f1d8f0fe78273c3a2e14d117a88f7442ae12e3f8436874ac2d562c83059587aac10f6157b0a5d877f4394614a30aae894e2607f0b3b0f9d82cac2956087b0abd873ec57bf1dfd05fe8728c294615e316a04d77e10da16a30e518528c3886084318904fb7e167209690f6885a024dbf1fad0b948a2246eba1c19050e8a3e259bf1c250bff82ed444be1fbf0b6387b1c13ce15e7045b82ebc2f5e1fef0b9f87afc28fe2f51112487f2c1456145305a98574c2c6617211f8382214160a179719ca8753a44bf269f0ac382e1c3b4e17a70e17858bc2dde15ef0a0f8787c5ea21fcb05158514c16a615d30b1985c8416e21c251f83822142a0a0b050f8b8733c4cde1f8e934fc2dc4384a0aa3137785214390a0a870f4385a9c134e08d7055787abc3f5e0a6f0b908fc1c763f1f050fdb870943f5a08850a8282c14162e08cf05c789fbc403e15d30ee985f4c28a60a530aa982dcc289615730b598e96448de1ced140fc2e743f3a1c78900fc20042ae209710fa8897524fdf1fad04298714c3aa61453052982d4c296609730bb98792c74b21ced0ab482fa4173a1c789377c7eb4475e1f6d04638731c39ce16e70ad7854fc38da096d05df82dc4384a1721172c85ddc7e0e08850a8282c143b2e1dcf04a78cb5474de08530b298514c3ca615d30e19899be5a9e15709d37c5ffc48de1ddd04a58752c28a61553126a491be10020be90bf4825a4295216809fd7c2ecc2f66145305298214c10661dd319ca48ebe10020b710e128b2bc2f221f91042885fec3d4e1f670ef38205c5ea21fcb0a298574c3ce2) (ReplayFast.packedGroup 6 0x71210eeb820dc2dca2e830b6685e2c3f16145305298282c3da6150b0a458732c7f0a42c90f3a827443a1252c0a164c2a8c29c61d82ae64c7ffc7d3214b3055985acc28a61e530aa9820cc3f96084b0be991a845ea217ad05d68d2443bae4f49bf448705aee9314250fff826dc13260c050aee883ac7d3214b30e5982acc3d66145305298794c16a608330fe5857cc10961c0b23508705416a949498a12821b42d461fff342485ff42c061e0305e387f9c117e15bf3cb09082410ae54492624829fc13260c0535b09a2442f5a644905d653126384a08850b91551265506157ab224c200414fe15dd10759d242d0931f5f3f84521268b125b88b824d3a2416e150499b1687952c0931f8d261050126384a1505058287f3c169e1f3104b48807c4d3a1678bdc4d5624eb115b89840085774124635fd04e582f2c28a6155304298502c88c21680bac4dfa2428bd5589974188684f5114589840085774124635fd05f482f2c144215530a0587552fd131c250aec9ba26156a5c20a744c20cc39165c8905f859a2616a25a88a344c52ac16f57a89a8b087ffab5132d3f0ab85aa262e1217cca544c200410a61c8b0b40822c42d2a1ff4ae44c7ffc2e6235d6a644cca843ba574898fff827342ea20a74a244c200416e238b904b8855c43bbe4c210fc691604387d7f098bb885094384a16a327d0879fc3abe796104af927c4150a168504c38569c2bb242090b8b93424da1308a539f8534261002142522f8859bc180a15dd10759ad84d1222b1d3248857dc2d027a090bf98702c28a60b530a2587acc77763058bd04c20043aaa0b5505109844417d230950a2550826284a1fff04029ad84d12273f10bd682eb44b22600935708514c296641e11b4e8bfd2c01308012d9085a045fea34910a298774c2fa6144b05298554cd58215f30b599b282e7e31425049282c945ea22cbb0fe5850ac28a61e530bf98292c83c145f18e1282214b3e31fc934f8cea0c3cc949f18a12870948d225f310f7c822942a4a15f9040282fe42bb25af0b378cf58494e268f12fb856bc62ee216a32a388f58494e268f12fb8953c4119a1ccd0bcf96b44381d54f1a33882e5c392e142704039d542d1e3080105008779416aa1e55056e8f894d5815f71840087eb4b64261710b4098dc428a6144b35608755416aa1e950af2873b2c6e317ff0fff8534c29660bb304f985e2c169617ad365087b34139a09dd0f74856f410221f18b0b8c7ffc10a616530a298794c2f1676718a15959c62f5a42a105d6519c698e216470f33970842b3d4a718fd6966c4a6825b2131589ab0439da15e505aa531c6158e1ee73438551c6f1624871056387b9c172e6871ae188f79290e36fb120388559c128e44b0a038db08414ce1c4738905bec63ffe1c970b4b8745ca0c230dd2cd896c84c5626ac121d885a54ad621d54a1d8c20043ffe16811fe48214c2ca614530f2985e2c285664b0acd8d7ac410661c330a298794c2fe60a4b356092ac2bd631fff31589ab04956256b18bf98202c28a61e532d58c7f2c109654b0a558c7eb4a682592105aa58ac63ffe144b05258514c3ca6178b0a15952c62f5a64b1b61882eb2896371210b2f5e2c63e8e14e70b6f8565c3c9e094d05218b9e4506e2c78af98c20042ee216a30bff87ffcd6c268913c1882804d5c214530ae9852cc176617f30b4582d2c83c21c4b05258294c3ca60bf30e19850ac5ea217ad05d68bfd4159a42a111509b0c4e8a21ccd0bcf95744b5a232a90bf48703c3b2a09dd0f2a82d04686215bd2e2885f32b8632a83043d5b0c616e20aa30fff854b43a5a2090a218c238c38c578318400870943ffe5b210b409cb4413ba6ac10a258292c28a61e530ae9852cc13e617f30a158bd442f5a0bad17fa82b3485421c150f2a8288413d215d93a28957462ee21c250b5185334399a179f0b6f8565c110a094d2d688703c2e521e4f0521850c4ada31ca3047a875ecf5a31f2b05ed56b4628fa0bfd1b148f1b2e5a31fad0fff875fcd4c21e530ad987ecc2c16142b056a8bd442f5a0bad2150965442fe6140b0e058964428a6155305a98512c2fa61eb305f485fa43ad21ced1e3c822a44542155f05af8709490a278513aa88725ce2421d9ebaa8c7094f7822e790f0b9a7042a2d59518400870943f5a1d5505aa87a542d2a0a2105f4852cc2d6651c10a298554c1616144b0be987ad439da089d0b8e87474af2215d93a285714616e21f09044487c62e8a31c2505af9214480a278518ab38509cb4c20a66a428c251c388e0807177b9b08280a31c2527c88725ca2421d9ea7c8def04ef232e79054b55e462ee214250b5185334399a179f0b6f87f7c2b2e097f0b3f821343efe157f047f853fc39fe0aff0b7f87bfc13fe15ff0eff82dfc17fe147d0bbf8703c14861e4f1d848812451f21f450e0c51a46100214250fff92c442d7e099306028577441d66b610bd682eb4d1227491b24897c442d016491b5708514c296617f322305a24610a61d530a2982d4c296617f30f2590782be23080135308794c285650112a08984443aaa144b05108a2529623142531888301429bd6311840087ffcd6c256e12d909ef8428a608530a2587f2c2d026ac117a885eb4175a37cd23085844610021fad2a08875543d2a0a210e7682fa42e3a35eca308c20043f5a50112a08875543d2a0a210e7682fa42e3a16b30aa982f2c124614deaa08c7eb43fe61c0b052982d4c2be61eb3126c87052a023080105aa8502c3816155305a982f2c3d660be905108af8429bd7be1840087094296609f30bf99078414961e4b0f2982d4c28561d5317a885a045fea6ca10aee87f1c282e0a5f0bdf8515c2bb25c20a0f0c7eb4d5824ec105f487554edc3165d0e7655b86d5c214530a5985fcc88c214deb570c200416e21425055187ffc1066144b0fe59ab045ea217ad05d69c38417e20bcd04448718c12267760b870c200416e21425055187dc42c9227c50f719dd862d4a2cbb0f79938842fd17b6185b8829242e216b61840085e2c109614530f298214c2896)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x146f0a5f876fc28be404922445a2163aa60b530f259a6e2a10b080105b8850943f5a0aa30fff978142d0208530e298594c28a60a530f298574c29660af304f985fcc2f161d8b0e19855c412e217e90ad68512417e21751058485a941226172d0efa85554113a1c14af02c7eb4cb7214530429820cc2b16144b390282fa4eff21d6918c65c81610020b71055187ffc39660ab30b598cb5414a61e530aa987b4c109617d30ad6855c412e238b90a248508411620bd10b968244c7f6977f9b6fc87eb2aff31fad0fff872b4fef2146d04ee9cbe4abf265b90a298214c10667db936fcc2fa42fd2089d39e0557e610020b710fd685a0410a61c530b298514c14a61e530ae9852cc2fe60bf30e19855c412e217e90b848227417e21555257cc5cc43b2972f9840082dc414020aa905f285fa429661cb30b599c9e428a60a530aa9820cc3be61f530be9876549fb2298d04b85fde6100277b9050087d7c10020b710a1282a8c9cf20add35608512c38960a4b0f258514c14a61e5305a98574c29660af30b45822cc38661d530ab88e2e42e82170904f482fc42f9a5fd90f7185a929cf308010fd688534a8f2165d393c85fa41182174135e05c9e6100216b30f598554c16a617d30e05855c43e821554aa3cc2dc417d2391518fa852cc2d6632d50a298554c666a08530be9825c410922bf51eba5dee6937269b90faf87eb439da6139211c875a428a60be918fa8214cfb731cb30b598294c2aa61ed30be9928e2cb7308010ae9852cc4fb20970b4dcc7d7cd58149b98a258292c3c9614530f2982d4c2da615d30e198754c947156b9840087eb415461fff299c870a4396e09010b80879b43ada329904db852cc39660ab30b5987acc2bba20eb0a298294c3ca6155305a9877cc3f9615f3042582f2c38161c1504918788c2aaa1d950ba1857d438c61ce30ad654ce63ebe45d90a6f50ce616e21fff0a5982acc2d6614530f298554c1066084b0be99a4e62b5a157104b88754461216139840087eb42d0208530a298574c296609f30bf9855c417d2165d21308555294730b710ab88ce5471722bcca11cc20043f5a14b304f985fcc17d21d690a1087f04f3321ced0e258292c14a61e530a99870cc285667d8afecc5094118a22aaa7ecc2dc42e121f090a6059f6616e21425055187ffc395a09cd0f66888a417e163d995418246a87b321d10a125f76616e2142505518718c2f9a1e13044485a928bb308010fd68577441d6675927ac96b642fd20be90f8e82aa4124609cb05e58514c2aa608530a058db8ab5b30b710a1282a8c3ffe14b30e5982acc2d66145305298794c2aa61fcb0f4587bcc10960bcb04918788c16061c630b098784c2b5a16a5044485f329eb31fad044e85c7475f967598fd6896acccb20be930ac9f5643ad279990e768a95413e57d59840087eb4a0b2168104298754c28a60b5304f98272c3c961c150f118d9f439d961598fd685fcc281614530aa98512c17962bbd0e765996616e21425055187ffc29660ab30b598d7f428a61e530aa98e10c2b161ef305e587a8c12462b7b3c2cc2b8c39c616a50ad69c1662c92172ca82cc7eb4af3217e90b598d7f42aa60a5d05e58788aaf3308010fd6852a4118215550b2e873b428961c4b0a298294c299609cb05f98248c3c461d9505c1857d44df5799984008280414422994a4ccd7704100171998a12870943f5a0aa3367482a4c3f2652990476853b43ffa0ba30ef3829b42ada1c7f060292122a5331d5f040087eb4ebd24be93b8c855943aca0b870ed385e9c2c5e0aef0b77877bc383e1e5518808502c72f215530f8b85f4c49997719bd8c85d9c2c6e6b6130905ec6610021fad318c8709c12021e6d3ba458c6610020b710fd69a2449c321e0104788205c2bba20eb39d49fea42fe6140b0e058514c2aa60b530a2582f2c3d663c7ca70cc2dc4284a0aa30fff9ad84841217ad05d69e0642bba20eb2c0c93b04f35273a90a298794c11120bcd0fe587bcc662178198b5f91fa2b03308010fd68577441d664913fd485a042fe61c0b0a2982d4c28961eb31334873b28fd314570b3787f1c282e6de8a5f4c5094180a395d0b3787f1c282e16bf36f4c5efc14fe35aabaf4c509493d20c05055f8787c102e09b733d0527a610021fad3b74855943aca0aef0f0f879542bba2d44bb74d1ba42ece16373cb051ba6100262e939748709c12027748b974d9e84c4d20816b174c7eb43cda3845040b99e82d9d3080105b885094b15214810e4085e443f221c510f7885fec3d4e1f670e7382b9c3bce0be73d548209cda121c2520349b5a412ce636922b48e114a2420816b1b4c50943df20c0527548205adad31fff174185b342dca2c410fc5515a6384a6269040b82214dcd26ac10a258d71428a61d670bc59e9a2dcd34a6904058db143ca61d6704259e9a6149a2e8321608259a94d30b550b7298b0412cd62698fd682a8c3ffe15dd12d585eb4175a15cd18f2873b428960a4b0a298794c1396142b1cf08788a80d37e890e335fea63f5a0b550eaa8705413e615f30a298294c28961cb30e768597417d173a98fd687ffcf3521e53042585eb49352092305e58554c2d66140b33605e6a63f5a0ab3040599b0293531fad055185c7439c60b550be687fcc14a61e8aa754c50942bf20bf90e53920a4114d7aa98a1287eb4100a15710ae985f4c28a615530a2585acc28166ac10bf482fa416aa1d55044e9db82b15308010e1287eb43ffe56290ab287594170e17a70b1782bbc2dde15ef0ef78507c383e1e550bf98202c281614530f298554c10661fcb042582f2c8d422f510bd682eb457c2156f1eb09b0c43c3e62a10fb7853bc2bb27e89302487c5c3df22590ab14c2004284a1fad24a48581c2c4e14d70b1b878dc3a6e0b370e5b82adc12021e6d3ba48708cb99208a5040282fe4f3921c16a414c30042ee21c2504a68290c28623d110e51855ec3af61f7b059587cac3d5608eb0f6d82a6c17b61f6b1fe0875c42d621db104d8824243b6a1e410b228eea429e979c985b887ffcfd12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x157aa4dac520ce36b1c6305a1873b2c36b1fad0b6e8537439d95eb58436820f42c7a141cbb5ad7a5411225234b35acfeb4620146b58a12821b42ffe16e92f6a85d6429b208d90feb8237c16be176f0f978557c3cce16470acf85d7c3fee148f0a3e878449c6a0b7d0ebe9c0d4866a48352b3082e4410d6146b059587cac3eb60b3b056d85b54283a1c9d0a9a50cd610da16a3052c85244a46a5e3505fe9a4d42d3238f1054e8ffa2d26b091b0e8d82cac3d561d2b0fad85b6c75d95e358e1287e9470d94e358e129e0d4292252350afe87e94620208fb1cbc82cac4e6952358600821ec28f60b2b0f95874ac3eb60adb0f2085b543d821534bc1ad20d42bfa2227214a520d6e3aa1c24b81ac70942f4a2d0cb01ac2c6c3ab140358551852cc2d6614530aa987f2c179609230f1187d0c29861c6305818d7f2e7ab1c253b7285a8ac7ab08eb048450f56154615d30fe98514c16a61fcb0be58248c3c461f430a618718c1606214cb8eac76943f4a1c650b328bdd417215ed58a12979543e4a6754bb6ac20043f5a179105fd8589c134e17a7047385f9cfaa952d5840087eb410520a0705138735c3dae09370b9b85adcfaa944d585f48f1e43cd21cecb46ac297439d948d58a87871fc136e0abf0be38787c14de0bbf040b9dd56e3ca575594808b182ceab08010fd687d7c148e1d5f04af82dbc2fae16670b979f55658c208330e19828cc28a61e530aa9852cc2fe6165305259ab042fd20be9218a873b4b38a2e7caf2ac5094c32a0c05040287cbc2abe1e670b23870942ffe1fd7046f82d7c2ede159f054b8537c2ebe1f933d125d1562ee21c250b5187a942b8a1dc50484823ac15d60b2b0f558726c2df616b9042187d8a9f2b1c25182e826e4148a1fa8a3cacaa0c3bd57b9595418726ab72b1c25043685ffc3bda0ac70f73826fc2f7e1f930aec990929b2b0b710551926543ffd6595bcca82dc28b2b1c430edc5e656106609330f2482fc2932b152d0e9689042a32b2e690a7c5865616de41958eaf94a52fd2b3faf30b057a562ee21c25043d851ec16561f2b04758586c2a3609090f0c825143d3152958b978599cd92942958a3e8784473da15fcb64ac5094ea2a092505928257c892b333f0faf8bd44597622490fe5850ac385614530f298554c3a6617f305259ab042fd20be9052396c563f5a3fbb2e8a90c5439da59c50f5450c5610023ee30fd65745610022d790a548b9f2ea2b1fd7360a55456384a0ab90f3287f243c6159158a1282a8c3ffe4f6505968cbf42d49411585b885094384a0aa305ab9ec943b0a0a170b5287f24110a17450489859243cca62158e3182fc411c6150905a25b0562ede69e4a60ac2a8cb02a17cd20d285b8c38326160ac0ac2dc4284a0aa30fff82f343e121c630a8c82b1438316fe58a18870943f260a4304a6853d43bb60bdb0bed87f6c16561f2b055587aac3e36176b0ebd85fac2d361d710f9187ea413721779041c5a7962ffe55650baf5c79614966ac11fdd5879610861722a0f2c76142d497ee58ae9852cc17d249990bf45db96172615930fb159b9638fa141ca372d0b9415ba4d24ad72cdf2c6dfa3142a572c70943cca1eb90ebc820e285cb08010fd69349465aa146d05f485fa43ad2165d0a5485a0410a609530a298554c12e609f30bf9879cc64aa1554a7b2c2dc43ffe08490e2485924cfb215acadb2c200416e20aa30fff8212417e217090ea8856b42d020913045885cb2aacb0a472cb259596b5b236faa2b2c5b4c2ba62a98acb2c257c384a56b90e1187e4c2bb25b24a0b2c21b42d460bbd0fde8ffa29ccb0b710a1282a8c2ffe17290ec28a224834a1f712c3282774d582144b0b258514c2aa6097305a59ae943ce615bd0a718b622b0cb0b7105518feec54f672250f29852cc396627890fd98514c14a614e30f8c871cc2ae61d09182a5ae96284a14b305d982bcc13d261610ecc85a92bb4b16a3043d8b734eb4b0b2b04218b872cb4b0b710fff8512c149614530f2985e2c38667b210ad65069616e2142533529ab047f762a7b0f299a892cd4b0b710a128512c149614530f2982bcc38663420b152c794c14966ac0be52c5a8c3ec615430f6185c8ae94b1fbd0421870b4282544a5860082c5439820b34b452c5dc42d461fff0a56876241026162cbf92c21b410f6147b059587cac16760a9b1dae85072f64b31d5269256c962c8e1e67209252c96284a1f45053485a9459760be905798a954d5814d258fd68cb5444f265258a258292c3c9614530f2982d4c2ba61c330ea98ce52824b17d72f62990943e5e08df2b125d896139a1488ab12c557c2b3e4625854b9e896fb8a17dd3f445a89638662421165d5c89616e2142505518feec67f61e530e31870cc3de60ac519555909610da16a30a5e872f4172e5c310afe5c096384a086d0b518580c3c065fc5842b82f7c110a544904a687c8acf8b086d0e9585aac16561eab043d852ec283a1c3d05de82ff2fb8b086d046f82a5cfd121c3d2ae2c5074cb8b14bb22e2c7aac2d562e78ace2c20043f5a16b30a0582fa42fd2165d046085552bd8b08010a1287eb4154617ff0fff95fe4dc8a0a01219c9151417d217e90ba082aa411821f290ea0855c42ba61dd305e985f4c28a60a530f298554c15a61f3304d9821cc16e61df30fa5878cc1096140b0a0c856b42aaa7b610b2e885343b2a080306018280c3b46704904be85224144a1f99292082da28a8b414524a28514c289669b8a4a2c2dc43ffe15d30bc59a4e2828b1c330f298292cd3716e45840082a8c3ffe5085046e82b7413ba0a55344285a04a08a08330a19870cc28a60a530f298574c2f161d8b0525825c42b5a6ac10e98822c43b46172ca822c7eb4154655850a298512cd582218d0ffe8200c18060a030a37852fc3b7e145f202492a2489121c3f0ee99812414a61ddf0a45851d2ab0b0b710a1282a8c3ffe16d30ae982bcc2f16157104b88e2e4672a15ad0e9887cc411620bd1058485a941226172d0ec582e2c14a61e5305398712c3d961dd93560886341586) (ReplayFast.packedGroup 6 0x2ec90abd82dec2ef60b2b0a5582aac3fd61f1b0f4d823ec38d61dab0fec8f604b9ea459d057085b843d020b8105c887f242ec1459db89095874933a0a96b4cec5f848349499d8a1287ffc139258ed2f4e85cbcd9395e9d840082dc43e02088104708231c3f0e1d070b838c604176617b30a298294c28961cb33560928b2d93b1425043687ffcbc3a151f05fb87c3c3cde09d7043387c7c293e1d850b94903b451120a8d0b6785c7c2f86631d35d28514c38e6144b391685d14e9da22f8b18ec2004284a1fad04928bd44597622491d8487f2c67f626d50b348514c757a16810ba9878743ea20be10a60578763ffe1d8d38cc9d8763e6a159eab0ec509415461fff0fd18271c2d3e145f0fcb87cd413921ea10ec69c662b83b16471822879da983b161704308a7c2a83b178b26ba8212a883b14250fff98ab4139217f90b909afb4b7da6fed29f697fb63ac21506b7f6c5ba4a7da14250f438731c160e14d925f656fb63ec253ecb5f6c771ca7d94bedbef698fb4a7db56ad0e1258fb62ff617473c765f7b6180217710e12821b43ffe0a8d0aec8c1fc4b0e4cc105fe877f415c216e10ba382c1c2a8e2ec90abd82dec165614ab0ff587c6c3d3608fb0e3587f647b020b913ed68569451121c870be188754e9db0b5d367a553b618021771052899ab2f1db17213476563b63d421d1eb476c709498da15d92076543b6d9d260edbe669065281db307f26108961c17fa1dfd055e8bb242af60b2b047d8f604c4da6d6d2ab682dbcbc5a62c120389f334108d6d6d844782c3cf99a1f0eaab6c2dbc284a32d51fd7939b4fcda1d850b9498584d45a1d9904f45f9b62fee7ccd05fb5b9b653c216a2a736c5094124a0b2517a8889243f960a2b0a2982d4c2ba6526d8b198ce52c4db1fff0b038275cb9921f350eeb531b6384a62ad0a389e1b42c0e56acbc36c8a8460fe258705fe877f45d92157b0ebd82dec16561f2b0a5587c6c3d361edb047d825ac38d61fd91ec09f6b4bb5a32d505c38fc1afb5b1f072660576b6180217710e129330438c20ae10b7082024160e0b910b1885ca4511215a51517827a4390e1db50e3485f0c11f156ad8aec93302cd5b0c010bb88709412a21ff10aec8a8bae55b1735235098a82c55b20bf1de850ab62ee216a30466853343c9e0a432b68552b63b6a08f4b256c70942db26340bc56c300410da1f6504728213c39aa0a430bad9fcb656621ca2af96c709410da16a30b018540c3dda174f21968728ca05a0a450ebd87ea43e560beaa196c21b42d4616030ba78c1745c621ca2aa96c21b42d4614bd041f82f3c2dfa17c30e3d91a242945612d8efe8d88439de2586af16c5ffc2f2e1497044b9f334b45a6ce8a316df33484125a2d8b9a90652d45b43750a12528b689aa1facb916c50943f5a1d851d84950b459761e69153d8587439d9542d8a128a2242e521d850bec85a94127236d90b79540b614861ca31718826e2ff9b08010ab88d75412e14fcd85b8850942ba60af316da51f36b99a1424bde6c2dc4e59a15d30ee982f4c28a60a530f29824cc16161fcb05998522c3c561ef337668a4b428ea0a753a4485f943fca14d105f88f4f4b22a1ea8b766c2dc415461fff0a96874b438c60bf121ec85d442baa1e74b966c2dc42ae209710ba88c242f99b4b0d0fff57336288a43d90fea85222e99b1fff334685cd43e6a17212fc6901343ca61c330425850ac1256684d046e9eb04289614530ae98272c2c461d430bb787f5c2abe1f2f0b238799c7cd21c250aec8237c16be1d1f05b882a8c3ffe14ad0ab08ef443a56172b045596a3416561f2b0a558597c3fee0a97043d850ec3a761fbb0e7d9323412e231010ae6877342a621dfd0e3182fc4382617430bc485df43cbe08ad05ca8c06ad09b09232a86999642fd2410d05f45013614961dcb3d4657e3610020aa30bff87ffc2d9a5ae53d60873743dba144b0e258292c2c961e4b1afe8514c14a61e530aa982d4c3a660af3044585e2c1396162b0a398232c2d961c330ad9850ac3e161d530ad68588c991a688cb346cbf944e0a7a8dbd608248ab51b08ab19dc88c92951b1c250b32856942f4a14651afa9e5d443da1ceaa646c509415461fff23869cc342b5a670d0b115a236283216132186825f42d0240610b3485b0c13d21ef51ed15dc36180238210bb859c365eba21aaa386c2a8c3ffe15ad39868e782961b1f353cb05cc36284a084504de8278a861b1fff0b6687f9428ea15ad0f7a826d2aa1b080104e582f2c28a61553042985acc2fd20be9055494502821b08010fd682a8c3ffe1e690b34873b428960a4b0f258514c3ca60b5304858532c1396160b0ea98248c15aa16810a54823043a820b830ae68538c2c69680d8a508bfb2901b0aa30fff8214c2ca614530f2982bcc2d16178b04e5850ac12461e2305818220c38c67dd90b09856b2a7eb0a4b3d608feea87eb1fad2cfa896acccb23c430bf4873b42e52144b0a298f3f2b3eb7ac10e6e8512c38960a4b0f258b6f428a60a530f2982d4c2ba6168b0bc58762c3866142b0ea9855c412e247b52db29408285eb1edd1b7e99592b9eb30750a125b3d6180208f90a7c82c8429d164f58b608790289eb1fd105c45e3d62ede5774ac7ac2dc42ae238b935445c3d6284a1fff04c99f9d281eb087b053d82cac155608eb052d905d2aeeb164723ba59dd62f861d4ca3bac237c3cce159f0f3b8acb4bd6a66b531bad8604608943758b528892415e61ef326bac514c3ca6083305e98ce528aeb16c10fd45e5d6384a08fb0b7d82cac3d56085b0575905d66bea1e64bf3ac2a8ca76a20550a6e8788c1246647505a187c0c38c61fcb0a158514c3ca615d30b298ce52f8eb17710e1287a942b8a14130e1682422c8eb1fad0551820cc386616330a298794c16a609cb0525828ac3c46092327dac7c0c936977b58e128791410861eb8a3dac5094154608450fc28718c2f9a65a4a9dac7eb4ca4a205530da873b429060922a6dac5f2ccb6a0b530fe9596d6586e3cfaa2dac70943f26153d0b915a6d65a5a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd334b187d4438e2168104b4827a438721478b4b1c200414e21f310b40852a413d21fb90f1c5798e10021fad0419850cc3866145305298794c2ba614b304b985dcc2ca616732fd18a564757a375d0fce82e74295216810f98829c438721678b431c2004284a22490b5285a0415e61f31174e57e8e3f5a17e905f4891bc39527042b3d1c2cec68721f22bdd1cf5c461415ba38e12821b42d4617a50f229220c3ec609c32ed1c55f42e461c430a0e5d68e13861722aad1c50942e521d851e9e8260c167169a38a1287ffc139266430a4b5868e3ffe6aa30b8f82234cc860b1ea751c70942af60b7b0595852ac11d61c5b14225aa8eea4660a2a551c21b4394614a30e218ad0285470b6b0fb582cac3d560b3b047d87dec794164a390bc874ac115616ab0595852ac3d56087b1d5c5828ecb8a7c61173c874ac115632e10595852ac3dfa157b0e7d891e2b6470c010b608730413317323860082b042d821d71055c876c410716d23965d8892448dd7523b2e29d50aaa470c010bb8870943ffe168d0ec685234d4860ae10b7087b842c0e0b870ba387a041702094704038551cae8625f10b7492f0cea860b3b0b9d87cec11760b2b0f95852ac15560b6b0ef58246c3936085b0abd8206c2e36099b0e7d8526cef861fc93e615bf0e2f861db10a7c5df0e384a17450f5285694d8864f833fc19eb0a978714250e128f5c4614220110abd875ec16f60b2b0f95852ac3fd60b1b0f8d87a6c17d6151b0e2d87f24f98617450f529db0c290e0bf93d615db0e286229310eb8855e410717ac38a128521c7e120b0738f2876143ca61ef314245f30e284a1c250f3285614f1861c870afc9430c591178c38be1876c429f21d710b9c87f62a18714250fa292c9414d22cbb17a882fa4c54a142aaba1c97c4284a1c25046c853643e0e0b0710749d50c6142157b2aa182cac2f8a0b7d301a5d50e5e22086caaa1c5a8c2af61d7b059587cac11f6151b1c7887d8aa28717710abd87dec16561eab047587dac12121fd10eb85990e10da62c10e1e85f74ab896a4384369ae0c387a17dd0a0e852ec3d5616ab3bc85b10e384a16a30ee285f0c3ec61f830f915e10e3f5a246f05f48f1e4e0871d530ab482d4c3c961cecbfc1c50942bf20bf90ec753e0e14861431257287c8acf073cbb0fb151e0e284a1d85165d886ead7075d830a5d87aac2d567d83173c85a5afb073d7136c15760e9e067790b6c1cb9e43d2d4d83853482fa2eb0727ad0e125560e2ee21c250fe287714533159838bb8870942d461ea5274187d8c3f8a090905089440c7e114e83843e8b1c471e20a990e08821a2f50717710e1285a8c99061ea50be282f143ec609090fc1821f458614c838bb8870942d461e6504a28551412123bd90fb15220e2ee21c250b51879942c8a1e451baa57c0e284a0bf93d2e53c0e3a5608ab1e8882cac29561cdf0abd873ec79414b039e888c112e6070ab5159698dd2c6071fad1b628d714d6815d038a7b87e5c3d42169eba81def743ced55038fdb82c5c3d42092ebc81c547c3d421c96b481c705c3d4209d6b881d5d74820551038600873046e6941038bb885a8ce7fa155f325685214150a16850f42826142d0e1ea70a6b858bc2d5e15af0a379800c165e63fd0a1287ffc666245f10b8b82724d0055803a80187ffad00717211de8854bca0071d8d3ffe5800e28fa1e11148e5fff6284a1fad0fff87cd4f99a4aa10e529ab04451a6da10e7687b94545973fdb47e90774bbf963fd9822821da87fb16730eb98b622bbfb0c010bb88c1145cf208772dee8c1fc9842258705db82ff43bfa0a4338be8bb243c82157b0ebd82dec3c420b2b0f95852ac11d61f1b0f4d85e6c3db6083b0a9d85eec11f617ab04b582fac15360bdb0e358716c6bea3d8122be5a3f6284a16e90b908b9e477a2763d27be851bce87a1e0ea7bec5094c87a14250fd687ffc2e5e657d0bb687db4118e1ce70ad78527c3b2e4c210ec6827243f3e1f353f84595f6a2fa1d1ea2bec2e443a22493d0e1885624a959717d957c83002a2fb14250fff969f4180e1c270a6b858dc382e4c2104e4820143b1a626cad3ec200416e214250fff910f4e37a08810a70857c42d0e16010e80853c415e21ffb2dee8c1fc9842258704e4820143b1a144705fe877f48aca1f350f3e8bb2428a67aa939f8855ec13a608730a2582f4416566ac10f69823ec14a63d810ee987fcc3f16170704b887554175a2b8119e65c6f62ee216a30fff9ecf4f57a0a850f42858bc666217170ec6983b4fe117abdadee8c1fc9842258705fe877f45d92157b0ebd82dec16561f2b0a55823ac3e361e9b0bcd87b6c1076153b0bdd823ec2f56096b05f582a6c17b61c6b0e2d8d7d45b923d81219e5ecf6284a1fff04e487c943e2e1e1704cb9dd52867b0c010fff978743e2e15170e4b9f334291a1e97249e82e443c423af8a49ec30042ee21cc10e88879042fe225d70e90824846991763d8a1287ffc168e1f670f1b82abc2dde153f0a5f8703c2b2e089f0a6c82724100a1d8d28765d0f6984214d92b0e590f629b21ff6a21ec200416e214250fff872043f221ea7389094fb49842082704338719c13921d8d0f5087cd4f5517bdd8f5082a5ab7bb17710e1285a8c2872625d05a682334399a0b470fa387d9c29ce1e37055785bbc2a7e14bf0aec93304113e575d3f6e90776608a0b76bf6ec50943ffe0bf9306e85294394a14d90e0796b442f3e1f35173c8565c3d4274dcb16ec21ac2cd60b2b0f5582cec2cf62e80ba6ec7ffc3b1a65251d869ab04b1bb6da1256085eb4175a145317e6583763ffe795d0b908b9e42b2e1d8d3e6691b92aebb1d2b0b5582cac3d56087b0abd852ec6f61735d8e9585aac16561eab0abd852ec61416d5d8435871ac165614ab059d82dec6141795d8400850943ffe09c916308565c10661c330a298794c29661653052585584113e680d3d2ec20043f5a6ac11e3c85fa46c660be8b12ec5094c95a3d112a7691074b83a16e905fc830042ee21c250aec8c1fc9842258705fe877f4157a) (ReplayFast.packedGroup 6 0x73f13409939b4bb6556cbac5485ddacd970b710fd682a8c11ba153d26a585cf43e7a1c6d04b685ddcf69608530e298594c28a60a530f298574c3a6614b30bf995704cb72583305f9870cc2ae209710bf4875543d520b51257c82fc2f697080128e085fa417d249990be98554c28161d5505aa828848ac14d4b85518718c44921fcb0a2992b02f2973b0d30a5879dcb2e61d5f39a98797ac29714250fd682a8c3ffe16e937c596c2c3daa7f8b046e8f3343ba60bd30be98294c3ca615530af987a2c1096140b0bd682d54c096173d045e871b42b460a0f0e0a85f3429b23982b025c5094c87a4208bfc5c5094c87a6ce8b7c5c757c93154f8b855a851f43c224b8b23c5c2ff4acc276b50a48948d297171fff046e9d50c799a0b3b0f9d82f4c165614ab0f298736c11b6084b0b6a85eb4159a3c6ca4c5c7ffcfffa62a1364582374ea863ccd059d82f4c2fa60b2b0f298554c39b6084b0a0585eb416aa0acd05728567c28fa1e11059a5b22e1802159f0a3e87844acc20bfd0f10948d2b1171f8d1f168a2c4614235f50abd875ec16f60b2b0f95852ac11f615fb04fd8716cf5057b0b8faf96c2e9ae61ef90f9798c2ae6170aa1045085a02c6170c010a12821b43ffe5c0b0414878a412520a0705138735c3dae09370b9b8575c142e1e5705eb85fe43bf2080520b987cd416ae0a5725509e34c1486153d040c97bcc14363009055585dec8b695c0ba3b997dcc3a3e1667054b850942ff21df904028799c148e095f35f9825942f0e16d7051782fbc38ee1df70eb792a842a7a78d32f79976cad7e716470acf977cc385e15ef0a3b965cc51895df38b978757c954278d33779890e43b6e1c570bdb8290cbde630dd2ed987e342f8667a33aa157bce8de61facb779c7eb4b2e61e5f0beb87fdc8de73dc51b629b6842f161f8b04258514c14a61e53050582c2c2a160ad50f5a923cc17c209e533e9879542f3a1ceca479c20043f5a1681254485a54173a3f90afb9c7ffc2e6a1d1f0f9a875bc388e7972a3b9c599c3a3e1fff3b0e82a5c86e61d5f3eb98567a86e71d4721695f5ce16de172f0523905ca9ae7166704af8757c148e69730acf5e5ce8d6a7b12acb9db1cc384969738b97959cc152e0b6f0e8f905ce10021fff0f9a82a84114278d328e9559ce2fae7a72b339c509429b209e8bd39c2a5c10021fad0fff9d1cc2aca1d650f3787cd4c8661e54b639c54f43e0a65e2ba39c7ffc3a3e1f353ffe9cd4c95423b0d3fd9823743fae16470f9797ecaff6758dd0fff57ece3cce1c250fff976cca83a17ad05d68bf3428a615d3100f85dbc3cbe1e770f6787814cbc55db38bb7870943cbe0a4f0f3b82c14cbc545b3b32c8cb6af367080105b8850942ba614b30a658272c2ae209712c5987374f5821edd0e258792cca4a0a5305a9822cc3aa65b650b5293f34108a0bf122b282e0c16621d310ba0827a416d215993a66562ce3f5a17e9049187c742c723cfcb059ddf4c2e5e159f2f99c200416e214250fff9b4cc29021c810fc887bc439ce1de7040b8209c10ce099305028e11465596d338a1282a8c3ffe66330bd18271c38fe1f9704c982814505a09cb0ee585f2c28a61e5305a9820cc10961fd31dfa598ce3a3e0a47206985f5c152e08010a1287eb43ffe78330ab2875943c3e1e5504c982814c867140b196689332f0671d5f3419560ce13ca7e60b419d2a8429be14250fff8264c140a61b51c2288a3442994fd3987a873b2efa7172f05239ef4acfa71ee50f5e870d2f7a70a9721698599c16de1d1f0400850943ffe0aa104509274c13260925059282294394a1c7f04db82efc65f149d3840097b4ca3a717d70b405874e284a09bd042287462bda7142504298594c28a61e530bc58272c3866142b0eaf98b4c38fe0a05141658b4e8d42159ea169c20042ece16370577984843e3e178b0550822844b1178d384298594c28a61e530bc5870cc285646a0a069c2bbceea57f538a1285fe46d096f538e1287514586177538bb3858dc3c7e1f3f055f984843e3e265505cf5cd4ed5c65612a9a9cfeb410da7453312982bb4caa61da9040c9554e5a5a141ab2a9cb4b4384a086d0a0d821ec2af608190b918c114133a15c30b95822ac3dfa0bfd0f95852ac3d22171b0fdd8786c2efa16193cc95494e129a64a2b129cd4b41656086d0abd85c8c17865992ba29c3004384a16a3052187e0c28861f630ae18771443aa0b2b0ef58506c10b608190b60851a4e7261e41158096a343b222bad044c87992e7270c0104368748412420af904cd8566c3e560aab0b9d826ec5b923c40bcc9c271412b15993959685072d327172138c95264ea9621ffeb8c9c300410da1fff0a569a04cf6266ae32b099af8ce8260a430f6792c4c3ed217690a0e82ea4de2645b50abd875ec16561f2b0e9587b6c15360bdb049d82aec3c821db51f8a85c5414621cf52df1876743b7a1e2cb789c70942d4615c305bc87d8c3c8a206cbd89c7ffc2e6a1f3523ba52c4ed5c66be32b099d04c14861ecf34da8709410da16a30e519904c2e4608190ae182f0c38361f630a0e87cac3c8a1dbd055d827ec3b3a0b751d185584e10021fff1d868933412e2157123f1822c4106616810a2987d042f161e550efa82eb2e82714252a09c5fe4149d641384368290c175236b10b915a04e284a0925059282294394a2f51112487f2c1456145305a98574ccfc7163323f1c25c4cdc61570adf1c2ef447996be38a12877e429620970a9f1c7ffc2d1a098d0a4b5f78e39f614ab0455885e29bc71de118545d78e2d7a0a8304f15978e3f1a4b02a2f1c7c34d3c579e3854685c7ab3c71d990e0c5a78e384a088530d15c78e3f5a7ac1182c901343c460be93771c7c74d1a94ee38a1285f843f0a1488b371c200416e22c371dbd82fc2d5c71fff0ae982f4c28a61e53041996ac2f9c708010a129b48c5976224933b18514c2ba6097305799a58c2d4a1f5117a885a04105609690529827a461f217730e1c9f302cec708010a1282dcc3f962f51351685a942de61ef305298794c2ae6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d4d0456856d42e1948878fff852b42e461ca30edc85f0c15361d4d0f95828eaee0f14250fd682294100a3d610e2b942ac2ced4b078bb885094384a17a50f5297eec11f614fb0e7d85bec16561f2b0a5587aac10d61e6b0e4d870ec3b76087b0f3d857ac1336143b04558226c13b60aeb0ada923eca7f60bfd27fd85914121217892e03820143ced5c0785b887ffc96767ffb2d7d855c42ea20bf10419858cc28a60b5313689801e2f160a2b10145ffee284a1fad2dfd82a8a9ff714250fd682a8c48724b3b277d96fee2e7a1f3d2b6587294670553fb8a12821b42d461fff0a5687f8cc9f617230e51875343b8617c30a0e820e4acf617bd259d973ec9df656cb0bbb85364141d4efbad7d855c429a21c4f0eab9fff4176d5afb8fff8574c17a614530f2987f2c10962f511216573ee18021c250b22826e415821e30b27dc709410da169d0b3e829142a8548fb860082dc42ee21c25043685a8c3ffe14ad055a82ff4680e1dfd0ff182ef428fa1d7d0eae8557416ba17230a518740c2a861d4d0b2287ce42dea0909047c85e24c0f60b910e608790443ba092d343d9e9ec17e2567b0b2f9d9eef8f63adcab3dc50943bf208050bdb5e9ee3ffe08330b198514c16a6178b05158bd4417597c7b85b88574c3ba614530529820cc1616148b05f8826d4e911687b8a1295b2c141e1f590547581ee2ee208c90ea485c32bf770c010bb88709410da16a30fff852b43ec61e450ea28204c3fc60be3121c85c8c394646bb055a9ef0417fa087b0a3d871ec16561f2b0a55823ac13d60adb0b1d824243a9a1dc3040685034283a1cc922528d60a8d774b3b2a5d82ff4149e14d10ab88574c17a614530f29820cc3f96084b0eaf9cab2a9771771043687ffc295a087b0a3d871ec16561f2b0a55823ac1576163b0484875342f1216f50ee1850743b3a0ae5219d8293a96771d9f0f6f825dc106e7ffca19dc2dc43ffe14d10ab88574c3ba614530529820cc1616148b05f8826d44881713b8e12821b42d461f053981957ac2b22625b0bd287a94c2b67cdb15968feb4d36a483b0fb187f8c17c645b52aa982064608a14610bae874ac283a0b2b0b2d872ec3e2a1d9ca41dd554c284a086d0b5187ffc295a08191822856843a56172b0e5582cac3e560aab0e1d821ec3cf6095b0a1d8576c6e725beb0a2a856d43a9a141d0b7a8270c2e461d030b4e87bf43e26170d0a9897b6ca8260970af6dc574c3ba60bd30a298294c3ca60833058587f2c2916084b04da9cab43dbe7a890fcf5f36e7f5a2b2d1696821b42d461c3b0edd821ec2af6775b0fb197d6c3dfa157d0e89850742b3a1722afadc21b4133a08990b3e5dd6e2ee21c25043685a8c3ffe14ad0531875143fc60be30f7e916d43946155d0ea682034281a30450b95822ac3e5614ab0af587eec39d62d550bbe5856e565a3fad182287ffc295a1d2b0b95822ac16561f2b0a558216c3876157b0efd873acaf55625b8e12821b42d461fff0a568c1142b4214610ec8874ac2e5608ab0e5585aac16561f2b0a5582aac3d561e6b0b75877ac2836091b0e4d8216c38761dbb043d879ec2af6081b0f5d87eec39d61e1b0e7d8526c29761e651b9c85d143a9a609b274d85f14138a1f63041c8210c8b6a16b90ee18ebc29d37086d0f0c90a6c3fd277eb04d4850743b867deb0b918757410862e10a14dc21b42d4608190e4c9626c15da175d1f5685c8c2bc6167cac4dc21b4283a0ae90e2185f0c8b69609b8e12821b42d460931218d82064b7d6141d2d8d8b1c44aba0ae8ad8dc70942d4617c50b2c87d8c3b7a1efca18dc20042ee21c250fd6821b42d460b29200d85f14138a0bc50fb18242417120acd0ef185f8c8b6a1efd0ea1855745602701b05279086c38521629041b85d5c38f214d11cea82dca843714250fd682a8c7f5e581b0e52939b42e7a08bd147c8283ab0371fff0bd68ec34a839701b8a1285fe43bf21d8ea00dc21b43c3277eb0a349b7ac283977eb843685a8c58e2099d13f687d8ab7d7086d0b5182bb416ba175d3e5293dac3df97debacc08770c8b696deb9c789f2929bd7172323448716aabd717711596925aceed66eeb04c49c7aa93d76e6d05fe5c7ae608a14610e9596a343a220b2b05d55bbae2ee21c250b5187ffc295a30450a30826443a56172b045596a3416561f2b0a5582eac10b61c3b043d855ec3f361cfb0e888799417fa1dfd1b9c85fc411261d4d175087d8c2f864f6b8af185c8aeed7616b0bb8870942f4a30450ad0874ac2e5608ab2d4682cac3e5614ab04358766c10f61fab0e7d82e4417fa3781373685fc41521496ba3d5905ac28c27baab0b5c51848355416b860085dc4384a16a30fff852b4bf56352d05958216c3876087b0abd82ff43bfa30450e60826442e5608ab2d468cb843a221e650f95852ac3a9a17f1044987e6c39f62ea10fb185f0cc3c95fab8e12829142c8a14610e8855eae6bbe5ba30ea651eae5a5a0baabdd5c70943ffe14ad20d587a946a5a0b2b042d870ec10f6157b0efe8c1142e5608ab197087cac29561d4d1596877ec39d61cfb2dd1506ae2ee21c25365585fc42f922d2d0e12821ac10b6087b05c8879943bfa30450ad0879642e560a910f9587eaad957352d0595821ac10b678ab0ad09dc32f15717710e12877243cca1f4905c8542ae5d064aa10b729b684be571e550bce873b4143a3f84ab95c8ee42849672b85da8591cf657176f3e9556cae2d46083b047d8eaa43ec5532b85ed853d2c6571d7b1b18876e2fa5714250e1285f5cef961ef90452877e4100a502b0eaf879dcb2e673033d859d04c3cbe1ecf0521829141352535315968f4b42d72699304bc9e5d2d45717710e1285a8c3f1a3e2d14588728c4d1235f50abd875ec16f60b2b0f95852ac3e360a9b04fd8716cc055502b8a9e879dac0571e652ac1857143ec60909043e9bd4aef9714250fd682a8c3ffe794b0b4987a4c124a0b250e5297b2c11ba153d33659352c2e7a1f3d045e871b42eee7e953da58214c28a60bb32ae0960cc2e3217e122b257b2e3abe) (ReplayFast.packedGroup 6 0x4b3ab67bc70942d4673172aab9c59cbcce6f472d7d93bec12e215710a98855442ea271770f2285914faee1f633f73823ac39d60b2b0a55876ec10f6157b0f9d97d6cc74e1efcbebbc5dc411f616fb059587aac3b76087b057597d6c12120bfd0bc49701ae2ef16a3291b989dc16761f3b045d82cac29560aab0e4d8216c2af61ceb0e7d8526c6bea1f63042197a5ac4ef0c010e12821b42d461fff0a56992dc8dae5c070bc48b0dc3cbe17c326db855ec16f60b2b0a55874ac11d61edb041d854ec2f7608fb0e2d871ec6bea15b5045687d8c3cca170d04e28b1c4283a0855327a536de2d4665b73ad285c8acb6f1c250fff852b42dd61deb0e4d8216c38761e3b3b5b85694f2ea74d733ba8d77aed6f17710e1285a8c3cca4ab7042194adc67314ab78b91875e43d7152b7843687ffc295a159d0421828b417120a110a0887ea2c96f0c010436944dcd66e0b2b0435876ec10f61dfd05fe82674283a155d0b918210c2cfa4a8d0bd485264b51a30ecb59bc5a8c11d61f1b0bdd823ec6bea1f63042185c8cd26e147b053d87cac15560a9b052d92b92d26f086d0efe8de04426d5137860085a8c2af61d7b05bd82cac3e5614ab0bdd823ec17d61c7b0fb18b2046f022c7122ba548de384a16a305319c35cb5ae46d7241b855ec16f60b2b0a55823ac38b61c7b332b520de180217710e1285a8c3ffe14ad31d3877f410f6147b0e3d829ec16561f2b0a5582aac3a5608eb0f8d87b6c107608fb0f7582a6c1276163b052d8d7d4107215b51aef87ae4145a1d4d0f329fc942a461fc50a49824242e1a0b89042a850443c8146d7ae0382cc43d9d5ad78e128570c3b8a74d70595823ac3d3635f50a7c8799411724deaba6bc709410b6157b0f3285c8c6bea08b928ca853aae1af17710e12821b43ffe14ad059d85cec3e760b2b0f95852ac2dd6085b0f1d876ec39d60a2d1afa879944fda1fc504ce859f41212149905c45555e384a16a3055a9ef049e4e54c72b4b92704c8ae7a57059d87cec165614ab042d821ec39d666578efe8d7d45bd97a578600821b42d4674a7374b851ec38f617130f95852ac17d60b7b0b608d3742e456457b42b9be5c2af62cd105bd5a15e2d460b3b0f9d82cac2956087b0e7d8ee0417f96f9786008709410da6e970ad298e5c17fa20d104ce823ec16561deb22ba58e5e180216a3043d851ec14f60b2b0f9582aac3e3608fb04b582a6c13f60a5b0fb185b04e94a08430f1897a5e95ca1722b74bc7094f2ea40f5106855a5e384a16a30bd287a943c8a14b93f8b87d8c11f614fb0e7d85bec16561f2b0a5587aac10d61c3b043d879ec2af615eb04cd850ec13b60aeb0ada923eafe2f1fff0a5696c5c1676307f0595870ec2af675a30ea656c5ee94e1c7b234490d9ae62f51170abd875ec16f60b2b0f95852ac11d61f1b059d823ec15361c5b0e3d8d7d4fbce0ab510685445e2ee21c250b5187ffc295a5ce7059d85cec3e7608bb059587cac29560aab0e4d8216c3876087b040d8266c39d61cfb0a4d8d7d4fbce0ab527939531c3bfa307f05fe875343f7a16f50fb18224c3a26157d05be879942e462dd50b228740c3e720909047c85e24acf66f473b3d9fb9afbcf1c250b519c59cbcce6f472d7d93bec2ae215510ba89fb9c3cca0ab90edc820e41086255cbf73c2dc42ee21c250b5187ffc3c8a16450fb1824243826178905f88b744106616330a2982d4cc00d5ce78bb8870942d46572705319769ce2ce5e6728b39bd1c3d4a5afb277d825c4c74e164521b3877f43dfa5c070bc482cc412121ecf04758570c165617230edd879ecc9f543678fff852b410f61c7b053d82cac29560aab0475823ec2bf6163b052d95eaae2cf5d470f6f5459ebcce6f47277d98e9ceccd5e678a1282014ee0e0976bb33c709410da6f472d7d825c42ae215310aa89129c3bfa5c070bc482cc43d9e15c30ee29221c3886141d243382cac10b61d910f325219e180217710e1287ffc295a1d2b04758b5346bea09090474879943c82145b0a0887cac3dd6093b051682e22c74f086d0b518744cbb455da78e12821b43ffe14ad055a93c9ca98e74a7043d871ec14f60b2b0a5582aac11d608fb0afd858ec14b635f51aef87534138617230e21850742afa48830f5287714894e567b0aa89b29ede8e4ca7ad7d855c2e94f1dfd1068855f4680d44a78e12821ec28f60a7b059587cac155608eb0f8d82a6c14b635f514d653c9e284a4b270fd655c9e284a1fad25839ad1c156a4d272593c7db4ad9617770e5285c9429b23b0d3693d3e2c141d4d27860085a8ca98e7dc72b3d9589c17fa087b0a3d9961c16561f2b047d825ac13f61f6305609d2943c615627860085dc4384a086d0b5187ffc295a1fbd20b282ef43ec60bc3047d853ec39f616fb3cba8c1e429460b2b0f95852ac3d5615a50ae2821ac3876087b0fd5850ec3a7609db057582424115a1d4d0efe856d42c221d5d0b8682e4412420a90bee3c709410da1fff0a569bd1cb5f609710ab8854c42aa2658705fe877f441a241650aae8757411f614fb0e7d9e5d429460b2b0f95852ac39361c3b0a1d874ec113609db055c875342b6a08390b8685714115954c78a12890e4de8e5afb0ab8853443aae0bb72b959082429b23b0d27c587bdade8f142504bb820dc841214d90e528203c761a498ab5a3c5094c68e0977040292ceac68f5d473b839651c9df55d478a1287eb41546173d0f9e95b2c3f3e1ca512c15651e2ee21c250b5187ffc295a5afb3b83825c42ae215310aa89961cff0e1c43042187d8c11f61cfb0b7d9e5d4165614ab0f55856942dd61c9b0f1d876ec11360aeb055c828b4107215c5048482e241422167d38c382ff2ff0f086d0b5187ffc295a17230e51876e4910e1c9b054d82cac3e5608fb051d87d8c3a9a1ecf0ee182cc4283a5c070ede82ff2cb0f086d0a3d976943e56141d054d91652e30f086d0b5187ffc295a5c070bc482cc43d9e48870e218210c283a1f6305e19769411f614fb0e7d8528c3dfa0b2b0f95852ac3aba1c3b0a1d874ec13b6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d1f0beb93e8429be1e7725778f584dede406eae6fc7094110a46eea66fc2dc4284a1fad055187ffc3ee2175104e69d9ec2ae215ad0ae98774c17a6172d04898514c14a61e530f5182c2c39961ef31f6885a9494be0b850b8e8760a86bf655f338f5f57e41d61cdd0f6e85f5c16de2dbcaaafc7684ee19655f98809157e39f614ab04558ef42d2bf1fad05518214c2ca61d530a298794c16a609cb0a158792cf58209230f118220c2e0671b4b52fc220c39d94a5f8fff85d44139a15712644871d2f8bf42f521fa5717e284a0aa33a669e6cc28a608530a259eb048b660b030e319c894158a34bab02fdfe7c2d45405fafcf8537aff3f0b7d1abb57e7e3ffe0b8d054b53e7e180217710a1287ffce93e0ae104f087a1c2e8e1cc70ee38201cf3de09c9054682854d13e15470e6a82e542e42469f0a8382014454239e93f4f851f429b20b06bf4fc7094c09239e90582851f4290e6a9f058351a7e384a09d90f8298122d53f1c250aec8e7a4a0c2340705de8721c4fd2288933f787c1ae93f5b1f1a5899c7ac93f1c250b6c851f456ba3b9cb44fc70949f82086528f75427e10a6095311248514c2aa614b304b98dd743ce62958b38fc70942bb27bc11de856c7e284a1c250fff88a849f827bc1221087be43e0a150505829847c77a209a704738549c284e0b2704e4853642e42521eb08fc51f44a5a2b5d043d851ec2daa0b2b0f9587b6c10760b3b056d882a4abde0a1515565487e3ffe25bf04c69107c58d23bd10b738549c164e6bef0f935107e180217711de88294412a21567050a87354172a340733f7851ec4fd21f2b0a2194caacfdf3c830efe82df4d0ad5bef93f4877f2d7df14a7144482a9ae7df1e770eaf8523c3fee0a4f144487b3adbdf2b3925518290cc65555ef8fff8509c131a1566bcf7c7ffc100e098d04a3527be16561d2b11e8547be2ab63e291418507be14a216510eb857bbe59be61413b4053bbe284a0c0538f155bbe3ab67ad10bba51bbe47a2154d171f56bbe2dbe094d388152bbea4a6165eb977c5764296d52ef91508f9a2c5df406f34788512c2d025b210a29852cc13e6178b3650513be2ffe71210aef903bc287e70ef8526883845cf160efb6848509281df3d6125385fdbe28e24f6f1f345bdbec8de1faca7b7c8a84eedf08df05af99dbe3e5e536ea3b7c50943ffe09930502929bcc89e6d6ea9b7c7f5cfadd636f8b5187e344b817d6f84af975be2abe746eb6b7c50943f5a0aa30fff82814fcea276cbcb7c20043f5a526f3d3782d543aaa1e53054a85a542ca60a4b3490539be3ffe17ad05d687b34139a4d94bd37c70cc1096142b24c9529be284a0a053437549be2fe6080b0a298794c10661fcb04259264ae8df0b6f2a37c799cc0dd646fa55085b94be55786f8b298a404c2e1686f8a1287ffc1326211d30da581be2e5e47aea037c20043f5a0b550eaa877942bca16810f4a873b28f5f1c25389782a4c3f4a1f931880823ec39f60b2b0a55822acbd5e66af0e6382fbcf35e5f330fcf5e6be284a0ab5182285ddca53214d9046c8283cb15e0a8eaf57c5094140a395d048f87f1c608966af8400850943f5a3b0d108e904bca15e16070b6b824043cda1dd7055a8c11438ae5e4f3ba4853642cae58af8a3e878444e6a1491241a542be3f5a0aa30fff9cd4cca5e3ccd256082f4c2fa61fd30a298794c2aa60b5305658212c281617cb05d68755429be1e2321ea871742c2616c2b297dab04c36a091f0fe38c11415ed492f8a689329ae25f744f29e785f5cfc5d412f8f6a97ccafc5f1d5f0a12960bcd45e0a051cae8247c3f8e730334198297ad45f14250fff9b0bc13261ca5048f87f1c8412442eb617c8474d58261b5048f87f1c885f0af73981982cab05f45cf38179913cc05d702f8a128281429bd602fb0a78ec34799a4ac105e98514c3ca608330fe58212c979e14df387a9c53a979f62d30b239cc0aa79f14250fd682a8c3ffe08dd22e793b3c2c0e1cc730e787f1a8b9f14250fd682a8c3ffe16d705f78247cc39f099305028ec34fcea644f1db653b3ea59e7f530beb8757cc89e614f20a78537ce1ea2eed05db54b3e284a1fad055187ffc28724b4f0fb6871b42b460bbf04c982814761a3ccd0ee982f4c2fa61fd305298794c2aa60b530e658212c281617cb0bd682d54124617b505c152d3e8a9e4d4f20a78e574c89e614f0bef883b412ed4d4f8a12826dc140a414f21275153e176a17d720a78e574c29e714f8f3b8bbb429bd614fbf2785092829f2b2d2f5a5f93e124a5a4eaf27c2004284a1fad0480879b438ae0957046c9dd22b49f14250fff85a4c3d260b250e529352a849f14250fff826dc38ae0993131e5d13e3846672b22275913eb5f6584ea227c591c2ede5f8eac27c7ffc6d72572b0ab88f5842f5a08d10fda94122bf1f5af7046e854f4387a17dd3aa182cec2e761f3b045d82cac3e5614ab0555821ac3cd616eb0ef58246c3936085b0f1d87bec3f56081b0b8d8266c39d61e1b0e7d8526c6bea5e0f2e4785544b51e2439259d93bec29a2094ead47c70942d460b05208787994f61e1f6304219423ab91f14250fff9c23c3dbe17770fcf820142dca16cd0ab8905847351708faf339b29aa11f17710e12876e43d72083904e2857143c3209093ffb91c3e142238f0bd87c5dc4384a1dc50fe285f14acf60839048492cec8a1e5afb0ab885544157252b70f5c5143e284a1fad0fb685ddc3b9e0a8f11be823649b05410f8eaf9799ca01d5e0f8bb885094384a16a3055a967dc160a5ff70f5287914148a16450fb18586412121d5f280782014acf63a09133d8570cfdce5afb16ea85d442ce21531057c5403ede8e7ee72d7d8eb72ffef4575060057fde2ee21c250b5187994fbee1f6320b28210ce94a7c750484820e4f15677b5122e878c2fbef0c010bb8870943f8a17c504848584417221e210548567de284a1fad121c9531c3eda1edf0bbb8253c29a215710ae98514c10a67b4b0e5285364da4d5af78e129c4ecd9ee1ef905829f3dc9e4e54c6be7bdc59c9df6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x657ed6e0c2374147a093d52e08537c9e7e0a970f268597b4b8308df060085dc42d46c1c10528825443dce1417194093cfc1676156705958776c3cf608d51c747070616be2e90c0e0c50743b864ffedf60c70943f5a0aa30bffa55042ffa1ffd04018300c14061dc70bf385adc28de0a1f0a5f876fc14da156d0fdfb8d0566821c7f0fc9a430438aabcc10f8685934289a1ddf4460870fb79831c250fffa0304387e0a8d196aa23043bbef8c10b6ca13043f9e15050b5a9c40b0983400135f17e306284a1e0f12d4876146eba66890a299c123118317ff372098904df021ddcc860c7ffc2d3e1d8d6060fd504d09180c18fff87155f6821ddf04c6853442ae21dd30529855cc2be6148b0e9c859d414ea14a90b6682053f68316b50e128ef443a563d11059585414546e157b52a06cd063ffe0b8d102a8a0b3c6831fff046ea7504127a1c7f05c6881543c459d418fff85a7c3b1af5411d869ed2bea831fff0b9a87cd4aac99541ed00b49047cd1a5418436874ac2e560b2b0f95879ac2ab61ddb0eb5850ec3b421c617f208507428860915059187354381a28c8ff20c5dc4172a1dc30e6a82c8c2aea1d0d0f0685d243f61b64198508dfa4c6dd964190c485a8bcc83086d0e95822ac165614ab0aad8736c11b61cd50b6a82e54cdca1534f920c7ffc3b1a462ce920c8a85848192419c7c8528bc48332d51fd7af60384831f2f6220609061802086d057682ef4288667c505fe851ec38f61f2b0a5582aec16b61d9d14ce993d388830b5f5c20611063ffebf810e4f6e106384a086d0b5187ffdb70217ed0ff68580c3c06156305e387f9c14fe1f9377c087a7d7f031d8d2c01a72048411ef818e2a824f42d6a77ff0f868593465aa3faf6b0082f7d7b02090f2e9fa6e0438bddb818aafbae033703d5810fff7ae06384a8b8165c0c7e4c29bd8b81c1c0b4e04127a14dee9c0c747c3ffe1d8d2c01a7204a6dd83818a6f87f5d7901bd818a1287eb43b0a1729136a9a8b5ed0217e968408eaf3ab0316cd7a409606bcb031c250a5ab26043cae252d0a3d8d8843e560ba50a8d8c123930314250e1285a8c3b0a17297b4087d5c601215051b108528c17fa157b0fde82cac3d3608fb4e0087d8bed030b710a129f38cbcc608c505f882d45450209e90a59872cc156616b30a298294c3ca615530e39855cc3de617d31aec68a06177208790f1c8bb6414e1bc818b238799da9019c818b9a91ad3d90314250fff82e14ec498c818f089927be9030aa37a8087ffba903176f724065206cfbe46b4f240eb405d10298815c4099f7dfc01b8818fff876343a3d98818a5a90d7bd103bd010e2ab2c04ca4a67df6b00a4203a103161d6e8064207be0214d10ab88774c14a61ff70ab99568bbe0314250e1287eb415461ff70b2f8761463aa164d38818a4e4d45a1ced0a82877f4383a73ef0f679817c298a4430e580c7ffc3e1a098d0b5a870942cbe5bdd0a829cfbc5272393905fe6f406bc3a1d1eee80d0ff4c87e1e530ad96b4071c025a8d1de8bf803ea0314d1179e8dae42d9a15710ad68574c28a608333de687a0c38c627c50a969337b92031fff0acf8597c131a16cd2c0d64406180236e9050a8a6747d3a649eff00c7ffc3a3e1d8d2c019b0555c031fff0ec6981bb1c031fff33ef87634e7bdd6018fe5850ac145614530f2982d4c2ba616532936768063ffe0b8d30ff7a8062d460b1b047d99e0b14030c01043687d9411ca1ce504b7873bc11dea4010b5a87e0cadde1cd4ce00c50942d4636210efe82df411261557047c87d5c3e8a7ce2d200c300410da1f6504728739412de16b50e6a8556c16b60b2b0a5596cac38f61dfcc800c5ad452721dfd151b9157c2d461f6304e193ffe5b9277ff9b2b82c8aafff1d03055e8278a8fff1c25052182c1439456bff8ae68538c106973ff8fd682a8c2e8608c33effc718c16061cecb6ffdd8fc28960a4b0f258514c3ca60b530ae9870cc3aa6573eb8ffc7eb49f6a0aa2b0ffd94948e7d41ff85e995cfafdff36e90e6a57bfe384a16a30edc82ae42c86255d041c51bfe15461fff0bd68978417594aff851e873f411fa14fd0fee8d8f2f9ff1fff040b82e34104d4cff8ae985f4c3fa6239d0a298554c16a6144b0b5985f2cf5824e3eb07fc590c3f9a0af4bfbfd1ad43eee78f4b7bfc70942b4a3fc12751823ac39d60b2b0a558726c1136737f8a188290c3e461eb90be1820e2baff08852a915b5fe16d642a3059582cecea85657f860085dc4384a1fd10418824242b8a1e65042d82cac3a5629690a90879029cff1c25043685a8c2fda16030f0187f9c14fe0a3f042b87e4ced7e5449052687c8ab8ff0c010e1287e942cca3101047d873ec4b0a0b2b0a55856c416d61c9b04558226ce6461e40afdfc2004284a1fad0fff82494164a2f51165d889243f96142b0e158514c3ca615530e9985fcc149671e53d2e9ab042fd20be92d8a82ab4d37f61bf046082aa4edc20954b0dfc20043f5a16810f5482884113a0954bb5fc7094160a08850a8b51afe3b621d70bd5fc29a4806a0be8b55fc2dc4284a1c25055187414120a144f0b67876142e52288923c1886ec383208c50a62872cc51f2151905f88718c14a614e30e84855cc16714f3f8fff87a3441d5573f8fff82a348fc5473fbd60954faf67f0b7104e585f2c28a60b530429820cc3fa64d3f04b8574fe28fa1e1123c5534fe16627fcd05f8554fe3f5a0aa3102a994943c4609230a4187c0c39da0a5d05a18e45438c55e3f8a1285364f8bd4e3fb36f82fa2ec7f1fad0551936d412461e23046185d0c39da0b030e3187f2c28560a2b0a298794c16a615d30b2999f8ac87f1fad048e96504b3c609e8b41fc2dc43ffe5a410e968574c3ba614530529820cc3c660bf10ba893b8acfbf173539ef87154fede176f3eef82a5ae7bf16b50e8f54f7e296a0ab50a8f50f7e292e7ddf855a88a843a3e17d70acf92a84f1a671df30da823743fae35ab2d6f5c77e3f5a1fff25509e34cdb4217ad05d68bf3428a617f32cd059b7e3f5a092337718788ab5bf) (ReplayFast.packedGroup 6 0x94810bd67514618021425043682a8c2ffe1fff0494854a43a5214b74d8887d5ca18614c50e0c8555c38c6ea0119dd82f3416560bd7043d855ec156a1ca32bff82ff35f231c250bffbae458f2297913977aee432f231c250bff85764137dc7918e1285ffc2bb21ec6ddc8c5ffc45429b91840fb7d83d7231c250bff8576410fd8b918bb88709410da16a34ec88580c178e2c790abd93a8c1656164531ea676461802086d72c8878a43a521e070f9b85e05f222b090f2c8c21b42d4617ff0fffac6443bdad9918a5e872f4137ec4e10f7e85a3534221c7ad8c8c30042ee21c250bff87ffdf9221e650f22859150d221c41057085b843dc21ec77b48c7a041702c4e10a4685a354d23154725e18251b0d230c010bb88242411d61ceb057582cac29561eab0abd87cec2df61ca31aef87ce429721f8158487f2462ffe1fff042d8716c165614ab047d82dec475247ff7b0885e1c103e1cef04778223481de7ccd4a40762462ffe1fff056b878bc2f5e33f172707c2462d1a16ded848c70942d4687110475853ac15d60b2b0f9587aac16d6085b0abd875ac2df61e650a518728c47521f630e5c8570c10e21d70c388c5dc4384a09090b22a8c4336231c250b58b8c443d360b2b05b58216c2af6e9110eb878c462d621f78d188c5dc42d4609090be882ae439360a9b059587cac2ad608fb0bb5875ec47521d710a518728c10e208431b447e446384a1e45042193a8c58f1e9118f32872e43945c911be608c61c757a1c192ca0744462ac2096ec888c52d4f781e1118a1287ffc2d260925059297bbb7c2314312156778462f86be60cf08c55843a3dee118e3982dcc17b21478c708c26542c41f611859d823ec6bbdd611858f822342e3de61185b587dac16561eab059d823ec3ef635decd08c52ac13be0b7b23ff7284610da16a30b01ac84658f249ef0abd648462d6a53ecf108c509428720bf90ec285ca5d3c208dd1fdd85fa43ca614b30e5987acc597615b30fd98262c1716084b0a158514c14a60b5304928214c28961ccb0e058f9a43ffe8de14bd087f5d57c217350f9a96e54c32a155f0f9787c34291a14df0e12822143f2617dd0b2385dbdd7c2c7e1860085dc4384a0a510b2887f9d2541ebe1bee28567b57c30b71055187ffd07c2148d0b46a7784982a1dad61f0c244ce0b183e18fff9f33480de4c150bd667787ed4209bd0f5e8560c4f118de1eaf0856dc127a15d6eaf0ee7843d3e1c9f04b78519c133e08473a916e786127a091f0fe3ab703d3c31c250bffa8b843e8e14e70a9b827bc3a7e173f0e5f85afc3f2608854f70b7b862ac2089ecf70c5094384a1fff0e2a97efce3ca1e530ad987ecc3de6142b0aec85a9589c21f0d0a4685a343fbe5aef055a85e7ded4215cf0be18b9e4506e14a2d170c5dc4384a16a30bffa1384150a168504c38569c15ae1e2f0bd7859bc3f2694e18aec917c3c9c314af0b46b1387ea827198c270c70942ffed761043f87b1c2bce14b7040f826fc28fe0885707085584153de0e1afdf9c7943ca6084b6fb08e5e4e7a9df618bff87ffce24215df0b468ba0c89de173534f275d86384a086d0b51bcd843bda0bed0a5e872f4158e1ee70bdf87e4c2bb25c310f7e7cd8618021c250436ba985dd421d290f038789c3d6e15b70fc9822159ac215610aeb73586284a1c250fff97efce3ca1e530e19856cc3f661ef30425850ac2bb297a10b5282af42e8ade6133ef82ad43e1a148d05eb828dded421f571804af98724826fc2ef30c7ffc17fa147b053d87cac15560b9b052dbe9843e1a148d0b46828dc6c421436fd30c7ffcf99a41152f6a82eb3d4c30c010a128709410da1f6504728539439ca161f04f68247c3f2608854ad0bee84bf7e71e50f29856cc3f661ef30aec87f242d4a17454bd082af417fa147b0e3d829ec3e5614ab055582e6c15b60bdb049d825ec16f60a5b0f32bbe843e1a094d3e669a2943c6a1d6ef7d0c5a8c39460be305a28550c3fa229c90fba65e86c2c231810e0c85664d33a4e64fdd0c70942d46509f5310825bc2a9a1cd50aad82d6c2eb60b2b0a5582aac11f61c7b0bbd8728d1b42170f0e6c82ff43bfa15e31554636865112b5210567a590411dd95a18b9ab16842d6a096ee2d0c50943ffe5fbf38f29be84291a1e530f86873bc2b661fb30f79850ac156a16a50eb7bda84159e1db10be18528c58721d0cf750e92842e6ad4a173508537bed43142505518a224298ac020f350c30042ee21c250fc98221585420a510b28b2a842d6a1466e550c70943ffe6fa10a4687c3525430b670fe49b5fc3ae1c2a18e12a7284df421f0d0aecbf08339431c25531085ad4108e43df0f8685764c345d4a18e12821b5714216a2d250c709410da16a37850ae2862c061e0305e387f9c14fe1f932a2493123e1430c010bb8870956e420a510a0b87e4c110adf210ab08519bbe431c552fdfb03043ffe1f0d0b4699ab42acdb721860085dc4284a1c25469082b842dc208090fe387e4c110acd212fdf9c7943ca61ef30b5285d14384a15d90fe482e4428d6166b17ba87cac3d560b9b0b3d927ab9a4315610423634877842de215f106d4876242080104f489b542fd23abd04c1ba4843ca61d731f6f90ff3d24314250ad987ecc3de6643f0b526c486284a0aa30a598b2ec4f121453056287a0c7951be21d2108747bbc431c250fff97efc3e6af5410b4688a846b5614df0b2f8221480e1a6218a12824945ea22cbb0fe5850ac385626d50bf48514c3ca615531d5e82ecc12e616730ed98e9644dbe17d8fe10d75fc3849bc218e1287ffd484222a10e8f9c6643e1a168d1ad58537c2cbe0885388169086384a22a10a6f87e4cb9bdb8218a1282a8c5112ffc10a59872cc5976145305298531413661fcb0bd9b0086383261d30e317ff06100214250fd697e8c13d226d504b48eaf42d020a1d05f087c64176617b30fd98514c14a61e530e3985bcc3ae629590b5272f062d461d2b045582cac2956087b0e7d8d3a347831c250b51876c57b81fdc18e688a3537b8324f10eb887d8c2a8a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d2905ab850dca05a15d9052191ffc2aa2157b0ebd82dec2ae20b2b0f95852ac17a61e9b047d82a6c38f61e530b5c877f43de615850f52879142d4aea010fb18555c3a261f45047c87d5b621378ad0477744276412093d408482d5c109e53ecc084ef8243fae53ecdf04c3004384a086d0fb28239439de1cd50aeca90042eb608433f96798263e1a8608d304c5094100a0a96c304c5094152e080579208747c289af2092b95ac8243cbdf2098b268597b641317ff2e609b9049cde5a4105e98794c3a1608b56e04c7ffc2d9a683f0ad66b0261802086d0bff851c5c42282b152f8878a412521d290f038789c15ae15370f9b852dc3d6e158105ab856ddd162c3b10aebabfc43e1a094d05269f334286e0a3705eb82ad55d61aff18a12a6ac4114a15f90fabaf7c411ba1c254b5887f242bb20a371804876c439f21e9b0595879ac16d61c9b042d855ec3ae2f8710f9185f44397274552a8a6f7c63ffef5f172f8828dc286e088d6b58903bbebe31c256f0887a94134a74c0f2f8c50c4a059a5f18e12821b42d4617ff0a6facbc42fda16030f018558c3ac60bc70ff3821fc2e9e1f937f7885534127aca10ff78c7a7dede27ccd0e2f82ad4bcaa70256758939fbede314250fff87c342d1a148d4d5887c8c17be0a3f0afc855ec3ef61431041782cac3d561db123a06cbc67cd21c250fc9b0bc3c5e31f0d7e109a78b85e3be710b9a85ad42ee216a30fffb25c551e28f71054287a14130e15a70bc7854bcdf42168d74b8852bc526214310521870f575a1a8f18bb885a8c3ffe08cd0a66874fc3c9e089f37d085a343e1a16df0a188290d7c2208f53aa18f8a43bb58f718bb885094384a086d0b5187ffdd2e28d71056387b9c2dda16630aa78727cdf429ab10b46852343f920ab50afc8277c107e0bcf0a188290c3b6217c33dca87c8deba217f128a1635c752e2adb1057e870f4ea860b3b059582dac3bd61c9b7638bf084108e45e2f4b8c7c3552e36fa14f08725c6384a1fff0bc387e9c3c5e09ef0427825bcdf421f0d0b46bc1c37ce317710e1285a8dace20a850b428261c2b4e1e2f4a70759c6b72a086d73d8824f42fba1c3d543885074167614bb059587aac10d60b6b0ef58726c2d56ec71173ca89c6180217710e1282b842dc2c7910fe482e43d8e30c010bb88709414a216510f2882604294e1fa90fe4826e43a461d70fc38c50c414861d710f9185de41371a8718fd38213d80e2096ef838c523411dec2510e7785e9414ca6f7ee038c5094384a1fff0fe4b0944176a168d5f589f334bcaa0a4d3077a6ac42a4a66f0f3d8c5094384a1fff70d8a8ec43f4e084f0fe4b09442ac2096f4d5885a34114a15253e6697954cde1a3b1c1d8b0ec638aa9e10c1d8c7ffd1d62adb10f27af845e122089ed6d8c30042ee21fff78d885a34291ac7e14cd882b842dc21ee10f4082e058f22a690ccd8d8b042c9e1cdf159c93c0c5cf1f1b18e128519c108e15d922f1786c63e1a154d04a6829351d62beb184b7823bc39de7ccd5758d79559d6360ef207763ac73c2268493e6697953ad637ccd435865ac63ffe148d3e669e5bd0d6317352f2a7eac63b621d716d58caa0c16d59ab1afdf9c7943ca61c330ad987ecc3de6098b05c58212c2856092b7e5860ac668121c24fe58fc2c5d1623e690e1287ffc3f26091f0b5f87f1c3e9e166f0bdf8505c14fea6d14a9885f7c291a14312e3f858fbd1631c250bff852dc3f2615b6f858c3004384a086d0bff87ffdf5a2e9310f14874a43c0e1e27056b854dc3e6e14b70f5b82d5c2b6e1fc9439885a34f99a72ad4b6861cc62ee216a30fff850dc1486143104dc8726c1536169b059587cac3d5608eb047d85dac3af61fdb0eb887c8d2a62148d051b8583413861eb1047a88aa43ec595318a1287ffcf99a9ed1395685a94a52a1f8504228a3b3d26317710e1285a8c2ffeae31791882a142d0a1e2f0ed785ebc38de166f3aa1857643f923283059d6b8c62ee216a30bff82334299a09ef0e9f85cfc397e16bf0f27a9b44ea8616df059d8290c28620b2b0eed823d3e4630c010bff87ffd386216410f738579c282ec7e10a46bd504f4dd9c318bffa50c43e9e14870ea78553c109e174f3a91650c62ede086d0b5185ffd006216030f018540c3dda087f053f87c8d4da21d7b05ef87cac28620beb054d821849f298031860085dc4384a17ff5de882b842dc20ac70f6387f1d8f2275430fe482cec1656086b05c8bf084e559bbd18e12821b42d4617ff0fffb0744137e16ed0b3185efcb72aa6d10fe482ad4e55a09df0a46850c41486083f3dcabd7442c8abad0fae8c30043ffe14ad40e882dac2ed61f6b059587cac3d561f1b0f2d82f6c12761f7b0f1687c8c15ea17c3044a820e4178209b8e0e8f9b447cd181d18eb88268410c21eb13b8667b46f99aced10b9a94a539da30b71055187ffc9326c3e105d665b46a52a5670f368dd48c29bda6d18fff85a35ea825670fd68fab4429bdbad184308b9e453d2201af568c70942ffed8917e688753c2a9e14a70f2782d5c109e174f0aeca8943f9a317ff0fffbd3442a6e09ef0b9faf845e122c4e0fa68c2dc4284a1c25043682a8c2d4617ff0fffa35442e8a1ea504d2856942d4ada510fc28211417e21c630596bbd442fda1fed0a81821fd89c229310b4682f7bdea30c01043685ffc3ffebd5143a8874a43c0e14b71498a8d44286d87518bffb6d443d8e9b90eda8c30042ee21fff69a88710415c216e10f70bda43a6a31fff5128b094546a3168d3e6699f7ca52a0bacdea8c30042ee20a410b20829442ca2b950c6a8c30042ee231e16ca8829042c820a510b2887b9c3fceb951f308875c3b2a30b710bb88509410da16a30bff87ffd5f228b910a0485e25f2220bf10fc285a95b4a2f2510bf687fb42c06087f62708b1e4291a168d0fbd828fc17be1eab0f58850c43ed61d70ed28c21b42d4617ff0fff877b417dad990f928c5ffda8a29b915628b094544a355236270709461802086d0fb2873943b0209ed37f2823bb58a31fff0b4682734f99a) (ReplayFast.packedGroup 6 0xce690fcb733a63f6e16176594bc2a369d317670b1b82bbc3e7e61210ebb85e2c109614530f298214c2896080b4db4723a612c2a0e8c474c200521d21facd874c5fcc54523d60c874c55943aca1e54d074e9da5fed217216bb47fda63f5a0aa30476853b43ffa0c030fd18271c3bceea690fcb75da6152e16670523975bb4ed31d470bb387cfd76d1fb6984afaada376d30997216999dbb36d346215954901bb56d31fff6ab485cd5a6d2b3698b468747ba6d31d1f0fff87cd42abe8368e1b4c7a848d698369f6b487cbc2c8e1e6737448567bdad38d690b7487cbcf1e98d69ba81bd5a68d6a08773fbf755a63f5a0aa30fffa51a411da14ed0ffe8300c3f4609c70ee38779c2fce146f0a5f85a7c2d1ace690fcb9928d82d314f777349b3a5655208533f44a49a3dcd314250e529ee239cd314250a38ba9a429ee5d0304029c6646d721ca50a6c8ba0c761a1e0f27c58517bd4d30801613482a841142168139818214d24d3145f0a298222cf511c2698a129cc0c28be7a892ac48222c291608a50a298294c10a608330ee98e2e328d3080105b887ffd0352147104c6bf6a50f52c3a90a40872042f221f910e2885bc43d4e1ce70433bc6a438cee3a90a128249c3d427aa90a6c8749c156a5d3ec7d4c7eb41546176d0a31856bc293e17770f509d13b0f530801060085dc410821f610b0485fec2c0e1e8705c38731c108eb5a9570078ea78752179162d470ea62e420a4752d47f6a610020b470fb3878dc155e16ef0a9f8227ceedeb5a9e9549cc2bab5316cd0b728242c7351a5a9b3b78747b8b53080105b887e4438a216f10f538739c10cef1a939818719be3531fff0b6685b94dad21c7517a88ee84111581a98b33870953d520885054b67aa7155216e94754b3aa673e21426c754cefc5ad52b6a992f88201bad53e6a94b54c25842e2de6a99822874ac115616ab0595852ac3d56087b0abd873ec29762d50c554c5c85c551f2a98f3bacaa6d01a0800e954c594ca542786ef154c7ffd1952168d29f1854bc28ce0847044f8527c125e1f877178632a62abe0b6f4a546d2a6f4de62a53cb7652a6148e172f74548731c2dce15af0a4f8765cfd125d46f454c799c152e1d1f0bebbc2a62c8e1f2f70549c3bc3cbde0a98b2385094fd121e770acf9fc24394a6302cf94f1f84284def2984b08215b5e531fff0ec69fdbb1e531c250bff857643db208f6cb94c5a8c39aa155b05ad85d6c165614ab0555823ec38f6177b15ef72ca6384a08850f828585b665315610b8b74ca63ac21e76c994c75842a4de3298b74ab0243e5edd291f34b2e043849dd298a6f8709540521ef9058285415e05295296314b30a32a530b710a1282a8de4825fbf38f29dafc3a2e1e530ec285ca451121c330ad987ecc3de6142b4bd0870642d4a15190a628231438c60bf10a7187424167209730ab98514c14a608530a25872ccf4b9c6298a1285ffc38aab8290bcb8285c284e0807044b8215c172e76bf0e8b824f5a851e2298b27a88a610da16b5151b8a4e52002455f05fe877f43b7a81c0e614c5ffc153e144f5f648525ba8531d850b949427dc492b8210b5abe0a686be1c96dc14c5ffdd05288290ea77a0a6284a1d857124afb031053bec905277c0a62ffe173f0acb8793de482bec8d014c557c3ccee60959c48f9a4284a086d0b5187ffde792aec90a5e872f4172e08057920826357d92844104ef8553c127a47ff05bd852ac38f616b50b7e7cf26180217710a12821b42d461fff0bf687fb42c061e03048182f1c10ae1f230402bc904131a0a8d5f64855ec3af61e9f05ef828fc2e9e0b2b0f95824f43a5608eb041d82f6d03920a310e18879041212179505d887433039314f50a8a97cb37d9314250a1c87615c492d240d764f5e253a92fac90e1287ffc3b1a168d0a468201c112e15d935c17eb263a3e1c250b5187ffd7692098d0546bf32411de1cef0aec85ad46c420bfd450085f8d4801fcc9860085dc4384a086d7da4947bd24220ae10b7087a04170208090a04b1e442a8e16b53dd18f8b44b0e612d05fe9b574b7ba157b0ebd82e44290e0b2b0f95856942f4a0a430f8d820ec2a7617bb1ecc82fac15360bdb049db9d2410723ef70b5c79d2610da1fff0a5685f0d3691fb49bcf7a484376930807044ba48433693e3490a0e9ffdc3aba157d36f787354115a1d750f0678d2610da0aed048a8b1c442123e550506873533a930c010a128709410da1fff0f14824a42a521d290af68285c100af24104c682a342bb215d70a1b828dc2d6a36210efe82ff54492092505928bd4459761fcb0415850ac3856145305298794c2aa615d305d985dcc2ce60a4b1fdd876cdc4920b574d4482f648ffe15516488855ec14e230090fab82cac2a621e9b0e7c789262e52a620d124ed125f892d24105ab7f126384a0a4323ff875ec3e560a9b05dd85ae43c8a167cda24c50943f5a16a372c087ef416ae0a4323ff855ec3af60b2b0f9587a6c11f60a9b0fb185ae43a26089305be8561411f215570fab829a43e8a2cbb153d999cc11521f291d5e82e74d0c5d7898a1287094127a53e30aeca6e24142e15d70402bc90337131d1f0fff87634291a0807044b9a90b671317ff7ac485e5c142e0807044b8215c172ecd89049e8525cf99a46250e4b736274c1292112f167d626284a08057920be224124a0b2517a8939b4ae566813165d889243f96082b0a15870ac28a60a530f298554c2ba60bb33f7285dcc2ce60a4b0ed9855c412e208dd05ec855442a62c9115a44a8a2535121d1f0bffaca243d8e081f1f838577b35130c010436878a43a520b572816850db651316b55884b84458f2253ecd144c709410da16a30b018780c2a06432d04178228c3d4a157b1b34853e36913086d0b5185ffc397a09bf422085ad4aa59f889843685a8c2ffee2410b23a02243bda0bed0a5e872f4137e8441049e85ad4527216fcc044cf9a410da16a35b8485fb43fda16030f0187a7c6cae1f22db84c3004284a1c25043685a8ccfbe1d1f049eb4425621253ed0f14824a42a52)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14cf0bc7b68e52a81c6b98e12a1b642dd215d90beb82dbc384af6d90f7c85194174a1505044282c142cce17210b97b70e5d97217470473ac4e4173decb9c99c85cd5a9721f6105fd99c7c288dd4b9e39ca44449f3eb5390b23aa4e44b7e1425745c82ed55c71e8b98a12821b4ce3e14a70ab395cad170208d90a6c87c9c164e60030a3e98b744a5a1e1105c8821ec14b214590595a32046e9a16bb0baa858544e81c7398fff8517c3f3e0a670e238725c389ef3396dc082ab49cd9f3398a12853655db217f6c99cc7ffda272c939569c8517c3f3e1c970ecf8713c131a492ed69cc52d522224f9f4a9cad4e63b8e17e7338f654e7f2721cc704038521c925e0946fc9cc96fd5272435f0a53924bc2acda9398b7399c7b92731f6105fd8511d627314b5338f744e6176aea396a1c8591d8872a6396f1c8299d4451de398a12852d49f3eae39850aa3b65ac022f5145c08536544528c810593698e6284e1c97726c852d522229100ed1cc2494164a7ce2f51cc771c2fce145f0a5a93f0522220a154120a4404533a3d19178c8b1a4550acad8ee1cc7b5518721dc70bf3a88a52bb18c39ec1ca10e5c872e838ea1cc7d8417f6a228f21cc591c3ccea228e21cc5b9d445184398ba38239d44520adeec1cc2ed412bee83985238293c2cbe14250fd685ffc3ffe16cd55ec8731c2dce1c6d04b68765c3b9e098d11be853442ae215d30be98514c2aa608530ea58e9bc3bba1ca522879606c7272173516418ef4357b31fff78ec82a5c131a14d11b5c95cac2ae215ad0ae98774c28a60a530585878cc29163ed1053a871d43d061dd5764089f132bb31fad055187ffc3ffa0c030fcb82d3c3bbe16cd04c6853442ae24c89053a7c767a3b2b6d90403747662d6a14250fffb3b64124a0b250e5298804131a55ef726cabb66b51a3bd0e76cfab64152d8ed98a53b88a3edb31647736c6db663ffe09473cf7a9b63cdb31e67490869b666d7216cd556c61b6726525fed0e12879dc3e0a9210f56cf2404149daad9ab9585eb395b314b5050a82ef4b7ddb2d98bb8870943ffe9c9970ac87c344542d9595a6c87024141214670a4687634284e088563f06d366384a80d904428dbe3c9b314255acc8785b89b31fff5c6c9e78c292db8d98fff852343b1a1e96f46cc509415461d857df485ca50fd20b390a628706438c614e330b0603662ee216a30fffadd64150a168504c3854bc3b1a45f10b8b6dd6610da16a30fffaad642c061e0305e387a7c3e461d8d0abd8aa0c10adab598fffbf5643e8e089f0b6f852343b1a1fdf0acb9d48ce6ba2e78feace35643ec21e870e638771c108e17212a91635670ab21d1efaacc23ec39f60b2b0a55855ec3e7675435b20615663ffe148d0ec69a90bb2b31fff0bc885fec3d4e1f6705f38219c12ce1d8d48ace1664104de159f12c85c843a3e16670faf8291c4542155f0f97ad9659cb31fff472cc5cd43e6a78f4db2cebca5965252ef632ca99672d520876e32cf296439ee15070a93825dc2c2e094d3a919307394b3153d7794b3aa56d52165f292982a5bc4b31c250fd682a8c3ffe16e96c2c82db410c608c70e638739c2dce15af0a9f856fc293e1edf0aeca16643b2e8fa90f50ab863b0b30b7147cc877c4290a0a870f4385a9c134e0aaf0fd7821bc125e08af5fcca1664aa05bf998e1287ffc2bb28599058bab864e8dd8f998aaf8200547320a8106038581c384e16270a6b858dc396e0ab704eb820dd17328599348162e66384a1fff0aeca1664382eae193d9568e6775321f2f7f4c8747c2e4216670b23b96643ebe0a475794a5664152db5998a6cb8ca3ab3399990a12656670b32165ef2ccc5ff42b8eaf29381261666ea467120fcccc5094c542095f4cccdf33495421ca535609c77b1333b2a904298594c28a61e530bc5870cc2856612139567fa662f220bfb0bd38239c2fce14670ab385c84284a1c2557948509c110a094d63f0ad2a4394a60eedd4cc5cd43e5e22a10fff8591da53214670f9a85c84fefdd2998e8f870943ffe1f3561b49c0942bb2bc998acf9e8951ad19c99846fbd263d9331c250a9e87c14d36a1722fa4ce9fa411ba153d0bee9d50c16761f3b0a5d82cac29561eab0435821ec39d616ab0b9787eb415461fff768c823b429da1ffd060182e8c2f4609c70ee38779c2fce146f0a5f85a7c29ee168d0b9087ffdf632c7198b9a87cd48d69fb19cd8c870942bb2cb18cd8cc5b94f5122aa105aa72c66284a145f173c87e5c100afd190e5285364761a4f8b0f077f466284a9d41049282c948929ed198aaf8200416e21fff770c85204390217910fc8871443de217fb0f538739c10ce09270b46bc6a438ce22a10b90a44642e6a7f7ec88cc50946bea2e7904139eaa429b208d90e93bf0642e4dee198523a38635c3317350f9a9fdfb1c331d5f0a1287ffdc03217590e52a08642e8e08e70b5787c7c3aee168d0a6c823646beab4e90a078723c2e6a1f357e0c8b9e4f206f568c10cf30643a3dfc198a3e82ad43c2215fd05c882df48669cc198fff85a3416de1e770b9085f5dc8331fff580c98a848d6ad2a95874901bc28960a4b0a298794c2f161c333b386c0663ffe1f350b72a8ba3c0331e770fffacda412be1d1f115082dbc2fae172104009f334c542f5696954ac3a4c1deb4a9317769fa6384a15d96df461fa655e21424fdf4c509417f241e4edf4feda43e1a155f6af48747b97d31cc30e3162fa62ee21c250b51874ac11560b2b0a558246c10b61ceb0f0d873ec3cca09c50ae2877143c320909238787d8babd31fff62f485cd43e6a8368e2f4c7cbc3cceb9e8fcf4dcc2c1001b9e98b23b23a4148e1d5f5a7482dbc2ccebae97f74872dc38ae1dd740f4abca49e9181e9bf449a40bfdd382e95574b3ba565521ea17b74b4aa39dd3af296b74bdba63a5e7e89058b75ba6284a58a9315085364d91617f72e108785b75d316e50beba0ba565d2aae98fdbb4aa5e552af2966746cba7c5d2b2a90b97b4aa3c5d3172f5174ec3a495425ac0c174c7eb415461ffd060187e8d82d2) (ReplayFast.packedGroup 6 0x8330fcf8514c3e6ad5a8d9e2f2d1412be2c60c9e2d70c45cf232e10efe70f163fae95c50ab0ab715da8a16f57022ba9135b8b8dc50b7aabe131b8bb5452a76b0d136b8b173560e2ac7132b8b14250fffac814159216c90f64827243e4a14a50a13aed24a7c6c4d94dc285a5b638b14250fff87f5dc38bb20504e482a5b838bb9450b5a850943ffe1fd7590282a943e4a14a56aa2b2b142f220bfb0b138269c2f4e08e70b7382d9c28ce2c610a46870cdf28a76d4e562f0d143a3ea7450523af31412ca0ba70b6b82fbc143ecb455e826f3163f5a0aa30fffba3143ffa0c030bd187e8c3bce2c61055a98b041066145f0eef8514c2d9a16e50445851d3d18b0b6f0b3382dc415461fff7ba2abd142e5e2c610ba687d342c6e1ead0bc59ad8428a6085359546bd16154608630a318b183ee8b1c330f298594c2faeb2a933aa69d163ec217fb0b0387a1c170e17470e638771d568b2c6165a2c20cc386614530f29852cc2fe616530525a4913868b1fff5aa2bb5150b3215470a468211bda8b1fff6b0887ffc291a168d0e6f6d517ca8a1ffeeaa2ce7c44be2c544f2a2c73bc291a096ee2a2c79dc2edee1b8fca2ca3756551b9458600821b43ffe16f557c2b8115d48a08290e948281c3c0e0a270e6b87b5c126e17370b5b850dc2ac215d70b468d7c50c8ae6455954a2664aeaa1652f322fe664284a14a5296a61916284a0bf90afc82d5debe21f56f522c50943ffeb20504e487c94294ae245054b64917a08a1ffef122c29342c8ec2458600821b4d54609650fb2823943b0e0ba70b6b82fbc143e08ef5e82820cc386614530f29852cc2fe6165305258afc5108a093d0b5ab8813108b1fff04b785a35a08bb2a9638c90783c08b0c010a1287ffc14821641590282724284e0a4d63f06be16180214250fff87e343faeb205056485b243d9209c90f9285295370a16414f9466e1618020b710e12aba1438821f610bfd8581c3d0e0b870ba38731c3b8e080705f8820cc386614530f29852cc2ca60a4b5b54a2614417e1721042397c0ce3ca6ac10a4382c1c2fd21431052282ca4dbdd8985849e9d50c108e0b3b045da74155a0a0b2b055582c1c290e1c9b0abd8526df009ae85fd42a9a1457e22e790b558f4443d5614bb3aa169a16112e16170a9eb9aa3f50b0b7177828765c3f2e1f170e0b82c5c132e0897041387fedeab20bf10419870cc28a61e530a598594c14968c8534d1824f544518c858e12a7414d582ad0559548785c2a2e0be90bf48291414860b297f829d50c167608bb059582aac3936085b0abd8526c2d721e653621820e3fe0b588b35158245c14d21d16f782e0c15860ab7056b8282e9d0b31b7058ec3a1663ae0bfd050419870cc28a61e530a598594c149685994d82c300410da1f650e7285b5c17de0a1f5682a7414109e82050efb70c1612ca8598c182f44450b31fd05b321af416145e1eef1630674162ca6b2a938f26b41765527a5ce682c5f14178ab104fa82c2dc42ee21425055185a8cf0866d230a5985e14170a1453041987f2c17e21c630bc48704d620b09090fb182844285a44f4d082f28142849c105e20285093020b17ff579482a7b7c0b3cf1479477817f3d2af28cf02c709438c217c90ee49557b1c0b086d10bc874ac115616ab0595852ac3d56157b0e7d852ec7942143d0f1e85073540b31bf043672817d1b21d850b948c153640b1c250fc985dbd0809e2058aa6a5ca3440b78d35954b5663040b1c25052182914286214f50eed82f6c3fb60b2b0f9587aac3e36145b0ebd85a6c9f05c4058a6ca67e3080b0b5f4c027e016384a0a4539bf760175e521c9ecc02ecb6438aa093d0aafbc013100bbe110f277c016384a086d0b51a37e42ffa16030f018571c178e0be70ff382adc10de1c1f045f856fd9bf2adf9042b8d95c164617230a26859343df21f050a8282c14147e0bdf0e7b820bc2e9e14b10a68b0fe43ce23fff1e7870fe7ac022f513bff851342c9a0a3f7f7c82f7b5bf3154d5908737e63e1a77fec6fcfbae42cce0a4704af85cbc2fae172160dc87ffc28e2a1f905468797b33f3091971947a7e6180217710e1282b843dc21c4705838521c2db23f3ed0fcf1de43ebe1d5f657c7fbe6284a08051b5c9b904b4824e6f0ae98774c17a6145305298794c11a60ad304198512c3f961e3305998522c3c561d0b5c7c72be616de1425697c82015a651d2f99b5c95cac3cbe6e412d20939bc2ba61dd305e98514c14a61e53046982b4c1066144b0fe5878cc1666148b0f158742da652b8f98bff822d410020b710a1287eb415461fff0b66b702554f26ecd0e96854b417e21c630a229d78c3d064de30e7685a043d5208b10eb4826547a7a1621046c87c438ef31e5f0faf8757c3cceb5b90eb085095a6f21ef904028541c7e0e0976e9bcc79dc45420b6f340985ad43ffe9a790e96854b42c8e080105b885094384a1fad055185ffc3ffe165f0b26a48442a0a0b050f67852c4d7c615d30ee982f4cd5c6145305298794c395a0a4f04298234c15a608330a2587f2c3c661e2b0e85bae0417e21c63045a8236416a247cd7ee087c442d0616810e76825a51c219a79e13c82dbd54f31fff3409856b42f16084b0a298794c10a6083320ff709e6384af8790a58a51e518f209470e43859342a0aebb8c63cc7095e41292110a8287b3b28f31c2505c387dbc399e15051f837e1e610021fad04b88574c17a614530f29820cc3be60b0b0e4587f2c10962f5124c9b7ee43aca176505fa77ee6384a1fad055187ffc3d6a17f505fa87174392af3b904a385935d77215050582b36e4390e15cd65f47aee6284a63410583853656711f3b9f904a4844100214250e1287ffc160a0a4f75c0878959b721dcd0aca82084cb29cdb9df5cb1ce4142a7efedadcc5094384a09870b17852bc2bb216b50b269c40c52721ef90f828a8dc10ee8eb9046c853643a1e2e810afb786e6384a09d93251706e62ac20a96c0dcc201c284ef828df5cc559c128e671f0ecf7bae62dea144d0f97b1ae31d7314250e1285414160a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd99552ca8235c385ede94dacac5ffc105208b75902826db4b2b172158ca87ffc175aa9950bd6766563f5a08ed0a76b7a53532b0a4717e68514c2fe6e194d8cac212c3ca6080b70cae23a42faede94e0cacd7c4142d81958523a8693fd2b0a470b33b1853bd2b1c550523850953a2a8b15658a830142bba172f764a65a5675062e790430826843a56172b0455872ac16561f2b0a5582aac16d616eb0ef58246c3df615eb040d85c6c13361ceb0e7d8526c6202c7e4f64ac2004284a1fad055187ffd362a1ffd06018280c2f461de70536855b4505a55891afe8272c2b961dcb05e585f2c28a60a530f298554c16a608530f6982ccc2ae6084b0a0587f4d655217ad1e6682d543aaa1dcd04f285a042ba20a2122c4877a43a4a14d9331066c579a4a1767470a98483962b8315698a62c5639ae09370b5ba3493a62b17ff0fdf8279c175e0b3f6e9260c57cc2aa6155902829bd46499d15c68aba593da2b1cd705d7ac81414dd8d158e118599d4a2a1cd7049b85add92c9a5158bffb64543f7e0baf059fb4593b22b1f5f648a826bc127efe64e48ae3ca5222a0bc70437822fd42c99115c08ab25954ed209610ebb6045616e21df10a4282abc3f6e0961058b9df4ca8dd8e158bc58514c10a6144b595489093cc2bb205055f69857640a1c7ee30ac50943ffefa1584c9b2593742b14250fffb48543e1a1c4d04cfa8c943e6a1f254cd274856284a1c250fff87f242bb23a833dca85c845cf2086104d0855843a56172b0455872acb862099f059587cac29560aab0f9a82dac2dd61deb048d87bec2bd6081b0b8d8266c3f761ceb0f0d873ec293631014772b0415464acf250b4685f7d8fca158f046cbaf942bf2d7250a178291517d1c7e58e12b8a946c020a4551e0bf2957949ebe5e2f2823759bcae2a57d92a2fa42b1e17450a17829a5ea0a0be90fa7852cc286214530eb8854c5dc21cde58e1285614148aa3c10a17bf294964a36010ac7717962ee21c250b5196a343d2215914652b8a95f64a8be90ac7878642e8a59830a178726428721431053482ca43ae209e90a98852cc28a6ee10c772c5094384a1fff0f928529458c248d54cd2820cc3866168d0a298794c2fbe14b30b298292cf4ba6ac10fa785fa4148a34990a1882ca4bdfdfce58a12b87143ffddce58bb885094384a17ff0fff870242bce0b670fc9ac815c08a09c904428509b09cb17710e1285ffdc1ca1c09050487b9c2bce141705b38549c3f261f05702278396384a17ff7cb2b1d9415ae15370f9b852dc3d6e0a370adbba2c414ae0a170a9e8276596520a4d609271d962ffec365043f87b1c2f5e081f0b9f826fc28fe143f047b85e5d96520a4d47029f78ce7a9c365e2b2a3ca54cb2ed656eb2c2e5c12c21f76f6b2c537c384acb290fc9a559439eea5650abb65597de521e5f52b2ebe15d489c5658acb8258416edf9658a1287ffdb2cb09c974b266597640a16bef4b2c7f5da14a3e68e4b2c708d1b4af1658b23a85947cd1d1658bff82a7d274acda4d0b2c70942bb20b5f6f327f996393e93a556d2779962edef264cf32cef941545ee658426bd994c36a7ac17ad27d9963c4609236d328750dfa4a1ddb056782cac3b62083b0e86769963c46092338ff8740c109e14310a7a7c997674a16b550d2a0995a651e2658fb18c40457421dfcc132c50942dd20c050feb8799dd8cb08df0aaf850942e423bd11748874ac115616ab0595852ac3d56087b0e7d852ed40ca14a51630820cc386614530f29852cc13960a4b2777681963e5e5a8d18808de04b9ea0a973eafb1493df4b61ff1e788214c2ca61d530a298794c16a609cb0a158792cf582c3a4fdd2c2a8c386616330f2982d4da64a404d5892828ac67c9b3a5f6d28747d274b1fff0f9abf6958349c3a58f119c7fc1245fda58a1287ffc139278d37cf47b697434a0a96d6d2e8694172dcda5d0d285e5b1b4ba1a5202f7d6962ac239e5053b7569610661c330a298794c13960a4b30daae6963c4673ff049166696284af0a551026a696386616330f2982d4c1496404d6992828ace7fda1a5d552bfa93834b1fff0f9abba93fd4b1fff4f0887cd42e42eea5fb528b184e3be270530da7da963f5a08330e198514c3ca617f30b298292c688a61b527e976a96384a17ff0aec82a7b554b1fff0ac6a7843154b1c250a188d2643d4a90a52f7f78a962ee21c250b51b34143cc9fca5c192821b3794b17710e1285a8cb51ae4a50f48a32962a8a09450fb1824243d6224a0f252c5dc4384a16a30f3285f14178a1f6365e08242410fa758355028b0c3e14b14a555a26c297464a159ee852ec81429bd90a58436beac43f5208390ace87ae3fe4b14b30b298292d5a099f258aeeaec93de4b2e91338f6bc9612c208f6e792c7ffc2a1e140f0ac6ad493ae4b1425060282fe43e9da725d90285efb8e4b16b54d9261c97640a1fc6fd92d67c43849bb25b4afacaa5c8319b258b9085e8447a22711608296a342a1db325d902829fba64b0a4b449264c962ffe9525054f68c963ffe2095669260c9612ba1ce8fe92c7eb5ca4a0aa2ee92e3495440aed258bffb84942d8dcd25da928747b1a4b0a070513a88136a4b0a470b33a88132a4bb20504cf7949629861f433eff714963fee148f29fa8794c38661ef305c58212c28565c5ec492c772cf5821e22d892c7eb414966a5f202678497640a17c6d092d1bfc3c45c1258a1287ffc3846b5c561e2a0895ec4a0a070ffd827256409f6258a1287ffc3faeb20504e487c94294a1d9704038509c3f2e1f170e0b82c5c132e08970413aed2458c2149765a2b9aa42c2dc2259e7895cfb044b14710ab083004284af82505daa50942882b2050f92852955f8ab6a8ca12c7f5c180284250b20953b3084b176f38817e096284a1fff0febac8142d921ec90f9285295aa8a0b7157e2b3f142f220bfb0b138269c2f4e08e70b7385f9d2f8a1466d7e2e9d14108dcfc58e8f8599c148e172f0bebb9f132f8bcb4505f879f17f78a87c5050fa4f130f8b0b6f59e27ef163ffe0bef0f6fabd14b842) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95f5054285a142b4e1e2f0b8b859bc110a1f9334f8657d62ede85f56b1a697d63f26093d56fc617d638aacb4564fabdbd414ce1c5f54fafbd542cedc9f5e7548709410da16a37f7a8580c3c060a7f0e7b87e4dd931fef5e7aa8585c6b566e89046e85c8480ddcef58b9a8599d6de9f6f5e5a2b0bd36deb0ab50b5a8291c16e20bf10e8fb2d14148e0b7105f8820cc146614530aa98534c1216088b0bc5858ac3c16159f617ac20043ffe16cd427285b943d5a4d95056ab8354e61a1435401a879d3a9eb1d5f05b885ffd51ea16c704f3822dc3fde179705f8bee955e49a8f58feb8599c2abe1f2f05af8237c2fae164705b785dbc3ccecf7577baa3ca53eebef550f3b7bdd7f74a0a47163073dd6148ef164c7bac599d2ee9f7758e128249c13b2dfd4cbbac237c3ebe17d774b28708c3abeab74ddbac300438820ac75b3a8711b56eb0a4779ba72dd6384accd504837cdd616de3e691150bff543fae0b5f0acf82ad43e5ef674debac5c5d74ea1c96cebac78bdeaea1d6ed6bac5dc438120a677abac2ad59ce9b5758b7487585846a1e9ef2bac5dc4284a0a150bc6a781477a21d2b045582cac2956086b0eed873ac2eea14f504168554412121571267f8236429b2098f0487872443c220b90e73ac5f5c16def6758bb7ad9d6284aba750602879dc2abebfd54edabe9d63ccecf54dd3afced4176a17215fdab49d438aa9f25672caff543cedd275f43a8211c28cecf550a12829dcd2befba563da8525c10c235ab173c874ac11567bc10595852ac11ba165b0e6d8236c41d68b550a6caad5417ede875e83a875842a0e695f7dd2b1ed4417dd075d9aa875842a4e695f7dd2b1ed42ac21426dfdac7d1c29ce97b5044f8758416ee695f7dd2b1ed42ac21596cbdac71553e4a88d505bb71ed679e2387d1c5c8574c28a6144b0fe59eb053cca347d16de7ced62abecdb55edaa0ed43ceecf5561daf08d428cd83b58eb08549d66a9bdb58a83aff553b6b1d610fffa3964108dcdb58b74a72d42c8ed5b4dadae08d54069d5b5d75a8747d1c6a1e670b2f850942e4245d90a6c82a5c5cf235ab0e95822ac3fee0b2b0a558736c2b76087b60dac236d036b086d0a3eaad542bfa1d150f2e874f35d6b0c010bb885a8c65020b3b0b9d87cec16561f2b0a558776c28761cfb1748829442ca209510ab3828542ac214d50faa8509c3eeab6350fe682d9c3ec61d0d058982433396b36e94a5a8591c3a3e8e35054b8799c6b565c20ca5ac30042ee214250e12821b5026ab63577d2b4cd415c216e10f70827843d0209470aa38521c906a0a150bc6ba7e47e7e39e90e6a85c8429b20bbd05ca933fc283a157104b882cec2aa215310595b64d410d61deb0e4d8736c17221fa9049a85e9428ca09750edc74cd6180217710436b04d4142a435f05288594412a20b670a5385e3439aa0b956c9a850743c8614f50eed82f6c16561f2b047d851ec4945d9358b5182cec2e761f3b059587cac29561ddb043d850ec39f660ff7132704d62ace435ec09ac55850371fe358fff87cd5bd29de358b9a85ad4156ac0350a33738d6396aced4c71af0da5a1a9f635d954bd5a36c6ba9a54b1a758d73c220a96cb1ae68d4f582144b0f258514c16a615d30ea9b0893346baa351e789b7fb546b08530b298754c28a61e5305a98272c28561e4b5cd2708d6f626bfd4c11ac2dc4284a1fad055187ffc10a61c530b298754cd2be145305298794c16a60af30bc58532c13961d8b0a158792cf582480d04918788c39da73ff38ff82d0cf0b20b82d01aecaa48bb1c035ef4a8299b006b15410ff07ff562faefe94dfeac5c856fa9dfd58bff85e443d4e1f6705738279c17cecf54dbeac7094154617ff55ea85ff42f461fa30ee385f9c3b7e1fbf75eac276551a9abd58e1285ffd59aa82d542eaa0f54134e0baf043782765d3a983d5d6ea8589c2f4e08e70b73bfa5414cdadd584b0b175416de8f2948ea856fc156e08bf7f4a8717b8bab89d50fff61756290a14d70b1785abc2b5ec8d4f4eac7ffc12c291d544eac2e345f523f990ecbb395323aba1d50eb0beb5343ab080105b882dbd5daa1f010af88231dfd2a1446d76ac75852da9ced58bff822dc167e1ebf7f4a8217b2dab17ff2069ba35511aa81050bcb7eb56150e08d70e1787abc3a5e8d15049772b563ffe158d0f3787c7c3f0e092f0a4f8275d8c2a151ec16ac581c3d0e0b870ba38731dfd2a1c46d66ac7cbd19a9ccd584ecb3d5319ab3e690e128276416bea4d504afae35349ab1e8704d382abc10decf54dc6ac591c11be1e67546a7a357b00a0b96d46ac7cbd11a9c8d5ff4a82cbb11ab155f486a7c356284a0a05686ac7155eea990d585b7b0353c1ab0aa335ff87ffb81ab1f5f5faab4293feab1ef949aa6fd562fae1d5f7f4abbd579eaa159ed7aac517d9eab414f335a9cc0beeabde0504298594c3aa614530f2982d4c2f1609cb0a158792cc36aa12504916ad5628fa1e1110ce62d5610da1c9d0a4a6cd5686be4aff779264d56284ac3550502ba59386abec550feb85ffd4aaaf1550a4285a1c3d4e14d70b1785abc2f5e146f44aaac8142cdda5558bff87d842ff616070f4382e1c2e8e1ec70ee3a1c9512ab1c2346d27c5567cd214250fffb995438460c050ac6a0e55554ace54df2ac761c174e16d705178287d8c29ce559834891a44f327cff058b87e5d8c29e6558e1287ffdcc2ab5954fcabb495664aa725530aac814102e14570f0f8247c282e16bf412a852342bb2bc54c12af83942dd29c54de2ac267d8e4aef94ce2aee8542c7dec558b338257c3ffea0550f9aa11542e5e17d7054b87d7c16de8194c22acf9a5a14a1c25056b854dc3e6e1eb70adb8575c142ee8b10aa6824f42bb2c124d02aeb655972a3e6968528575c2ac20a16cfcac5ffdda29ef958e12b6e5415ae15370f9b87adc2b6e15d7050b8295dd162153d0aa6827658249db95d902a4c9428ae0b61057b72e56284a0c050bebb7655072afe950a7b85a7c16c21f96c1cac79bc3e2e0b610a3b776563f6e092f05b082c5b5b2b) (ReplayFast.packedGroup 6 0xa76ce36c50943ffeebcd0e118264c2b1ab46d855aaec33a8db14250e1287ffdd79a1c2304c9bcab43dce1fe744368549c13b20b6161da621b6284aebcd060285094384a1fff5bc6baf34384609937956857642ac214670ac6bfa55bc6acdb505336deb6284a1fff04e487c94294a2c610419870cc28a61e530e99852cc2fe609cb0b298292c3ccee3ad5bc68597bc75bbdad05cbb75954b9a15610e4f6f6b611becead0b74a97353d5a1fd775e6bcab5e65adaa560d6b2b54156a35ab3744baf343846f2ad173c970c42e421d2b045594fd4165614ab05fb8736c2b76c1b4e0d6c50943ffeebcd04c985c84e3c59eadf9568285d5d5bc32d0a4b73ab71e520a971af8b2ab4284a1fff75e68264df55aeda50b3b7eab6284a1fff75e68264de55aa1a577aa72ab63daa9f757956c3004284a086d0bff87ffd6f1aebcd04c9825943eca08e50e72820743b0e0ba70b6b828bc3dde0bef0bf78207c143e161f0477a7cb413921f255e828225c10661c330b198514c3ca60b5304e58292c1456156104b785635ab4aee650e7767cb6384a15d90a1287ffdd79a1c2304c9b1cb412de158d7f4aa75d38e5b14250fffbaf34384609930ab08225c171abe554eba62cb62e5ef32d8fd6b0cb43eda08c70e7388a85ff99c32dee968291c2cce22a15fe6774b6384a0c070e13857651a59cd2dd0d2859db1a5b17d75fe67d4b6384ab78d75e6b80b4163e1f870b8fb2b55b54a0ab531ec8ea0c8f2a7b950fe4b6ac46b566e89046ea58b4174a1d05471682fdc2e4253f50f29870cc2b661fb30a159aafb1c5b086d0a3e88034b646e9cccb16c50943ffeebcd0e118264cb8623979173c85c8410c21d2b0455872ac165614ab05558766c39b615bb0e758236c293681b5455282fdc289e53f50ec285ca43ca617e90e19856cc3f661ef30a15852cc39662cbb0a298294c2e8a1c730ab9bec95420a8bcd0aa891afc2d9de02d8b5a88a85bf9ab3550a237ff363abebfcd85b7b7f3612be9fcd8fafbbf371f9a14b50f97acd531f9b159f0a1287ffdf42aebcccbe6d8a85ece9e7cd8a1287ffd6f1aebcd0e118264c3daa14b579da7af36284a1fff6cb2b8f33179b0b710a1282a8c298a08c5310a78f36384a17ff5bc6b97343ec20bfb050385a1c168e14c70b638571c3c8e1ffb0be387e4d6e09e5cddce68f9a34b9b1fff0e2aa49142d5a9a4cdce6e493438aaa9cd0a6f7a736153a0868d4e6c70943f26155f0feb85094384a086d0b5187ffd6f1ab205056485b243d921f250a52b9b35f99a17ed0b018780c178e1fe72fe279b36167a0ae7059b826bc3bde093f0edf96e5458c217350419870cc28a61e530e99852cc2fe616530525a6935bac9fccd8bb8870942d46d4cd054285a14130e15a70f17a53842e2dd4cde866bc3356f1a98cd40668731c17de1edf42cc8765b319bb78d0f43828bc115e8599058b7c336134e16e74066743376f1a17910bfd82e9d22b20966c066c70956f1aeb4d04b287e9c11de08975e8282534110a15d90419870cd824a14530f29854f4296616530525a6c1438edeb4d8e12bb935729a08856aa6870956f1a15d960929d50c16760b2b05b5bd5355a9aafc542cca95335a9b1fff0a46a95958689f54d8600907bc2ee1d54ddbc687c34129aa54d8fb7820dc15be1ddf7e066e536384a1fff5bc685a5c3f2e1f170e0b8265c2bb2fc0d16308523589b208330e19abe1428a61e537f929dafbdc9bcb29479482a5d4c9a22093aa1854f42976150722e2699376f1ac12504a68251c2ace4aef04bb6693610021fad5954a7414d582ad0505f49a6fc2fd1924d8e1285a8d6f1aa04d622685d8c13de1d3f0e5f85b7c2b2e089f0b5f879343f26093d0442a20142d6a5bdce226c537c384a1f9348c6b1835109ab78d0b4b85584163d884df306b06e4292e084704b78519d0b31a04d8e12ade3415ae15370f9b87adc2b6e143774588575c142e1e4d6b466de363ffe0bb5534687c343d1a088d0b46826342ffeab8d054f855842f2dab8ddf46a2e33971b1561043362e36284ad0a50f9285295231ac60d41c6b7b842b2d838d8e12a56353b1ad58d04cf67636384a1f935ac687a7db54a084750c66d636384ad58d8aecb96332b1bdce50a0b79636384a086d0b51aa6342fda160305e3829fd4bea0856d4c6c537c384a1f93049eb0494110afce4c8c6d6e542d6a1c9ed0c6c7094292e171f0442b09137d1b1c25056b854dc3e6e1eb70adbba2c42bae0a176b46c24f4110a22a1609269a36284a1fff6d468264c154ae964ed46c5cbc12be1425798687be43e4a3e69046f85094384aac8d0fa38539c2a6e09ef0e9fa6594180aebd505bb6b237961adb0d0eafb3c3429be14250602be2342ff60ba77bba8719bf11b8f290f97ac2343ec20bfb0ec38531c120ecf550a236c237411a0b5f6f8685f9d5ae9a08d8b0382e1c3b8e1c47055aaedd3be1baf0d050fabd5429edaf0dcebaa3c339e1b1ed57faa63c372e1a147767aaa4d542add970dc386a2355ffaa0ab50b3b61c37761a935554fa6ec363daace74ed86c50942b6e0a050602b0653961b1c230febac813e61b0b710a12870943f5a0aa30bff87ffd1eea0ac90b6487b24139214a57f0685ff43ffa0c0304e38771c3bce17e70b5b851bc143e14bf0edf87efc3f2e0bf104198514c111609cb1416871fc3f2615610b4f9ea24f44a145eff06f53d43abe1fd71f3482dbc2faecef52dca8599dd81a155f4306b58d3cc1b08570ab087a7b8c1bb3290a97618363ffe1c550f9a87cbc384a15d9672c85ba55f8a5ed50b5085285381afc0d05fd8761d781a17c6fe06e5f1416e1bc0d8e1287e4d79319c0d8ae38bc03d81b0c0105b885dc4384a15d973fa871043ec20ae10b70858243c120bc70fe38201d44e20bf1241a821ac2cd60833051982cac3d5614530aa982cec11f6167b0a698242c1116178b0b158782cea8620bf10688211dedea1c46f3fac557c148e0b710bb8870942d460bf11eb0820cc38660a330a298794c2aa614d304858222c2f16162b0b298292c3c16))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe19df4f6854bb433bbb6d5a4e8509d3d59fe9d8e12bea754d3a09d90b23bcab56d3a15a777e6854bb6d3bf2ad5db6a5274284eaeacd34efcab414ee1507478e7ea7638aa829d554e821dd6dda1676d54ec5dc4284a1c250fffbaf343846099304ecbb2742c12a08cc14ec50943ffeebcd04c987b55fc69ec9d8f97aedb5293af09d7a4ee71b4392db49dc0f687155fe39949de04ebc27416be14250fffbaf3438460993444ea9db5ecea1735786a6227706da151ef84ec50943ffeebcd04c987b55fc6a1d1ee04ec71543ac2ff1d8bffbcab5ee3a08f705bb8541c3eee8f1d8a93bccb3ee3b14250bff87ffd6f1aebcd04c9bbe956c6a9ded0f638579c2f5e173f04df8577c3a9e143f0bc6a0fb410be0a150a12870942ffe1fff75e68264d9c6ac51d0bac82b642c1ed51d411aaf813aa3b14250fffbaf3413265e3ee28ec5094384a17ff79569157c2e421da10e308ef453c0a1d2b0b95822ac2d560b2b0f95852ac3d56086b0b758246c39b61ddb0edd857ac28761e1b046d852ed543a14d9046c8583c2d1e0a450f0882e443922361d3b866a8762ee214250e12821b42d4617ff0fffbaf341326f2ad267f825c42ae215310aa8983fc3ec61c13480e8583c148a1e11113682e44ee1a1c910464878642d1ee6411236823743eaa149d3d5f82c34283a08230be76407616e214250e12821b4154617ff0fffbaf341326f2ad048c94fd43ca616d50e1987bcc28561c63042285a942e8a084905f885424ee1a24a10e4885a442d1e153543f4829f42f9e0aed0b028508c740d83ed8a1287ffdd79a099378b2677b6284a1fff75e68264c2abef16558f685ad5d3da22a105af850943ffeebcd0e118264d761ad76cf4f6c7095e55a15a70ed7857653f99b1ed8bb8bcab42c120ac70e23b1e45cf9981edf5e6bfa543fae17ff6b76823dc14ee1677043b87ddd6ddb22a14e3675bb62ffea6ed457682a7b4ddb14250fffbaf34384609934576854bdb54a1c9f5a368547b15db14250fffbaf3413268e350f5085cd48eddc2ed8a12821b42d4617ff0fffade35d79a09930ff68580c120609630ab18758c178e1fe7043f82f7d76da22a1042b85c85deda1cf75b1a828fdc1da1e9f7f4a98a851c69e0ed8a1287ffdd79a0993795685ad5caeaec650e2f7bdb6284a1fff75e68708c1326f2ad5aba75db7e55a151f0533a2cb34edbf2ad73e6829dc28cec0d4ddb6c7f5db6dbd46d046f82d7c284a1c250fffbaf341326b96d7ab6b0db413b2cd2ce1b6e95b506db14250fffbaf3438460993795685635fc6ac2350b3b7d5b63ffeebcd52b6871542b1ab0a4d2b6faf35f2dafe950a8f7e5b7e55a8b2cdcb6fcab43daa8b2d0e128576522d9c96d8a1287ffdd79a09930ac6ad6d322db14250fffbaf34384609937e3685ba4180aae6d0ac6a5f335cdbb78d058f94f7c284a1c250fffbaf34384609937956aec343e1a1c8d0b8fbd4b43f9263d923ca8d6acdd1208d90a6c87c3c17ee969505d2874151c59fc6df956a71b5f4ea) (ReplayFast.packedGroup 4 0xacdd9f348557c3abe14250fd682a8c3ffeb78d75e68264d0cba17fd0ffe85e8c138e1dc70ef385f9c2d6e146f0edf829b42ada09a30ed18777da73a169f71ae87e5c13920a05414e8a0b4139615cb0ee585f2c28a60a530f2982d4c10a608330ac582b2c3d16084b0fe9be7a49b6a58f53d9f856b462ba172cf1aec5094384a1fff75e68264d5cba282d1afe8272c2b960bcb0a298294c2aa608530419857cc28162c61414e8517c2bb214255bc6baf35e55a9e5d0b748577565520ab51ad5bd8d4dd120b555bce870543c1e14d9223067977e55acf550a7b6b976284a1c250fffbaf3438460993795687c94180afa5d0a7b6197612beba5cfd2ec27658469ba5dfa2ebb17504ba1717042b8509c172e1ffb04138285d3d5ab7ad414e88a85e939825d8f97a91742b8e0be75bd6aedb3d8bb17710b0482f1d48ba0806fa2ec50943ffeebcd04e4828152f39a45d860085094384a1fff75e68708c1326af9d0f92830159e1ac05d0a2087d842ff6150704eca823380bbf2ad0febbbe7417f614c765ba8511bdf3b16675db66be772f3a16470b338291d6f59b79df956a9e745cf1979d8b338291d2739a79df5e68708de55a1d2b045582cac29561cdb0add821ec11b61cfb1880a06d3a73bf2ad799664e7785da1fd71f3485a8c2abef59d05b182b1d76da22a105cbad2742dd2949cfacec50943ffeebcd0e118264de55afe9d0b74b467438aa829d4576b25b4c54217590b23af5d43e5edb6ce8cec591d433a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17370adfa2cb4293dafdd8fffbaf35f9ba158d43ee8211c3ffeebcd7e6e82e34417d87dd8fffbaf35f9ba158d0aafacf742d0e0ad70b57871bdc339b3dd8fffbaf35e55afcdd0ac68557d5bba0bfb05038531c2b8e8b2d0fc36b7762abee5dd0f13824dc3e6e1eb75bd6a6b73cbbb1fff75e6bf374171a155f64eeac774117e08575bd6b6db393bb155f0473adeb52db9b1dd8aafb87756f5aeedcf0eec7ffdd79af2ad7e6e856342abe093f459687c7bddbb1fff75e6bf374171a155f6db682e5d35b996dd8bff87ffdd79afcdd05c68239c2bced46d0a1366b763ffeebcd7e6e85634171abb6d4f566cb763ffeebcd0e11bf3742b1a24690ab08275bf9bb17d705b785cbd59b99cddf956a2cb4125d) (ReplayFast.packedGroup 2 0x5ffc3ffeebcd7e6e856342abe923d0f438269c39ae09af05d7821bd39b9923dd96e8f9a5607adc3d0bfd82e1c3b8eafdcee1ec7ffdd79a1c237e6e85635307ae43d43ee8bea42ac21e6ef21ec7ffdd79afcdd0ac682e343f2e15610b4f660f63ffeebcd0e11bf3742b1acb8d3e7f6c0f63ffeebcd7956bf3742b1a155f059e8731c2dce))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 39 ||| neg 68 ||| neg 72 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 39 ||| neg 68 ||| neg 72 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 20 1 [21, 22, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 17 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scStep1C 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scIncC 13 2 (by decide)), (sz.scIncC 14 3 (by decide))⟩⟩, ⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scIncC 17 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scCapC 20 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 39 ||| neg 68 ||| neg 72 ||| pos 103)) (b8 : f 8 = false) (b39 : f 39 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 78, 137, 145, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 39 ||| neg 68 ||| neg 72 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 78 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h78, h137, h145, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b39 b68 b72 b103

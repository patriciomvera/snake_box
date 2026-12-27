import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 96217938911367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114909770817673))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 47830433718279) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 1253401))) (.fork (leaf 31337759301653) (.fork (leaf 84628054144109948558278664) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127548389367904913555996806))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57727112241189)))) (.fork (.fork (leaf 57728185999397) (.fork (leaf 89464347790445215167578120) (leaf 92919941079177))) (.fork (leaf 128104984289447) (.fork (leaf 128104447402121) (leaf 101716168319113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 130304812884133))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 25841409253391) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403384971431) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783081))) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 64325255864341) (leaf 64324987297813)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 65424767508519) (leaf 65424633159703)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 135801968418967) (.fork (leaf 135802505322647) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362575929))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630151012359)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57730333745221)))) (.fork (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 51132458639373))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871693)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104501263)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 53331750412361) (leaf 53331750395977)))))) (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 140244250521373594038632592))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 46734814781461))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704470319253) (leaf 121510599237829)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65427317907539))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804250415303) (leaf 135804250415255))) (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297)))) (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 132507192107241))) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192074417))))) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 66528305913909) (leaf 112434676557187077582389300))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424097) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))) (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4424193))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 116559910174766)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0116b8c5d946ae33b3112b8c750472e31fe114b8c570462e31dc110b8c23c47ce30bcf1738c57e46ce31ced1338c5da474e30a3f1538c9cc464e338711138c299c78e3175b1638c2e9c68e334511238ce0c42dc53871841e8a1c63fa630719a20881c6149a3fb18eaf8bec6516237b1849189ec64f023bb19a288aec6174e33b18bd388ec63f4e3db186338b6c62eb635b1846d896c639b639b184ed8a6c62d7631b18abd886c63c4e3eb186638bac62e4e36b18f4389ac615763ab195a88aac6151232b184be88ac62e6a3cb19a588b2c671a20c729a58c7f4c496308931c58c73cc3a5928b1841e8c2c63fa620b18b718fcc660a22f318f318dcc614c63a309398c81443fa53b3185ad8acc629b633318bad88cc639b63d3184538b4c6174e35318f33894c639da3931851f8a4c668a23131982885b8a42631f651f18c7a2c5c631ced051f4d8c62bc22631840887502746317a71518c31cc6463097d1118c236c786309931618c589c180534318bad890c62d7632509c18c20f450630bd31818c774c40630a931b084ff463c5a2fd18a968df4611e6165c93e8c300477a30ba715e8c319c67a3175b11e8c276c7ba30b5b16e8c5aec6ba30abb12e8cb9443a8139d186008a7463b1231d18f448874613123ed184048bb462ee236d1847889b462f923ad18ea08ab46137632d18e6d8536a45a30a671e68cdc4459a3175b1a68c202449a3173b0f444e3463b1228d1841e8c346101220d18b048fd463e122f518be48dd4656a2275184be8ed463ea62d5095a8c20f466a315fd11a8c74b47aa30c9d1c904b5463eca3551841e8954612fa39518f518a5463f0631518ad2885463eb23e518ab287c525ca31d891b28c7a244ca309891d28c75c454a308090be44c9463b1222518fb28f1463ed22c518a7485f2268a3083d1228c2f4c70a31dd31428c57f47e213051928887f4a40a308a71fc8c2a9c5f23175b1bc8c736c4f230a671dc8c7e9c57230bd319c8c774c472308931c484f6463fa62d918be38d646104e25918bad8e64639b6299184538c646174e21918f338fa462dc62e9185e98da463ba6269184498a44275231fd31548c229c65230aa71148c5d6c79231cdb1648c5f1c69230a671248c7e9c4c21389184a9831ca512317231848c25f441231d530fc14fc463aa6097c9788c7c8c12f937118ec489c4614ce3b1184b38ac462eb6331184ed88c462e763d118edd890425a2317710be44d446133a1ddc9288c774c722331111488c202c18e53111841e8844617a63e118ee98b8463e2636118f41825f24c230bd31d08cc84454231f7306394c846107a221185e98f0463ba62c118afe8d0463ca6097c9208c5f247023177104c44a0462b1230118bb2880462fa63fe184918bf86194637e18eaf89f8610a23be18e7a8af863ed633e1847588f863b163de18bc58b7862f9635e1862d89786169639e18f0d8a786156631e18e988878616163ee18b688bb862fba36e18ace82d224dc317d31d70c2fac55c30c5b1970c5ab445c3155d05594f3863f06097c9670c7d9469c30a671270c599c71c31e671470c259c61c3175b1070c236c7ec31cdb17b0c276c6ec3173b13b0c2dec76c308a715b0c31ec66c3082711b0c76ec7ac3356116b0cc5843bc535618fb2895861246396199508a5862bc631618e85885863d163e61840a8b986147e366186268a9824cc3178b1d30c77ac2b992a618ec48c986141222618f448f18611122c6185b68d1863f62246190308e1862f92286184188c18639ba1e689030c56247f4317d317d0c7f246f430b7113d0c5dc477431e6f15d0c5d7c6743151311d0c2f347b4315eb16d0c77ac6b431d8b12d0c5e2c734317cb14d0c316c63431e1b10d0c2d247d430bdd1750c5f746d431f5d1350c5a7415653aa18ec58586a554308a304be4ca86514222a1841e8f28614c62ca184be8d28617fa24a1849c8e28639c20bce9450c5d946143083d1050c558c7e430a631790c2abc6e43097d1390c7be476431f231590c757c6643084d1190c21447a4317311690c848439e935218bc5823aa4a431d8b0ea54e48610a22921847a8c4862e62212184758f8862f160b4a9710c298c12f93621841e898863fa63a218f918a88619462f009910c300444431d891e10c299c584309671a10c5d6c484309db1c10c78ec50431dbb1810c22c440430cb11fe0c268466812fc186008df063d4e27c192a08ef0613b62bc184d08cf062a7608b091e0c30047b831d8916e0c229c6b830aa712e0c7a9c7383175b14e0c736c638309db10e0c2d6c7d8316bb1760c22ec6d83153b106049b0618023ac18ec48ab0614ce32c18f3388b0612ce3cc18bad8b30639b634c184ed893063c7638c18b9d8a30629b630c18edd8830611623f4186588bd063a82374185e089d0618a23b4184448ad063f5217c899a0c7744468308891ea0c74a42f912d418bc6874326a831d5d05a4495063b12394184538a506154e31418f53885062eb63e418e6d8b90613b636418b5d8990611763a418a9d8a9061112324184588890619623c418e948b1063ba217c89a20c778c488327810af14e1063fe217c89420c7504608309891020c20843ce93f81865d8be062db608469bc0c2aec3d11278185318ee06107a2b818fe98ce0612fa23818b918f6063cc60c7296c0c798c6b030ca30639496062eca39818fd28a60617321d7898c0c20f443031fd31f40c598c5d0309631b40c25f44d03172306394ea062eca2a8184528ca06143209b89140c598c12f93c81841e8b206118634818ea1825f24903083d1c40c7f4c51031de31840c578c410308a31f80c2a8c5e03097d1b80c318c18e5270184008ec062b122b0185e78cc06185e39009180c30047a03083d1680c5c646a031f191c004940613b60a269c80c7a0452030b491880c7e2c4203084b04154f8063eca2e018fe98d806191626018b45831ca74030c011500c20f4640309391100c78e4780317191600c7c64680309591200c55647003097d1400c750460030a271000c276c3db5) (ReplayFast.packedGroup 6 0x35b984c4896e62ee239b984788a6e62f9231b98bf887502437317651f5ccf5a45d731db51b5cc21844d7330691d5cc8ae455732f39195cc5da475b122b98fb28f2e63a2a2cb999288d2e62d7624b984dd8e2e639c228b98bad8c2e639b620b985e78fce6104e33d8979cc30046e731f65139cc20f476731ce1159cc2f3c66731ff9119ccb7647a7333d9169cc5d6c6a730b5b129cc5aec72730a67149cc750462732359109cc30047c731d89171cc7d946c731fd3131cc7a2474730989151cc7f0464731d71111cc7dc478730939161cc5f246873177b121cc7dec70730869141cc236c60731cdb101cc7c1c7fb31e8717ecc2a9c6fb31f1513ecc778c77b3248115ecc2bcc2f4933d9841e88f6616f63dd984538a5625bb30c011aecc5f1c4bb30a271cecc5d6c53b309db18ecc5cec43b30b7b1f6cc7b6c5db309891b6cc24e44db31fc10ea04eb6671b22ad98be38cb66104e22d98bad8f36639b62cd984dd8d36664a224d995cc8e28271b31f65146cc20f461b33999106cc73847eb30bcf17acc7fe46eb32ce113accae6476b3175b15acc5aec66b3265911acc22ec7ab30cbb16acc736c6ab316db12acc2a9c72b308fb14acc778c62b315e310accd6647cb30939172cc2ff46cb3158304be4996618023a598ec48a9663d12325984c4889662fe23c598ed08b1663f6234598be4891666b32385990308a1663ef63059847d88166147e3f998e6d8be662db63799855389e6610ce3b9998288578a57330c0119ccc5cec47330b7b1eccc7a245b331da11accc7d944b331ff90f1c4e6663eca2999841e8c6663a2a219999288fa662d762e998e708da662eb6269985e78ea6616f62a9984538ca66127222998f1c8f26670d21de2964cc5d6c69331cdb124cc5cec71330b87144cc26ec61331675104ccc9447e330ba10f444bc6618023719845389c66154e3b198bad8ac6639b6331985ad88c662d763d19845d8b4663f0e2a189a8cc30044a3317c71c8cc209c52330a27188cc5d6c42331cdb1f0cc276c5c33173b1b0cc2e1c4c3309bb1d0cc7b6c54331e75190cc75044433325113f44f0662eb608a6960cc300468330ba7120cc219c70330c67140cc5d6c603316db100cc276c7fd30b5b17f4c211c6fd30abb142049fa6104209889df4c300457d308bb19f4c7e1c47d31e891ef4c2e842ce92de984538d7a6154e25e98bad8e7a639b629e98be38c7a614ce21e98fd38c1427dd30b5b1774c536c6dd31edb1374c5d6c75d31cdb1574c276c65d30ba71174c799c79d30a2718284b3a6161634e98b85893a6156638e9862d8a3a63b1630e98b35876d241d30b5b1fb4c536c5ed31edb1bb4c5d6c4ed31cdb1db4c276c56d30ba719b4c799c46d30a2711944f5a62b122d698be98d5a62cd6256984b58e5a63b16296984258c5a62f962169862d8f9a612362e699e348d9a62fba266985ee8e9a63d3a2a698b4e8c9a6169222698fae82aca78d315891634c5d9468d315691234c75a41691386985fe8a1a62eb2097c9834cd6a440d30a4d0eaf4fea616ba0ab297d4c30046f531d8913d4c229c77530aa715d4c5d6c67531cdb11d4c2d6c7b5316bb16d4c22ec745135a98bb2896a62ed239a9854e8a6a610a231a98bee886a64d5214f49f54c2a745d5317dd1b54c23d44d5335210f0d4eaa62cd62aa985598caa63b160c5a9154c7f4c7953080b1654c582c3cd934a98f6285d9249531de31c54c7c345153088d0b364c2a63bd620a98bc58786a7e530b650f8a4bca62f161dea9b94c212c1235272986008eca63b122b298fb88cca616e226d09194c20f47a532f090fe94b4a6180235298ec4894a614ce39298f338a4a612ce31298bad884a639b63e2984ed8b8a62e7636298a6d898a63b763a298f448a8a6131232299d288750244530b6d1e14c84c458532ac91a14ceb24485323c91f844e0a62eb60a669414c3004605317c71014c209c7f930a2717e4c5d6c6f931cdb13e4c276c7793173b15e4c26ec67931edb12e848f263fa63dc991688b7267d9235c98e768972657220a3e9ce4c282453931d3518e4c7a2443933f810b3a4fb2618ce2ec993e88db2613b626c985048de02759308611ba44ab263eca32c98e8a88b2664a23cc98b5d8b326137634c98edd893262eb638c98e6d8a32613b630c9845388326174e3f4984138bd2612ce25309ba4c30044e9317651da4c7f4c5693208919a4c3284469316a11ea4c7a845a930aa11aa4c73b44a931f6d1ca4c5da452930a3f18a4c5d7c429327311f24c89245c9317c71b24c209c4c93175b1d24c736c54930ba71924c799c572122498ec48f1263fa62c4998448d126174e24498bd38e12618ce28498bad8c12611b6204984ed8fe262d762f89843d8de263d8e27898f138ee2614ce2b898eb38ce261576238985448f6262ee22d898be48d6267912258986398e6261126298999448c626551221898e6e8fa263eca2e898f348da262cda26898ef28ea263f9a16f29544c248c51413289841e88a26512224889e44c7d9459131d651a44c2b743cd124898fb28e2262dc628898bf28c182611339f1041e4822646123f098fb685d7a5e130bd31b84c774c4e1309531d84c754c56130c731984c7c4c12f923098fb28f4264de22d098ffc8d426179e25099f048e42662122e309484c5d5412f9310995f88842643e230089f04c30045c1317651b04c2e9c4c130c671d04c5d6c541309db1904c2d6c44130abb1e04c7504581308f11a04c2a24481316091c04c2d142bdd2809842585d2a6013083d1004c7f4c7fe30bd317f8c774c6fe3089313f8c2a4c77e3341106394afc6107a33f1853388fc63cce3df18bad8b7c639b635f185d3897c6104e39f185e98a7c63ba631f185498fc4243e31fd31f78c5f1c5de3175b1b78c2e9c572126f186008ebc63fa62af19eb88cbc62f8e22f184138f3c6144e2cf18bad8d3c639b624f184ed8e3c6118e28f185d38c3c63cce20f18f6d8fdc63a822f718ee08ddc611e227718e768edc6147e2b719ec88cdc63ba623719a588e2427ae3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb30909ac778c7c6b36210af14b8d62f760ca89b1ac7d944c6b1ce91d1ac594419612a3586008c8d6107a22358f1a8f0d6126a2c3584be8d0d615321d40921ac5d94706b17d3141ac2c2c606b170b0559480d63b123fd585bd8bf5611f637d58bad89f562db63bd58b5d8af56197633d5992888f562f923dd5840487a225bab0c011aeac20f44bab1f191ceac5c6453ab097d18eac5d643a8121d58ea58fb563e962ed58ec58db56189626d5862d8eb562a362ad5984a85f7265ab0c01116acd66479ab0939166ac756469ab08990ea049356180238d586088a3563bc21d40986ac762441ab1f651faac7f4c5eab1edd1baac54944eab1d251daac232456ab0ac919aac5ba43e2923558fe98f55617a62d559f748d556742216e292aac7fb459c939558fee8a5563ffe315584b58855615363e558bda8b9563b6a36558bbe8250a4cab1fdd1d2ac5f4c54ab153d192ac74f41565225584008f1563fba2c55864a8d156162e24558f1b8e1562dbe28558bef8b05260ab2115102acee547f2b0bdd17cac246c6f2b084b13cac25ac3b693b959d4a876d2572b0b5b19cac5d6c17b523958bb28f6562e122d958ba282fc26b2b16c50bb24965650121dca9ccac3004532b1f6518cac7504432b0b5b1f4ac5d6c5d2b0bdb1b4ac229c4d2b26790f084ea562eca2a958b358ca5612d622958ec58f25610962c958be58d2562e962495848d8e2562fba28958b7289392612b1589104ac5f4c7e2b175d178ac2d746e2b0b49138ac767415653b158f268d102562b0b5b198ac536c462b1edb1e8ac5d6c5a2b1cdb1a8ac276c4a2b08a71c8ac799c522b0a27188acf8044fc9211584f285d927c2b0b5b170ac536c6c2b1edb130ac5d6c742b1cdb150ac276c642b08a7110ac799c782b0a271a204b0562eca34158be9890565c8a381596748ef92502b1f43180ac550c12f920158a6d875027fcb16d117f2c5e44169137e585ae8f5124fcb164d1a204ef962eca2be58eda8cf962cd623e584b58f7963b162de584258d7962f9625e58ba58e796123629e58bee8c79617ba21e584fc893927dcb166b1772c25ac6dcb1d8b1372c212c75cb17cb1572c5d2c65cb091b1172c5f7479cb24e505ee4b3963db634e592808c39249cb15891c72c2cc451cb3b650b984c39616b620e58a6d8fd962eb62f658e6d8dd96174e27658f338c02276cb09a915b2c28a416913365910288d9672ca3d6584138b59660f235658e6d89596137632509cb2c7d9452cb298518b2cd91442cb2e451f32cef145ccb21251b32cc1944ccb16f91d32c7fe454cb0bcf1932c738444cb1db51e32c25ac58cb084b1a32c5d2c48cb0a4d1c32c5cc450cb08510eaf4c1963ffe206585268fe96674a2fa585ee8de96123627a584258ee9612d62ba5854d89092674b3c2511d2c762c7b4b17cb16d2c316c6b4b21a512d2c28fc734b23851ce84a6962eb631a585d38774a434b0c011f52c56245d4b1d891b52c20f44d4b17d31d52cd2a4554b0bcf1952cbea4454b39d11e52c2024594b173b1a52c7cec494b0cbb1c52c5f24514b175b1852c236c414b16db1f92c7f245e4b0b5b1b92c5c9c4e4b08fb1d92c2d24564b1d411992c24e4464b1f5d1e92c5c645a4b0a991a92c2acc4a4b097d1c92c29cc524b0a631892c7a8c2dc5212586008f8962d762e2584dd8d8962eb626258e6d8e8962e762a258a6d8c89613122225847887502784b1fff1612c59ac684b0c9b1212c76d4704b15b51412c7384604b37c504a1480962eb616ba9fe2c75745f8b155d1ea24df162eca27c58b048d412778b0c0115e2c5d94678b1f6511e2c20f47b8b1e8916e2c5cec6b8b1f3b12e2c22ec738b0cbb14e2c8e14638b175b10e2c236c7d8b1cdb1762c5b6c6d8b0a3f1362c2d6c758b17271562c2a9c658b08fb1162c7504798b0a4d1662cd2a4698b0bcf1262c7fe4718b35991462c24e4618b17191062c2a647e8b097d17a2c27e46e8b0a6313a2c5564768b16e315a2c2abc668b1ea311a2c29cc50213d458ac48b5162fa635458ace89516133a394585a48a516156631458615885162c961e5a9f22c31442f912e458bb485d926c8b20451322c28fc748b17651522cd2a4648b0bcf1122cae64788b175b1622c5aec688b3c791222c32ec708b16db1422c23ec7a09304584ce82aca408b23851fc2c7a245f0b3c791bc2c5fc44f0b16bb1dc2cdc44570b175b19c2c2e9c601123858b9d8f61615762d858bad8d61613b6258585338e61618ce300894c2c3004630b1f6510c2c74547d0b32511742c5aec6d0b09bb1342c76ec750b175b1542c736c650b09db1142c2dec790b0ba71642c536c690b09671242cc024710b0a3f1442c9414610b2b050ea04821618023f05841e8bc166b3237058bd089c162eb23b059484829d2560b17651982cd2a4460b0bcf1e82cd6645a0b1d591a82c7d142bdd25058bb28e4166952290585e78c41612722105844c8f816158a1e6e9702c25346c0b1f551302c29d4740b17ad1502c7f4c640b1edd1fe8488163eca3c059dfc8b0163a2a34059928890162d76380584dd8a0163b7630058bad8801639b63ff984ed8bfe6114e37f9841389fe612ce34409dfccc1e457f3277919fccb7e447f3175b1efcc5cec73a12df986008d7e616b625f985338e7e63a8229f984788c7e6131221f9845d8fbe619762ef9855d8dbe639b626f98b6d8ebe613b62af985538cbe611f622f986338f3e660122cf9851f8d3e671f224f99a5482f3a71f31f65147cc20f461f31ff9107ccd6647ef3093917bcc578c6ef30a991b2c49de63eca3b799c3c8ade62eb633798b5d88de614ce3d799e3c8b5e611763579855d895e639b6397984ed8a5e6154e31798633885e660123e79851f8b9e66952367985e7899e63ff234409d3cc20f454f31675193cc79d444f30b3514844f1e63b122c798f448d1e6131224798bf88b44270f3173b143cc28243d1130798600881e63b123fb98be38bee6104e37b9851389ee62eb63bb98e6d8aee613b633b98b9d88ee613763db98f6d8b6e63d12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20dd9ece8fd7610ca2f5d84728dd763f4a275d86328ed765e9a2b5d85a48cd7618a6235d85598f5763bba2d5d8e918d57644ba255d8b7a8e57615ea295d85068c5762c1a215d84008f9763fba2e5d8f5a8d97610aa265d862a8e9763d7a2a5d8f408c97614b20882912ec200478bb1fdd162ec53ac68bb1ceb122ec2bac70bb084b142ec312c60bb164b102ec74ac7f3b162b17cec556c6f3b1dab13cec78a4773b1d7315cec26e4673b0afd11cec781456393d9d84008b6762b12359d8bb2896763fba399d8be98a6767c3a319d85a4886762b3a3e9d86528ba763bba369d85ae89a7615663a9d8e918aa76663a329d8a7588a7639d63c9d85758b2761096349d8625892762c96389d8e958a2762c56309d8aad882763b563f1d8f148bc763ae6371d84dc89c7615fa3b1d8b028ac7619821d18998ec2004463b1fdd1e8ec5bd45a3b0af51a8ec21544a3b0c551c8ec5834523b1ebd188ec7a04423b0a590ebc4f8763fba2e1d8be98d8762eba261d900e8e8763bba2a1d84ce8c8761566221d8bd18f07617e62c1d8ebc8d0762e1a241d8f428e0763e060a52940ec2dec603b1edb196a480762eba1da89ff6c2d043d012fed8fb28dfb62e2a27ed91688f80277db1f6515f6c2a8c67db1da50fdc48fb617ba3ded8bae8ebb25bdb1fd31af6c5f1c4bdb08271cf6cf64453db175b18f6c736c43db0ba71f76c799c5ddb1dd31b76c2f4c4ddb095315084ebb62fba2aed9bf282f7265db16090f2248bb62fa63ced9bb68b3b6608a34ed8fee893b66eda38ed921a8a3b63bba30ed8b0d883b63b163f6d8b758bdb63a362d6c9bb6c7f744edb0a5b1db6c596c56db178b19b6c212c46db1eeb1eb6c5c6c5adb2ff50b864d5b61002256d8ac48e5b62da2296d8e688c5b63d02216d8ac58f9b63f162e6d8ec58d9b61096266d8ea58e9b610562a6d8b988c9b63f220b489136c20f478db1dd31636cdeb417a5346d955085b8a48db0c011c36c262450db1e891836c75c440db0c090ea04feb6706215e297d6c59342bc537ad854989eb616a6097c9dd6c3004575b0ba719d6c319c475b175b1ed6c276c5b5b0b5b1ad6c5aec4b5b0abb1cd6cc9447fe929ad86008c6b63b1221ad8ad88fab63b6216889756c7f4c6d5b16e31356c2a8c755b0c731556c794c2a1532ad845388ab6154e3cad8bad8b2b639b634ad8533892b63f4e30089c56c5aec515b1dbb1856c5d6c415b09db1f96c2e9c5e5b096711944dcb612ce30089396c20f4765b1e751596c59d4665b1755103a48cb62d763d2d90928b4b62eb638789a96c23c44a5b2e050b444e4b679ea292d98448c4b664a2212d901282e9a7c5b16ed0f7b4b8b63bc6362d8af1898b63e462e209d16c7624545b1fd31916c5c74445b1f1d05364f0b62db608669616c5d94685b16c51216c7b14705b08c51416c73dc605b155f1016c59bc7f9b1e9317e6c53c46f9b0bd313e6c2214779b17a715e6c236c140d33cd8fee88f362fa63dcd8e988b7363a9635cd85a5897363b1639cd8bc58a736175631cd85b5887363a363ecd84758bb362aea36cd8a7a89b3615ea3acd847e8ab363a4632cd8f5e88b3615663ccd8fcc8b3363b4634cd8ef9875e2499b15891c66c5d94519b17d31866c3294419b0aa51ca24fd362b2616f297a6c5d946e9b086513a6c31947a893b4d913a8ad361972334d85a588d362f1609aa9ea6c54e43d712d4d846d8d5363ace16f292a6c5d94729b1fdd14a6c5f4c629b17c310a6c7f0c7c9b0c231726c21446c9b1d311326c752c749b0b4b1526c762c649b178b1126c2eac789b09ab1626c55e4689b08e50f5c491361002384d8b0d8a1362a36304d8ec58813618963f8d8ac58be363e96378d8e9889e3616623b8d85c88ae3614c21e8099c6c3004471b1d891ec6c59345b1b368d1ac6ce7244b1b0b871cc6c211c531b175b18c6c5b6c431b0b5b1f46c5aec5d1b0cbb1d144da362c9a3a749346c2134197d3a8d841e8aa363fa6328d984688a3615c63c8d85318b2363cc6348d84be8923618e6388d84c98a2362f3a16f29846c20f4411b1fd31f86c7c8c5e1b0ca31b86c25f44e1b0c731d86c53747b692b0d842e85bca661b084b0ee548c362ea20ca89e86c32945a1b17910f5c4d4363fba250d8be98e4363f86290d841182c32621b08011086c596c7c1b320d1706c212c6c1b1d911306c7e2c3d013a0d8fa58a8361896151a9906c2004441b0c5b1e06c596c581b1d8b1a06c212c481b1d4b1c06c7e2c501b1d311806c5cc4401b1cd112fa4ffd678f2322497fac2e8c3d7937f5840089fd62f963bf584158afd63b1633f5842588fd63a963df58fc58b7d6166235f58530897d63ac21e809cfac5d9453eb1fdd18fac5f4c43eb1ddd1f7ac26745deb0ab31b7ac5e8c4deb0c651d7ac75e455eb2581197ac2fcc45eb170305294f3d661ca2cf591c28d3d671ea0c00927ac254c2a1538f590228c89251eb363106004c3d62bc620f58ac68fdd65cea08a697bacc9446eeb3c791ce849dd6107a3b7597da8a6d256eb0cc719bac2f1c540923758ffe825f27aeb158916bacbad42fa53575841e895d63d1a397584c68a5d62f0631759b10885d612fa3e758eaa85fd25ceb175b04a34d9d62c9a26759c5a8e9d62c6a1674953acd66464eb2dd5049c489d62eca3c7584288b1d613f217309a3ac200448eb17651c3ac7a0450eb0ad1189a4c1d63e8a1652903ac54d412f93fb58fc885cc25f6b1f871bdac311c4f6b1cdb1ddac276c576b0aa719dac53ec52b123b5949a82a9a7b6b1f5316dac318c2a1535b58400896d63fba39b58f4a85d32536b1eed18dac79d4436b0c011f5ac7bb459692eb58b4e8dad63d3a3944935ac2e1c756b1f87155ac5d6c656b1cdb115ac299c796b0aa7109a4b2d674f234b58faa87502496b08310ea04e2d6170e28b58fc38c2d62eb620b58e6d8fcd614ce2f3585538d1026e6b0b31139ac5cc4766b1cd1159ac5e44666b1d91138048cd618b63d358f2d8b4d63b1635358b25894d63a963935861589392526b1cdb0fbd4c4d613f2) (ReplayFast.packedGroup 6 0x23851129c58243d113c5385338b14e3cce34538bad8914e39b6385385d38a14e104e226c9829c300440a71d891fc9c7d945f27083d1bc9c25a44f271fe51dc9c285457271d1519c9cc90c47271d111ec9c32445b270a911ac9c5a444b2714e71cc9c279c5327151718c9c7c5c43271d971f49c215c5d270c571b49c555c4d271d571d49c5604552717811949c9c8c45270be71e49ca68c592732ad1a49cf84c49270ba71c49c219c5127175b1849c5b6c412717fb1f89c241c5e270a671b89c23ec4e2709391d89cd664562729131989c2d644627097d1e89c32645a270c051a89c58244a270a451c89c554c45c529139b318c44e682621139cf185b8a7c27083d1709c2f4c6c271dd31309cc02474270a931509c299c6427097d1109c5d6c78270b831609c2dec6b3134138fe98904e174e38138bd38a04e10ce30138bad8804e11b63fe38b6d8bf8e2ff637e3853389f8e3cf63be38afd8af8e11f633e3850288f8e18e63de3849c8b78e7f9a35e39df68978e2e4615989cf1c20f453c7383118f1c2e9c43c708671f71c5d6c5dc716db1b71c55ec4dc708fb1d71cd66455c715831971c558c39b122e3841e8f38e3fa62ce391368d38e174e24e384338e38e2eb628e38b6d8c38e3d8e20e385338fd8e11f62f6386398dd8e6b32276385ac8ed8e12fa2b638b918cd8e2dc623638ef18f58e3e1a2d6384468d58e2ea625638b04855b272c71fdd14b1c27ac62c71d1b10b1c2d347cc71ebd1731c5f544dc1366398048998e174e3a638bd38a98e10ce32638bad8898e11b63c638b6d8b18e2af634638efd8918e2ff6386385b38a18e3cf63063847d8818e140a3fa3849c8be8e6b3237a39fe689e8e67463ba384b18ae8e18c61cd899d1c20f4474716e31ed1c73e45b470bfd1ad1c73644b4715991cd1c53745d5929a3841e8c68e3fa621a38be38fa8e3f8e2ea384138da8e2eb626a3846d8ea8e39b62aa385bd8ca8e174e22a38ebd8f28e17f62ca38f338d28e6b3224a385e98e28e3ba628a385c18c28e112620a386398fc8e2aa62f2384058dc8e39f21cd89391c5d94764715f91591ce48c664717c71191c5d6c7a470ba71691c2f4c6a471e931291c2314182d392391c28a48e655a312398448848e174e3e238bd38b88e2eb63623846d8988e2ff63a2384838a88e14ce32238ec38888e198e3c238eb38b08e748634238b0b8908e6f8638238aa98a08e2c1220229811c2934426920238b448ff0e148a2fc38a78830126f871fd313e1c31cc77870a7315e1c224c67872a4311e1c5f4c7b870a9716e1c21346b87085112e1c9f9473871ce114e1c89d463871d4b10e1c2d2c7d871f4b1761c762c6d87178b1361c312c7587158b1561c2dac65871d1b1161c226c79870c5b1661c26ac698708eb1261c546c718724351461c2acc618739431061c5b8c7e8716f317a1c268c6e870c9d13a1c30347687156315a1c5f7466871ddd11a1c55d47a871fe716a1c27cc6a8714f512a1c2ad442b939438fe98a50e124631438b918850e39e63e439d408b90e2daa3643860b8990e29e21d2c9d21c2d142ec92a4386518a2326487083d1121c7f4c788721fd1621ceeb4688732511221c5aec708709bb1421c76ec6087175b1021c736c7f0709db17c1c229c6f07082713c1c259c7707300915c1c288c670716230b7148e0e3ffe3d838aff8b60e2cae3583842f8960e29fe39839dd68a60e7d0631839e818860e7e0632509f41c30045d071f651b41c7f4c4d0717151d41c222c55070a8b1941c31cc45070a671e41c799c590709671a41c5d6c49071cdb1c41c276c5107173b1841c536c41071dbb1ffa4fc0e13762f038edd8dc0e39b6270384ed8ec0e104e372c9581c5f1c66072dd91181c5d6c57313d03983c8f3d25a071fff1a81c56fc4a071ec304174e40e3ffe290384eb8c40e3d861fb69081cc1e412f93e038ec48b80e3d12360384c48980e18123a038ff88a80e2ee23203909285f2244070c011e01c20f45807173b1a01c32ec4807175b1c01c5b6c50070b5b1801c23ec400735991ffec24e45ffb1d591bfec2d64586927fd86128eff6178a16ee95fec736c104d33fd8ba987c3a47fb1f651efec30945bfb1fc505974d7f63dc21d4092fec762473fb1fd314fec549463fb0b251016487f6107a3efd8fe98bbf6182636fd860789bf6775a0bd29d7ec7a4c17a52afd84008cbf62b1222fd8bb28f3f63fba2cfd8be98d3f62b1624fd8f258e3f62d9628fd8be58c3f63c5620fd85958fdf617562f7d8b758ddf63a36277d844d8edf62f362b7d862d8cdf63ab6237d989e8f5f63c362d7d8bc58d5f61456257d84d58e5f611d6297d85cd8c5f612b6217d905e8f9f64b7a2e7d85a48d9f6194a267d8f148e9f64f7a2a7d85598c9f616ba227d86328f1f62f462c7d85f98d1f62e1a247d8ebc8e1f61606287d8f908c1f62d0a207d8f5e8fef62cb22fbd8f408def62a462edc93dec7f74777b1d2315dec26e4677b16f511dec75cc7b7b1e0516dec5bf46b7b1ecd0589496f6100239bd8bb28a6f63fba31bd8be9886f62eba3ebd84328baf6403a36bd9c5e89af615663abd85528aaf63a4632bd84dc88af62dea3cbd8b608b2f62dfa34bd8f40892f62e4222ec9c5ec7f74517b17a3185ec94f417e520bd8ac48fcf63fba2f3d8be98dcf6133a273d8ace8ecf65e9a2b3d984a8ccf61566233d85a48f4f62f462d3d85f98d4f6403a253d8b868e4f63af2293d855689072627b1589109ec5f4c7c7b23ed171ece0f46c7b095d131ec7774747b099d151ec5674647b2f4d111ec2acc787b0b49161ec5e8c687b0bf3121ec5cb44039383d84008a0f62b12303d8bb2880f62fa63fdd9c6e8bf7673ea37dd8bae89f7616ba3bdd984a8af76169233dd855988f76499a3ddd8e918b7765dba35dd8f40897762f3239dd85768a77612c231dd85ea8877611423edd85a2877c25dbb08011b6ec58644dbb09b91d6ec56ac55bb1dab196ec312c45bb164b1e6ec58ac59bb0aeb1a6ec78a449bb0ac10b7a4e3762b1228dd8bb28c3762fa6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5b128dc5aec72370cbb1ab54a46e107a311b85ad8846e29b63e1b8f6d8b86e2eb6361b8e6d8986e13b63a1b84538a86e3cce321b85138886e7c02346c9e0dc5d6c583717fb1a0dc241c48370c0504224e06e2e321d40940dc53441691301b8bad877ea4037175b05bd4ffae16f62feb8bad8241a6fd71611195549fae3b1617ca9df5c7f7457d714fd1e994cfae2a9615d091f5c20047bd71d4b16f5cb1ac6bd71d8b12f5c24647c5539eb8e678a7ae2dda157698f5c5dfc43d716ed0afb4fbae147e2eeb8b7682bda6dd70c011375c208475d70c2105424abae3fa632eb85e988bae3ba63ceb86498e24259d735f504004d3ae140a08849275c200471d715891475c5c4461d717e71075c9604142d3f6b85c38bdae108e376b8bad89dae2db63b6b85ad8adae2d76336b865d88dae64a2356a9eb5c2e942de52d6b97d587f4a6ad70c0112b5c762472d71e8914b5c262462d7080910b5c28247cd717c91735c75c43a81366b8fe9899ae17a63a6b8ee98a9ae3e2638909935c2e9c44d734311f644f1ae3a721f789635c752c68d70b4b1235c762c70d7178b1435c2aac60d709ab1fd5481ae10a23b4c9fd5c54e419712fab84058deae2c160a6c93d5c596c48693bab8fb28aeae104a33ab849c88eae60a23dab9e16823ea5b571da505dc4d6ae100225ab8ac48e6ae2e6229ab85988c6ae172221ab8fc88faae3da239009755c30046d570ca11355c5a8415f13aab8f508aaae3d821d409955cda3445572cab11954f2ae2eb617c69655c2e1c695738291f00492ae2d5217089c55c8e545157155d05ee4c2ae3bc620ab8f238fcae11b60ca69795c2f746e5717091395ccc3412353b2b86398acae3cc609e29995ce0a4174d232b9b3a8f4ae6d1a2d2b8be38d4ae2eb60b869295c5cc472570b311495c2e446ad9312b8ec5884ae18b624349f15c562c3d012e2b8ab18beb26c57151b05ee498ae2c5e3a2b850c87dba54571d891915c7d9444570ba91e15c21a43e292c2b929082eaa6857083d1215c7f4c70570a931415c224c5e01302b8ec4880ae3eca3fcb8a948bf2e11521f149be5c7f4c4f970bd31de5c774c5797383119e5c224c4797080b1ee5c209c5b970c731ae5c736c3ccd25cb84fc85d9273971fd314e5c582c6397080b0ab64872e17a63ecb9c188bb2e3d2636cb854989b2e2f8e3acb8bad8ab2e2cf632cb85bd88b2e2b3209389e65c7f4c59971e311a65cca2c4997244b1c65c2f4c51971dd31865ce0c441971e931fa5c2a4c5e97080b1ba5c5f1c4e971fc71da5c5d6c569708db19a5c74ec46970a7b1ea5c2dec5a970a871aa5c561c4a970b871ca5c231c52970c8718a5cd66442973a011f25c75645c97368d1b25c5b544c972f8b1d25c762454971fd31925cc35444972ded1e25cc02c58970b1d1a25c7c743c59244b85d38e12e10ce284b8bad8c12e2db6204b85ad8fe2e2f8e2ef297c5c30046f171d8913c5c7f4c77170bd315c5ce0c467171e9311c5c5f1c7b171fc716c5c5d6c6b1708db12c5c2dec731709c714c5cd66463171da110c5c5e847d1722b31745c20b46d17166d1345c5c7475172ded1545cd7cc2cdd328b904588a2e2f8e3c8b8bad8b22e2cf6348b85bd8922e174e388b849c8a22e17a6308b8f498eaca4117083d1f85ce0c45e1717a71b85c219c4e1708db1d85c5b6c56170cc71985c23ec461709391e85cd6645a171d591a85c560c4a17097d1c85c2a4c52170c991885c200c42173bf31d054f82e741a22749705c5d946c171e1f1305c751439dd3a0b8bb28a82e7be6320b9dd68882e68163c0b8fbb8b02e2e8a0c6e9a05c5d944817280b1c05c331411ed280b8ea285d9260171d891005c7d947fe716f117f9c5d246fe70b2913f9c24a47e513bf38ec48afce3fa633f3858e88fce3e3a162c9ef9c5d945be73cf30b374d7ce6de625f39c188e7ce174e29f384338c7ce2eb621f38b6d8fbce16b62ef3847d8a9d26de717651379c5f1c75e7175b1579c2dec65e735991179c756479e71d4504f74b3ce180234f39ad9893ce6ce638f384c08a3ce7ee630f38bad883ce2e7224b29fb9c2d6c5ee717c71bb9ccdcc4ee72a751db9c23ec56e716db17d94cdce7ae6237392d985b8a7ae7083d16b9cc2246ae717a712b9c219c72e708db14b9c5b6c62e7172710b9c23ec7ce71ea31739c2ff4127136738600899ce6f663a738bad8a9ce16b632738be3889ce3a823c7384788b1ce546634738b71891ce5a66387397d98a1ce2db63073847d881ce3e4e3fb3953a87a8a5f67086718444dece107a27b385bd8eece174e2bb392598cece127223b39acc8f6ce3ba62db385c188c026b672a331199496ce194e39b385538a6ce11b631b38e6d886ce3cf63eb38fbd8bace3f4e36b3849c89ace17a63ab3854985662556717651959c23143b9d22b38be38f2ce2eb62cb38b9d8d2ce141216889259c2c9c716708a71459c2e9c616716e31059c2f4c7e670a930f514bcce16b637338f6d89cce2eb63b3384ed8acce174e333385138c22246670a4d0af14f4ce2dfa1cf49699c20f46a670a931299c2b5472671f231499c2ff4626708a31099c2f4c7c6717a71719c236c6c6715db1319c30ec74671f5105104a8ce114e32338553888ce2eb63c338e6d8b0ce2f8e34338fd38c222486716090b444e0ce180228338be38c0ce144e20338bad8ff4e13b62fd38b9d8df4e3db627d38f448ef4e13122bd386048889267a7305311e9cb74c7ba71d5710fe4b74e2eca35d38fb28974e107a39d38fe98a74e41a631d385118874e2c463ed3862b8bb4e775a36d385e989b4e3d263ad384778ab4e59a632d38b7188b4e3ff23cd38462878ba59a708a71a69c2a9c49a7175b1c69c736c51a716bb1869c22ec5ee920d38bb28fd4e7a062f539ca98dd4e2c2e275392a98ed4e470a2b5384c48cd4e29e223538ea28305a7aa71e8116a9c762c2b1535538ab2873e24aa72e490fe94e54e3fa629539e298c54e64a621538be38f94e2eb62e5385d38d94e17a626538ee98e94e11262a538aa9831ca64a7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34e79f0585f7249cf17d50bda4e39e2fba28e79fe282f7261cf08011073c7f747ecf256717b3cfb946ecf2d6713b3c7af476cf0c4315b3c5ed466cf1fb511b3c20d47acf0c550f404b59e10aa35678b2187ed24acf158b1cb3c7e2c52cf1d8b18b3c212c42cf1d4b1f33c586c5ccf082b11724d99e44ea266784288ea1a74cf1f651533c5f1c64cf08271133c5d6c78cf1cdb1633c2a1c68cf09bb1233cc9443e29386784008a19e3fba3067854e8819e3f2a3fa79f548be9e2fba37a78b4a89e9e2aea3ba78b0d8ae9e3b160b6a99d3c20f4474f1fd31ed3c57f45b4f1f7305c94d69e14ce25a784b38e69e2eb629a784ed8c69e2e7621a78edd8fa9e64a20a889753c5d946d4f16ef1353c27143eed3aa78ac48aa9e2fa632a78e8d88a9e2e363ca78ec58b29e109634a78b0d8929e105638a78b2d8a29e2fba30a785ee8829e2b3a3f2784ce8c9a25e4f0aed1b93c73b4141d2727965d8241a764f3f3b0bb24ac9e2bf217649993ccd6c1801232786008f49e13822d278ee0874b26a4f0aa90be44949e2a8a392786008a49e3eca31278fe98849e5bda3e2798448b89e174e36278bd38989e2eb63a27846d8a89e39f6322785338889e16ce3c2786638b09e40f634278ea08909e138238278ee08a09e6962302786398809e2aca3fc784a98bf1e29ba150a9be3c30044f8f1fe11ead4ef1e18022bc78b708cf1e17c21d4091e3c7d947b8f0c2516e3ca71c6b8f318112e3ccc1c738f2ded0b4b4a71e180231c78fb28871e107a3ec78fe98bb1e752236c78af189b1e4f0e3ac785d38ab1e2f4e32c78fd388b1e18ce3cc78bad8b31e11b634c78e6d8931e13b638c785ad8a31e2d7630c78abd8831e39f63f478efd8bd1e16ce37478bdd89d1e2e4e3b478f438ad1e15763347992888d1e40f63d478ea08b51e53f635478ff08951e138239478f608a51e3a72314785448851e688e3e478ef28b91e15e63647847c8991e39f23a4786398a91e3d46324786468891e137a3c478a858b11e3f0a14d89a23c7624488f1f651c23c7f4c508f1f151823ca8ac408f15651fc3c5f245f0f0c731bc3c73cc19512787841e8ee1e3fa62b879afd8ce1e67f623878be38f61e3f8e2d8784138d61e2bfa25878fb98e61e2eb62987846d8c61e39b6218785438fa1e164e2e8785fd8da1e137626879a4387a8a750f1d4b1543c2d2c650f1d8b1143c5e2c790f0aab1643c26ac7a99348799288a7ea490f17651c43c89d4510f08511843c752c410f0b4b1f83c762c5e0f178b1b83c2aac4e0f09ab1d83c54e4560f1ce50f5c4cc1e2eca23078fb28f41e3fa62d0784b18d41e6302250786398e41e2f8e290785798c41e3ee621078bad8f81e180e2e0785d38d81e67f626078e678e81e12be2a078b7f8c81e2f7e2207913a8f01e13f22c0784288d01e3a96240785a58e01e3b1628078bc58c01e1556200784d58ffee2a722ffb8b5c8dfee3d7227fb860c8efee114a2bfb9efd85bba67f71f6511fdc309417a53dfb85e28b7ee29e20a849afdc7d944bf71fd31cfdc30944c2129fb8ec48c7ee3eca21fb8fe98fbee15462efb86398dbee2aca26fb8f8a8ebee2b4a2afb8adc8cbee2f9222fb8518873e279f7084d0fe74b3ee603608a69a7dc95ec47d924fb8a6d8e3ee6b963e00947dc2e9c61f71e67107dc289c7ef71f6517bdc209446a9377b8be389dee104e3b7b8bad8adee39b6337b85d388dee3cce2aea9ebdc57f412f92d7b84b282be26af7287b0fb2495ee1002397b8ac48a5ee2c36317b8a8d885ee3b163e7b86258b9ee2b16367b8be5899ee3e963a7b8b988a9ee1662327b85c8889ee3f223c7b8f688b1ee15a2347b85a4891ee111e387b8e8f87a0250f728f5183dc309441d1207b86008feee3eca2fbb8fe98deee2d4227bb86508eeee5d562bbb8a7c8ceee2aca23bb9e4d874e27b771ed116ddc5d746a1935bb8400896ee2b1239bb8e8d8a6ee2e3631bb8f8d886ee3b163ebb84258baee2c9636bb8ea589aee10563abb85258aaee166232bb85a488aee29a21e809e5dc7b1c5977175b05d34d2ee2eca24bb991d8e2ee16ee28bb866287b3a61770add105dc258c49e93f3b845282ae25e7715891b9dc752c4e770b4b1d9dc762c5677178b199dc5f2c467708eb1e9dc2d245a771cf51a9dc28a411e9253b8fb28e4ee104a293b92aa8935262773e2d065f484ee39ce3e3b8b7682d5a5c770a391b1dc23e44c770b190e9c4e8ee3f221530951dca0ec2ec9323b8bb2888ee118a3c3b8b6287dda587717c91a1dc281448771cf104424e0ee3b0a0c84941dc7b14607716c50507480ee3fa63fdb8e798bf6e3ee6162c9bedc5d944fb715f90b074ef6e16622bdb85688d6aa67b71d8911edc7d947bb70bc516edc53c46bb71f1512edc2a2473b71ea515284a76e18e631db84be8876e57fa1e669f6dcc2ac2fe92edb8f608db6e151226db85508750275b71f65156dc258c65b71565116dc5b8c79b71f15166dc5a9c69b716db04c34936e149a080c9c6dc300451b71f65186dc7f4c41b716a11fadc32845eb72eab1badc7de44eb709631dadc74e456b71da506394cd6e2d42235b865087de27ab709e10ea04b56e19462dca9aadc736c4ab71e870f8a4e56e13b6096694adc2e2c62b71f8b10adc5e2c7cb7084b172dc7bac6cb7176b132dc25d412193a5b8fce832a254b7175b192dc5f1c4d69225b8fb28f16e2d122c5b848a8322268b71f65122dc77144865385b8e9c823e250b71f65182dc7f147ed5205b8504859b27f370c0117cdcf5946f3720851c4d49e6e12ce3b9b84ed876ea57371fdd19cdc5f4c47370ad11ecdc2cc45b371d4b1acdc762c4b3716eb1ccdc746c53370c5b18cdc7af443370ab31f4dc30d45d370b5d1b4dc568c2e19269b84008ea6e2e622a9b8f10874c2653716e3114dc2de417713c9b8551831ca593709891a4dc7a244937177115284e26e3a82289b85ad8c26e29b6209b8bad8fc6e39b62f1b8b9d8dc6e13762f74938dc7d9476370b7b158dc23ec66372035118dc5d6c7a3716db168dc53a46a37) (ReplayFast.packedGroup 6 0x246f84358e1be3d36286f8fa58c1be411e206f85988febe18e22faf8e668debe169227af855c8eebe3da22baf84d48cebe164623af851a8f6be10662daf842987ab26b5f17dd12d7c2f74735f16cd14d7c9394635f095510d7c2d2c7d5f178b04354babe2b1236af8b8489abe715e3aaf8bee8aabe17ba32af927288abe3d523caf86568b2be3a9634af91ca892be3b1616ca9c57c5624515f17d31857c7ffc415f161b1f97c786c5e5f151b1b97c762c4e5f178b1d97c312c565f094b1997c5b2c465f0bab1e97c266c5a5f086b1a97c77ac4a5f0b9b1c97c7d2c525f09551897c2cc4425f16a91f17c2d245c5f0bf11b17c7a744c5f15d51d17c22b4545f15d11917c7734445f1e791e17c744c585f08330fd14d0be2b12242f8fca8e0be619e282f8b0d8c0be3c36202f8a8d8ff3e3b162fcf8bc58df3e189627cf8be58ef3e19962bcf8fa58cf3e166223cf8b988f73e3f222dcf85a48d73e2ae224aa92e7c5624739f09cb14e7c572c639f1dcb10e7c762c7d9f178b1767c212c6d9f17cb1367c31ac759f0c5b1567c21ac659f091b1167c5f74799f0bdd1667cc33c699f30951267c2554719f0a351467c7a746a8130cf9c738833e712e0bdc9fa7c2c846c9d2f4f842a87ed26e9f097d13a7c5f1c769f082715a7c5d6c669f1cdb11a7c229c7a9f1e6716a7cf80413c5354f8fb28953e2ff6394f84838a53e3c8a314f84a28853e2b8a0c049f27c2be45c9f0c310ea04d93e11821e809327c28a42fb93a4f84b58a93e752a324f84258893e12360bdc9e27c26a42ba12c4f841e8d13e13c6244f8f718e13e7c02284f86618c76a609f1cfb1027c77ec7f1f1d390e7c4be3e3b12378f8fb289e3e11d23b8f8e7485f22571f16bb19c7c56ec471f175b1ec7c5b6c5b1f09fb1ac7c7bec4b1f0b390fdc4e63e10e20b4894c7c2004631f1f8d15b34863e661e0c009f47c73ec5d1f1dfb1e354da3e2ff6268f84838ea3e180a0c449547c5dd42a19328f8be488a3e18e63c8f84a98b23e15ba150a9a47c5d6c3c75248f978782372711f161b1447cfa5c611f1d8b0e8d4823e10023f0f8560825525e1f178d1b87c77542f69270f8bb28ec3e138a2b0f8f6282dda661f16a1046c48c3e3eca3d0f8fe98b43e14ce350f85b38943e7c02390f86398a43e3cc6310f8a6e8843e3cca150a9f07c7d945c1f1ea51b07c73c41509260f8fe98e83e7c023b2a9507c7a24641f246d1c204883e7c0234409e07c5cec581f09bb1a07c799c481f08891c07cf804501f0c731807c7fc4401f1e651ffbc5f245fef1ea51d334dfde2f8e27f785138efde2eb62bf784ed8a07267ef083d11fbc7f4c7bef0a2316fbc588c3dc535f797e088f024bef0c011cfbc5f846bf929f785ad8c7de29b621f78f6d8fbde2eb62ef78e6d8dbde13b626f784538ebde3cce2af785138920265ef0801117bc562479ef1765167bc7f7469ef17d3127bc2cb471ef2c77147bc220461ef0c81107bc2c447eef171117bbc54c46eef1d4b13bbc2d2c76ef174b15bbc7d2c66ef1d8b11bbc5e2c7aef084b16bbc312c6aef1d1b12bbc316c72ef0b9b14bbc25ac62ef085b10bbc546c7cef2d67173bc5f746cef0bdd133bc7af474ef0a9d153bc267464ef0c43113bc2acc78ef09f318cb4b1de100234778ac4891de4aae387785408a1de2d0230778580881de3f123fb79bdb8b39a5f6f1e790ae84dede2eca27b78fee8eede2fa62bb7985b8cede2fba23b78b0d8f6de3c362db7848d8d6de3b1625b78bc58e6de109629b7860d8c6de3a3621b785cd8fade12d62eb7842d8dade5ace26b78f5e8eade18862ab78bda8cade3f6a22b785818f2de3baa2cb78fca8d2de3da624b7846e8e2de158a28b7841985c4a616f1765105bc7f747e6f17d3179bc2a746e6f099d139bcab5c766f0855159bc7dd4666f2237119bc310c7a6f1ebd169bc746c6a6f0b1b129bc5c6c726f1d8b149bc5e2c626f084b109bc752c7c6f154b171bc596c6c6f1731131bc54c4746f0ab3151bc7be4646f0b5d0ae8488de3fba3c379f6b8b0de2f6a34379deb890de3d7a38378e8d8a0de163630378ec5880de2f163fd78ea58bf5e14d637d78a9889f5e3c1a0a349debc5d9457af1fdd19ebc2c0c47af31d71eebc2d2c5baf174b1aebc5e2c4baf084b1cebc2e6c53af085b18cb4c75e2eca21d78b7285cc27daf1765176bc25ac6daf084b136bc5b9475af174b0b984ab5e69ae32d78fda88b5e12d63cd784258b35e2e9622749a6bc7f7449af17d31c6bc310c51af1643186bc7af441af1d1b1fabc2c6c5eaf171b1babc762c4eaf178b1dabc212c56af166b19abc29ac46af165b1eabc76d45aaf0ab31aabc2d741469255784008e55e3fba29579d538c55e48ae2157864a8f95e152a2e578eda8d95e2cd6265784b58e95e3b162a5784258c95e123622578bee8f15e17ba2c578ace8d15e133a35e6922bc5d9470af1fdd142bcf25c60af3e97102bc5f747f2f0bdd17cbc2a746f2f159d13cbc2674772f35e715cbc762c672f166b11cbc766c7b2f1f9b16cbcb59c6b2f1ebd12cbc310c732f17b514cbc2c0c632f1ed310cbc2b142e253e9784008ba5e3fba36978b0d89a5e12363a978ec58aa5e109632978ac588a5e12d637669e4bc2004592f1fdd1a4bc5c04492f173d190b4e25e2b122897988b8c25e2fba20978b0d8fc5e12362f178a8d8dc5e3b16271784258ec5e18962b178be58cc5e18d6231784b58f45e3e962d178bda8d45e146a25178bae8e45e3c1a29179d1d82d22622f159d108bc26747c2f35e7170bc762c6c2f1d4b130bc59ac742f31e7150bc7dd43f6932178ac48885e2fa63c179a738b05e2b3a341784ce8905e59ce38179af38a05e3b1630178ea58805e2cd63fe78b0d8bf9e63ce37e791f689f9e3eea3be78eda8af9e146a33e7853588f9e2f163de78fe58b79e14b632689af3c56244bcf17d31cf3c5f2c53cf0c5b19344c79e2b1221e78bb28fb9e2e622ee78a988db9e3df226e784d48eb9e16922ae79ea28cb9e3f9622e785ae8f39e2f1633ea9673cf82c17b9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66410f7b535063a9675418fa5955063b1665418625915062f9679418a8d9650643aa0bdcb4a0c21848c814941846a877d2e28314e13d20545062f3a3f4cb0a0c9c6c1271414185bd9f9062ef65e418bad9b90611b64e418e7d9d9062bf65641859c82ee2cc8314e12320c3134f4833a4f3c20569062d466a4184a68778a948315893920c5d94a48317313120c54c484831ef91e275f1063fba5c418be99b1062f864c418411873d2e8831fdd2a20c5f4cc88308130ba65110613da2decbc20c2004b08315893420c5d9490831fdd3820c7ffca08320df3020c83fc80831db53fc0c240cbf03708137c0c28049f036a813bc0dc604af031d4b33c0c5d2c8f031f4b3dc0c762cb703084b35c0c312c970309c539c0c5b14a7030c6b31c0c316c87031dcb3ec0c2a6cbb03151b36c0c250c9b0317dd3ac0c2f74ab030a3d32c0c58f48b0330953cc0c28d4b3030cad34c0c75749303398f0b845c606100251818ac4986062eca41818b729fa0616625e818b989ba063e824e818ac89da06169256818b5499a0613522f2aa340c5d74f5031d5d051a56a06c8021588b540c5d94950317cb3940c7f2ca5031d8b3140c5e2c85031d4b3e40c272cb903161b3640c29ac99030bdd3a40c5b94a90308013240c2cc4890317313c40c7834b1031f413440c28d491030cad0b845c2069a0250818400982062eca40818fee9fc063ffe5f01b3009bc062fba4f018b0d9dc06123657018a8d99c063b16470184259ec0618965b018ac59ac0615364b018fa59cc066b2a53018b7298c06138a430185989f40612865d0185909b406127a1e80a680c2004ea0317652a80c7f74ca031fff2280c5f2cf203082b2c80de804d2031d8b2480c212ce2031ef92880c752cc2030c9b2080c7e2cfc030b312f00c2c84dc031e812700c2714ec0316c52b00c24f4128566018bb2918062d8a7800bd00c2004b40315893500c5d94940317cb3900c7f2ca4031d8b3100c5e2c84031d4b3e00c586cb803154b3600c2f74980316e53a00c2cc4a8030b213200c26a488031e0d0ae85e006100258018ac49a0062eca48018fee9c0063ffe50018b7298006138a400186628fffe4ace2fff997f8dffe109627ff85658effe3b962bff854d8cffe128623ff851e8f7fe2c7a2dff849e8d7fe3d0225ff8b908e7fe164229ff8b848c7fe166221ff86148fbfe3a962eff8fa58dbfe2ae226ff8ec58ebfe18962aff946f8d8aa65ff174b117fc246c79c93cff8ec48b3fe2f9234ff8fe88b4fa49ff0c011c7fc770451ff0911187fcae543a8120ff8bb28fdfe3fba2f7f8bbe8ddfe2d6a277f9e1f8edfe5cfe2b7f862a8cdfe62fe237f8b0d8f5fe3b162d7f8ac58d5fe2dca257f85988e5fe2e62297f8fc88dafa62ff176510bfc5f747cff1f7510eb4b9fe1002367f8ac4899fe2eca3a7f999f8a9fe13f2327f92b3889fe16623c7f8b988b1fe2f22347f9b5f891fe2fba387f85ee8a1fe49ca307f919a881fe13523fbf8be58befe3f9637bf841589efe3b163bbf8bc58aefe109633bf84e588efe3f563dbf8f658b6fe12aa35bf84e2896fe2d8a39bf8b4e8a6fe2d9a31bf9caa886fe4caa3ebf8b848bafe2a4238aa9b5fc20044d7f15891d5fc5d94557f1fdd195fc7ffc457f161b1e5fc246c597f1d8b1a5fc212c497f17cb1c5fc2a6c517f0b49185fcd654417f14d11f9fc7a045e7f173d1b9fc27141285273f8bee8ecfe51be0bdc959fc5b342fb9333f840088cfe2eca3d3f84608875a5a7f1d891a9fc7d944a7f083d1c9fc2d6c527f16bb189fc77ec427f17c71f1fc5f245c7f2dd51b1fc25f44c7f09651d1fc598c15f12a3f85bd8c8fe13f6223f994d828e2787f0801161fc5624687f1765121fc7f74707f1d4b141fc2d2c607f174b101fc7d2c7fbf1d8b17efc5e2c6fbf084b13efc312c77bf09c515efc5d1467bf16c511efc5b2c7bbf17cb16efc21ac6bbf1dcb12efc546c73bf395514efc5f7463bf0bdd10efc54f47dbf1d3d176fc5cf46dbf1e03136fca37c75bf2c57156fc255465bf208f116fc280479bf1709166fc7aa469bf0bf1126fc2d2471bf1d9d1cb14a37e3d3a30df8b4e8d79a41bf08011fafc56245ebf17651bafc5ed44ebf1fb51dafcbfbc56bf385f19afcca7c46bf0a551eafc79545abf361f1aafc752c4abf0b4b1cafc5d2c52bf1f4b18afc762c42bf178b1f2fc212c5cbf0c4b1b2fc33144cbf158b1d2fc332c54bf1dcb192fc546c44bf1e811e2fc5f7458bf17211a2fc5c2448bf0c290ab84e17e2eca285f8fca8c17e18aa205f9bcf8fe7e2dca3a1e97cfc7dd42fb9379f840089e7e2eca3b9f8ea58ae7e1696339f8ba588e7e3e963d9f8ec58b67e2f16359f84258967e1896399f86628a67e2b16319f86658867e3b963e9f8a8d8ba7e3d02369f8bee89a7e2e423a9f8ace8aa7e2ae21708994fc2004453f17651e4fcc87c593f361f1a4fc752c493f174b1c4fc7d2c513f1d8b184fc212c413f0c4b1f8fc5b945e3f17451b8fc562c4e3f16cb1d8fc772c563f151b198fc2f74463f251f1e8fc7a045a3f35af1a8fc5c842e11251f84008e47e2b12291f85008c47e1582211f8b848f87e3d522e1f865682fc26c3f1765130fc27e4743f0801150fc959c403d321f84008887e2eca3c1f8be58b07e1056341f8ec58907e1096381f8ea58a07e3f16301f8b728807e16623fef9fa785cc25fdf08011bf7c56244fdf17651df7c7f7457df17d319f7c27a447df15e91ef7c77a45bdf164f1af7c5d3c4bdf09011cf7c5c0453df093d18f7c5cf443df25cf1f77c5b945ddf14e51b77c73944ddf09c51d77c5d1455df0cc51977cd0bc45df256f1e77c5f2c59df1fcb1a77c30ac49df1d8b1c77c5e2c51df164b1877c752c41df1fab1fb7c586c5edf1ecb1bb7c796c4edf0b311db7c255456df17dd19b7c2f7446df16cd1eb7c5a745adf09a91ab7ce2ac1565256f8ac48e5be2fa6296f8fff8c5be5d5e216f85848f9be6b5e2e6f8b0d8d9be3c36266f8a8d8e9be3b162a6f8bc58c9be1896226f86358f1be17d62c6f8bcd8d1be1356) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d910fda5ce4613da5391939898e465bda439198449f646c2420ba6aec8cbc3c3d796d91ab0887f729b2317653ac8c7d94ab23084d32c8c55148b230b453cc8c7b14b32316c534c8c231493231eef38c8c257ca32314f730c8c29bc83231e8b3f48d9244dd215e918fa594482dd237d11289053a463b1276918fb295a462ea666918b0491a462fda7a918ee996a46174e6a918fd392a4618ce72918bad94a4639b6629184ed90a462d767c918f439724615766c91992893246151274918f8a9524616e252c0b248c2db489231f6d3c48c2a7cb12317533448c5824912314f13848c774ca1230ba73048c319c8123175b3f88c276cbe2316bb3788c2aec7d4d4f11859c8efb2ee230a9d04e655c463fba67118ac591c4614967b118ec596c462c966b118b3592c463e367311a18894c463d7a63118f218bd3a86230a4312735f4463fba5d118ea59b4462e964d11a8889d4463b16551184259944610aa45118ac59e4463a36591184b59a4463d7a491185218a63ae223332b1be5544463fba61118ea5904462e967e118ec59784610966e118e8d9384612d676118fda958463c866611852187af28c231fdd3d08c20f4b4231e193508c286494231ebd3908c29bca4230a033108c25f484231f233e08c5a4c18055c118b0c9b0463b220cb8a608c7b441691741185539504639b664118fbd9104612727811860c82ae2b02308a73408c2a9c9023175b3808c736ca02317c73008c7decbfc1401186009ff86dfc21d88aff0c9354a3c16fe197c793f86196277e1845895f8617a267e18be891f867c8a1d40bdf0c3004b7c31d8935f0cbe3c97c3363539f0c32c4a7c308b131f0d0c842f9143e185ad9f78629b65de18bad9b78639b64de184539d7863cce2134aaf0dce84cbc333d922f0c5d6cf3c30a672cf0c84d4d3c30aa724f0c736ce3c31f7b28f0cd664c3c34ca1049c50786114e66e0bf70c3004bdc31d553770c2a649dc37561063a5db86180256e197fe820f2cdc315e32370d72843bc57ae1860096b86107a6ae1845392b86154e72e18bad94b8639b662e185ad90b862f8e7ce18fc3973863cea6ce18b3a933863aaa74e185aa9538612fa64e1859a8750289c315e33c70cb6043bc558e1aab087f4ad1c377612470c778ce1c308a72870c2a9cc1c32de92070c5d6cfec31cdb2fb0c9d3cdec30a6727b0c7e9c98c177619d4895d863e466761865191d86dd8215e2bdb0c20f4b6c315e335b0c778c96c31e831ebd5cd8618025361861098d863ee21704a1b0c2d043a817d618600975866b326d61849c93586113275618bd087502aac317c732b0c209c8ac3175b3cb0c736cb2c308a734b0c2e9c92c31e6738b0c578ca2c31de330b0c2f4c82c31dd33f30c7dcc52215e6186009b9862f8e4e6184139d98659323518ab30c3004ccc344612330c5d6cf4c316bb2d30c299cd4c332512530d3184e4c308672930c319cc4c32c192130c5b6cf8c309db2e30c211cd8c30abb11f453186107a74618fe99518617a66461bfd08774a88c3083d3c30c2e1cb0c30ba73430c79d490c316753830c2f4ca0c31dd33030c5ff480c31d8304be5fe862d265fa186498efc2df43334d0f5c53e86100277a1863097682af430c0133d0c2dec8f430b873dd0c78e4b7431e7535d0c59d4974317a11a5a5ce8616b653a18f6d98e862eb643a184ed9f686144e33d8aed0c55843d016da18fe9936863dba75a1a250956862bc665a18ef1916866f9679a185d3966862f4e69a18bad9268611b671a18be39468614ce61a1866390686178e7ea1909a97a8668566ea1849693a8639e6165cbb50c7d94ad43080f3350c30948d4330531e815ea8689425aa18af19aa866f964aa185d39ca862eb652a18be398a8614ce3440a150c248cee417ca18e6d8d0cab9430ca33650c7c8cdd814ca186009d286107a54a1844c99286193229d4a250cea44f14332ad2c50cb7a44e9d68a18f0187af291431cd11ff65c286107a50a18533982863cce40a18bad9fc8639b65f2184539bc86104e4f2197888778aee4308012b90c5624ce430b112390c7c443d717b2184b1823e2b6431ebd3590c2acc9643171b3990c212c2cb55321865185bcac6430a4d0e9f50c8614a27d218ee887502ba431f8d3690c7e547d514d2185339d4863cce55218bad9948639b645218b9d9e48629b659219de39a486644226c0a490c3134e181712184b3884d2a243084d113a584862eb6412185338ec52fc430a9d2f10c7e342fb96e2186268959a9c431cfb3b10c77ec70b556218fb887502cc4309cd2310c2f34f4431e9d04b856886611e161ab510c5624944317653910c2e2ca4431f8b3110c5e2c8443084b3e10c5eacb843082b3610c2d24984316d13a10c21943af154219ba7820f2c84324f9051f510862b9e7821861796086179e682185bb92086189a70219f729e102a04315893010c5d94804317cb3fe0c2eacbf830b4937e0c21949f8316d10abc5df063b1257c18f6e99f063bea47c18bfa9ef063e520a5cade0c5624d78317d325e0c2494157173c18ab1853e2a7830a6331e0c2d4c3f0543c18f32831cafb832a3b2ee0c9c3c165d6dc18b948936a9b830aa13ae0c328460c155c1926a8a9d2cb83083d22e0c7ee4f38308792ce0c2ce4d38316991140527062aa20ca8b8e0c7f4ca383155130e0c3174838346c106395fb0615e21d40af60cefa45e316ec1841e93b063fa676c18f3195b0614c629dab360c2e842b1946c19d6d9eb06c5825ac1846d9ab0615f64ac18afd8963ae5831f610f4054b062cca17c8b160c7d9485831fd33e60c5a1cb9830ca73660c7c5499831e0b0b715d3063d4e54c184ed854eac9830aa10a885130629c278c19d278837ab1830b9d0bee5a306149a48c1853187b8ae1833ee52860c5ed4c1833a1f0fda503063fe20a44bfa0c2decbe8309fb37a0c229c9e8309393ba0c2ee4ae832a3f33a0cdf1c8e830b393da0c536cb6831cdb0b7d5ad063fa64b4185ad9cd0629b653418bad98d0639b6434184539f5063cce5d419b8085b8ada83) (ReplayFast.packedGroup 6 0x17653344c7f748d1317d33d44c7ed4b51317b53544c20d495131f213944c5764a51309e53144c5bf485130bdd3e44c5f74b9131ebd3644c5c6c99133aa73a44c212ca91309553244c596c74d1448984009e2263fba58898be59a226105648898ec59c226109650898f95982262cd640898fc59fc262e365f098f409bc26db224f098fda9dc262f6a5709841a99c263e4274b0a384c90d4f6136b090bee56c263caa1fb4b584c90d49613309505ee5cc263fba5309b6c897642c6131ebd2184c79543d017d09bf04974262b166d098fc5934263b1675098425954263a9665098b0d914262cb67909b88496426dc426909b8b8890d2921329c70b715c4262b1251098be9984263c3a4109848e82772fc1308012f04c5d94dc136a092704de824ec1364092b04c7a04cc136af12304c7b142efd7a098bb2968263d8a16feb504c2b4c941356f13904d9024a41342093104d50242e61420985a59f0262f165c0984759b026c6424c0985c89d02618aa7c40aa04c2e44c6416409b7f891026d4e27809b6c8960263a3668098b8d920263b1670098425940262c3660098415900262cb67ff1921a97fc665fe17dcb7f8c20049fe315893bf8c5f4cafe35df133f8c78748fe3091d3df8c2774b7e3091b35f8c546c97e3084b39f8c312ca7e3096b31f8c7d2c87e31fb53ef8c23042e615df184009b7c62eca4df18fee9d7c613ca55f1a490997c67dca45f18ea59e7c62e9659f1a8889a7c62f6a49f18ec59c7c6109651f18f2a987c62d8241f18e8d9fbc611565ef18f5e9bbc63e0615d8a778c752cede3312b26a055bc6100266f18f4091bc685e27af184cf96bc6173e6af1b0b892bc689a272f18ec594bc63a3662f1862d9eac285e31fdd3e78c5f4cb9e35c713678da9c499e361713a78c5f0ca9e308233278c308c89e371713c78c752cb1e30b4b3478c5d2c91e31f4b3878c762ca1e3178b3078c212c81e30c4b3fb8c792cbee317cb37b8c26ac9ee308eb3bb8c25acaee3151b33b8d2dc48ee316b53db8c2934b6e31d3f35b8c2144f8814b718eda9cdc6149a53718ac498dc63a7e4371b4b89f5c616925d718a689b5c62b124d71908a9d5c62fba557185ee995c63eea45718f549e5c6114259718f6c85ae2d2e31f9124b8c567415e971718526945c6a2421d3eb0b8c562482e36d913f38c746cbce3171b3738cd6ec9ce31d8b3b38c212cace31d4b3338c586c8ce3165b3d38c5cc4b4e3243513275a9c62b124a718be99c9c63c3a5271848e989c63f7e427184ee9f1c6b4426d90ae38c2004d8e315892638c5f4ce8e344d12a38c762cc8e30bab2238c746cf0e30c5b2c38c2934d0e357b12438deac4e0e31e1d2838c2474c0e3093f2038c2774ff63091b2fd8c9134df63084b27d8c2c84ef63096b0bda55ec6100267b18bb291ec63fba7bb18be996ec62f866bb18fe192ec6184673b18f9994ec610ae63b18edb90ec618fe7db18e9f976c6cd626db18fda936c62f6a75b18fca956c6164265b18f90916c63d7e79b184bc966c613da69b18ed7926c62ac671b18aa2946c6168a61b18b62906c65bda7eb1939897ac6183e6eb185fb93ac6725a76b18b7195ac678a623c6b358c5d948d6309e51f725eac610025ab18fee9aac6486a4ab1a4909cac67dca52b18ba598ac6a22242b18bda9f2c610965cb18f909b2c6106a4cb184559d2c63d7a54b18b7e85762c96315892258c5d94f1631f652c58c5f4cd1631d492458c2894e16316252858c7894c16309252058c545cfe6308372f98c28dcde63088f2798c747cee631e9f2b98c567cce631d9f2398c317cf6630a5f2d98c5e24d6630c492598c58cce66315332998dae44c6630b752198c5514fa6309e52e98c2d14da631ec52698c5b14ea6308c52a98c7bbcca63095f2298c53dcf2630a6f2c98c7a2cd26364912498c2934e2630c4d2898d0344c26370d12098d9f44fc630a9f2f18d30c4dc636d912718c746cec631d8b2b18c7aaccc63169b2f28518c63eca7a318574968c6778e6a31a690928c66bee7231909a948c62f8e62318413908c62eb67c318e6d970c63c766c3184dd9ef82986308013a18d60c4a8631e813218c5954886351113c18c76442e61583184009a0c614024831a9289c0c689a250318457980c63b164031860d9ff463a365fd1844d9bf4613364fd1a1e89df463c3257d1852a91f42cfa30c1d302851f4610027bd18fda96f46a2226bd18eb592f46166273d18b2594f463a4263d186558576287a31fdd3ee8c7ffcbba31ebd36e8c20d49ba308593ae8c5ed4aba31e6b32e8c25ac8ba31d6b3ce8c5e2cb3a3084b34e8c592c93a30ccb38e8c77aca3a3081b30e8c2e6c83a3174b3f68c246cbda30cab3768cd1d49da31d133b68c5f74ada30bdd3368c57648da308633d68c2e74b5a308dd3568c306495a315633968c220ca5a315e33168c7cb485a308a73e68c329cb9a366213668c5d6c99a308db3a68c5e54a9a317c73268c589c8c2144d184009e3463a9658d18b359a346166248d1859085ed2e1a31f652868c2fe4c1a366510457503463fba7f518ac597d4617166f51852593d463b1677518bc595d462c9667518b3591d463fd67b518b0d96d4614366b518f8d92d462fba735185ee94d46db22635185ce90d463f6a7d518bda9754614aa6d518f5e935462faa248ebaa8c2874aaa37e5132a8ca3d48aa30b5b3ca8c536cb2a31edb34a8c5d6c92a31cdb38a8c276ca2a30ba730a8c799c82a30a2726305f946bcc25660af28c7f74dca31fff2728c2764eca35bc12b28c75f416456651840091946a4a27a518f4096946b8226a518ec892946135672519f1085cc2a4a317993128c734484a30b313e28cb0ac2cf15c5184009b146db224c5186269d1463a3654518f8d991463b1644518b259e1463a9658518f559a1461496485185989c146b8225b90a828c27b4c0a344a12028d6384ff2315e32fc8dc44442696f91853393e46e14277918bad95e463aa631a4b3c8ca96c170d47918f6d9ee464a0243e0adc8c73443d016b91a6c88227a9723))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67198bf191c663fc67b19840996c6616666b198aab92c6614ee73198b2f94c663afe6319857f90c662c7a7d198e9e9746618666d198f1993466422a7519b81099462aa3317c539c859466100245198bb29e466101e59198aa29a466168a49198f629c466118a51198f0f9846617fe41198e779f866afd25e198b109b86614024e1984009d8667dca5619bff49986691d24619aa0c9e8662fba5a198f0d9a8662a364a198bc59c866189652198435988663bd642198fa59f0667f6a5c198b989b06616624c19a3349d06616425568aa0cc3004c8330c9d220cc7a74f0331dbf2c0cc3074d0332ce5240cc7a4ce03376a1280cc7504c03333fb200cddea4464d7fe9855497fa64e526fe98bf693fa62ea677e98b049c242afd3080133f4c56248fd379e93df4d2da4b7d33ee535f4c959c97d31e8139f4c5954a7d35e6931f4db7a487d34ae93ef4c2d24bbd351690be55b7a63c364de98a8d9d7a62f1655e98625997a63bd645e98fa59f9a2f3d308012cf4c3004d3d31dbf24f4c3074e3d32ce528f4c7a4cc3d314f120f4ccfecfdd30ba72f74c319cddd3175b2774c276cedd325672b74c5aeccdd30abb2374c7a04f5d332512d74c2d04d5d3206d054452ba62b1272e98bee94ba617ba62e98eae90ba62eba7ce984d4973a616626ce98ea5933a6169674e98ec5953a62f1664e98635913a6103678e9851a963a6173a68e98b2a876d291d308013874c5624a1d30b493074c5f2c81d31fcb3fb4cdfd4bed31d8b37b4c5e2c9ed30ad13bb4c2c84aed3152133b4c586c8ed317eb3db4c286cb6d309ad35b4c237417b94b69bf109cda661527828a9b4c200c2da963698e6d87e9a86d30bd53eb4c5d74bad31db536b4caa3c13b94d698fea9d5a617aa08dcaab4c25543b6965698400915a62b16796985f5965a63d0269698af8925a63faa09acb8b4d9f243ec951698ec5985a63a9641698af59f9a6c4d21730af34c5644dcd31e9d2734c79c4ecd317312b34c5734ccd32f2905a5519a62b127a698514969a610521dccb534c5fb494d358e13934d8d24a4d36f91109a589a6100242698b2a9f1a63e820bccae34d6524d8d361a92dd4531a62b1674698fc5951a63b1664698425911a62c3678698b2d961a62fba6869af4482f7290d317dd3834c2f74a0d315893034c5f4c80d3155d3fd4c75746e295fa994d28d53adf530bd327d4c24b4ef5317a72bd4c236c198d67a98ac491ea614527ba98b14826e2b753080135d4d9024975379a939d4da9c4a753710931d4c586c8753091b3ed4c546cbb531d8b36d4c212c9b530c4b3ad4c562cab53096b32d4c7d2c8b5368d10f405e6a6d8920800acd4da124d3536a7124d4dc424e353161b28d4cc23ccf1161a98fb2906a63fba7ea98be997aa617866ea98be193aa63f8676a9841195aa6184666a98f9991aa610ae7aa98edb96aa6173e6aa9863f92aa6e05272a9a15494aa617f262a9ab24876ba855308013e54da0a4b95368a93654c586c99531d8b3a54c562ca95317cb3254c7a04895315893c54c9134b1534d29140d5a2a6100248a98ac49c2a62eca50a9bf14982a6695240a98b7f9fca66ada5f298ed79bca6aa524f29a6949dca6169257298be599ca63f9647298ec59eca62f165b298ea59aca62cd64b298aa59cca677b653298b9898ca62ba2432985909f4a63b6a5d298fba9b4a613ca17dca694da5c4ea531f911890554a62b12652984d4914a613ba7929854e964a62ac669298f5f924a62bc671299aca944a62a8a612985fb904a6183a44a0bf14de824bc5317653714c2cc49c531d4b3b14c2d2cac531d8b3314c5e2c8c5308eb3d14da5c4b45350213514c76bc945315633914c578ca45308a73114c2a9c8453175b3e14c736cb85317c73614c299c98531fa73a14d90a4a85316c505fb590a63eca442986129d522f0531f953b88560a614323b26b414c2e449053312126045c0a63a7e5029a3e492f22c0531563187a500a610027fc98ea597f262cd66fc98b9893f2611821db4bbe4c20f4af9308030f6a59f26184a67d0a3e4c5864f7931d912de4c5cc4d793334d0b5c52f26100273c98fb294f26839263c985fc90f263b5e7dc9b2e4977263d026dc98bcc9372639a275c984bc9572658560b30b2e4c56248b93158b3ce4c7e2cb3931d8b34e4c212c93931d4b38e4c20aca393173130e4cff94166141c98bb29fb26b4125ec984009bb262eca4ec98fb29db26b99256c98f4099b262b1646c98ec59eb263d565ac99aca9ab264ace4ac985fb9cb2615ca52c9861298b26157242c993159f3262fda68e0ae64c7624d99317652664c7d94e99315452a64c5394c9930b452264c5b14f19308c52c64d4944d1930c1f2464c2fdce1931f6f2864c76bcc1930a652064c558cfe9315e32fa4c229cde9316a727a4c5d6cee9316db2ba4c5aecce931cfb23a4c77ecf69309872da4cc944d6931f1525a4c5a94e6931ea529a4c74e465f56349845390d26154e7d498bad9752639b66d498533935263f4e75498bf688ca2aa93158932a4c5cc48a930b313ca4c5644982159498fb29a5263fba49498be99c526c8925149be849852617f24149b5249f9262f865e4984119b9263e664e498ed79d926c64256499295999264a9a46499ab69e9262da25a49862a8bcead4937c492524dc424e493151b2924c2934c4930c4b2124d7a44127d7c49840097126c8126c49b578931263d0274498fc595126fd126e20b224c2f0c8893087f3c24da124b0930a4d059f5a126c3124849b6c89c126cf125049bfc4981262f964049a7c491222ff1349892fc4df624df130c5b27c4c3154ef131d8b2bc4c59ac3f6967898fee91e262c367b89848d96e263b166b89842592e262b16738984b594e26531e63898fda90e2610aa1ebcbec4c2004bb13498936c4c316c9b13165b3ac4c762cab13084b32c4c7cac8b131fab3cc4c59acb3131f8b34c4d3a243d0149898ac49c6262fa65189921a8a29ac313171b20c4cea9cfd13084b13d557a262b126e899d3485f4a9d1308013b44c5624ad13) (ReplayFast.packedGroup 6 0x7a0584dd968163db66804b502c799c940b09673902c736ca40b09db3102c536c840b1dbb34025f0162f8e5c0585339b0167c024804a602c229ce80b1ea72a02c5d6cc80b09db2202c2d6cf00b16bb2c02c54ecd00b25f7200852016107a700584f1940163bc660058641900161986097cbffcc5f1cbff3082737fcc289c9ff3175b3bfcc736caff309db33fcc78ec8ff309bb3dfcc7b6cb7f325f73df05afe6184277c8a5fcc7d94e7f37db90fe954fe619261f04b1fcc5704150943f98ec49f7e63eca5df9841e9b7e6c9724df9b9bc9d7e63b1255f98fb2997e6107a45f98fe99e7e6cdc259f9b8509a7e6114e49f986539c7e6154e51f98bad987e611b641f98e6d9fbe62f8e5ef98eb39bbe63f4e4ef984be9dbe62d2656f984e999be62aa646f986399ebe6134a5af9a35c9abe6a5821f14a57cc7d94e5f3083d297cc328cc5f31f23217cdbb04f9f358f92e7cd66e4d9f3097d267cc7994e9f315532a7cc7f1cc9f33a67227cc236cf1f3176732bc563e63eca68f98fe9923e62a8670f985a9943e6cdc260f98453903e62d4e7f798bad97de62db66f79853393de616ce777984c395de618e667798f3291de6caf21f14bdbcc5aecb6f34f3935bcc5d6c96f3154320f05cde63e86537984be98de6d57243798be39f5e6134a5d798bad9b5e63e2a4d798ab39d5e62cca5579a35c85f22caf31d8922bcc7d94f2f31de52cbcc7a94d2f3150b24bcc5b742f9171798400945e62b16617985d5905e63d027e798bcc825e2bcf316bb373cc76ec9cf3175b3b3cc276cacf308a7333cc559c8cf309673d3cd45044c1d5a798ec49a9e63eca4a7984539c9e6194e52798bad989e611b642798b5d9f1e639f65c798afd9b1e62f924c79859c9d1e62b4a1fb8aa3cc2694a28164798ad2821e288f31ef504c65e1e629e258798fb29a1e63d1648798f499c1e6183a50798a96981e6118e407986639fee6158e5fb98b639bee62eb64fb9846d9dee62db657b984ed99ee62ff647b98f9d9eee62f4e5bb984bd9aee63c0e4bb985449cee62ba653b984cc98ee6190a43b985c282812fb730a8b2edcc222c18e56db98fb2936e63e2a75b98442956e62b0a0a04b2dcc268c8b7315633cdcc55e42fcd59b9841e9a6e63fa649b98f919c6e6194629daa8dcc7624c37316bb20dcc5fecfd7309072f5cc5f24dd730c05206053ae63fa676b9863995ae62f2666b98f298274a8d730ca33d5cc324cb5730c5d0b795aae6dd825420a55ccc944111172b98fe994ae610f662b9853390ae63cd27cb98b6e831cab973083d365cc7f4c9973097d3a5cd5084a9732d5b0413592e6150e44b984c39e2e62eb658b98b6d9a2e62f8e48b98b53934e2e1731d7b285cc541cc173218f0422502e611627f39865897ce617a26f398528875029e7316bb3b9cc26ecae73175b339cc736c8e7308a73d9cc209c9a715b39841e9ace616b64b398f6d9cce62eb6533984ed98ce6114e433985139f4e612fa5d398fa19b4e63e461de2a69cc20f4ea7366e12a9cc7d0c12f965398bad938828a73479123185e4e63eca5939a71c9a4e63d164939a89c9c4e669520bfea89cde824c2731765209cc7b14fc730a3f2f1cc79dcdc731ccf2dd4538e6100276398ac4958e62eca6639a2ac918e615027a398b40968e615626a398b58928e6136272398a73948e6186e6239855b908e6136e7c39843b970e618ee6c398580930e63f1274399aca950e63eae643984f29bf62887317653c1cc5514b0731ec5341cdb5643ced4839bf109c0e6153a50398fca980e64cc21e1aa01cc752cffb3161b2feccbe7c2e616fd9bbec93f6669521e76bbecc5d94afb31f6533ecc7f748fb30c253decd7564b7b308cd35ecc539497b31ce539ecc2d14a7b317d731ecddb6487b31e433eecc2954bbb3511136ecc7ed49bb30b313aecc59acabb31e6b32ecc75ac8bb31d8b3cecc5e2cb3b3164b34ecc2aac93b309ab38ecc77aca3b30cab30ecc2f3483b31e193f6cc7df4bdb30ab9376cc57649db30a790a9c5db66b1b256d985ee99b663cba46d98bf69eb662ea65ad98b049ab663ba64ad985d39cb662eb652d985a398b663d8e42d98fa6879b2f9b31fdd2e6cc5f4cd9b34311266cc5574b64174d98bf6953662ea664d98b04913662ada78d99e5d8774ab1b31fdd346cc586c91b3091b386cc546ca1b31d8b306cc212c81b30c4b3facc252cbeb30bab37acc746c9eb308ab3bacc25acaeb31f4b33acdb6448eb31ebd3dacdcc24b6b3173135acc2cc496b317b539acc5744a6b31f0331acc740c86b31e793eacc7ce42bb15d598f9b9b5662eca4d5985a29d566118a55598beb99566cd321dd6a2acc2004f2b31fdd2cacdd964d2b30c9524acc2a54e2b308df28acc5b7cc2b317df20acc76d4fcb3166b2f2cc762cdcb30c5b272cc90d47dc976598400959662b1266598bb2919663eca7a598fee96966a1326a5984f4929663bd2725984f39496615ae62598647909663f1e7c598427971662c9e6c598f27931662e9e74598fa79516612026459849e91166913278598569961662a8a685984f29216639ca705985a2941662d8a60598462901662e1e7f998abb97e663a1e6f99b34c93e66171e7799a0cc95e662b1e6799aacc91e662c367b998a8d96e663b166b99862592e662f9673998fa594e662e626399859890e662f227d9985a497666eb326d998b689366617f2090ebaccc2934d4d155998fff996662fba459985ee9e6662d3a5999946f9a6663b1649998f559c6662d365199859182ae2c3331fa317db50666fc427e99a94c97a663c366e9992bd93a662f1676999c3395a6617365898b34cc3074b12146998bad9ea6613b65a998b5d9aa6615764a9999289ca662c120a88a94cdf884c5330a9d214cc7e54f9331e1b2e4cc546cd933178b264cc312ce9330ccb2a4cc77acc9331f4b224cc5f34f1333fb504b8562662fa668998b398744a91331765384cc7b14399d5099a78c9826617c640998abf9fc6639fe7c48af8cc7d94de330c2504e953c663fba77198be995c66b8d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173b31f2c2dec87cb0ba73ef2c75ecbbcb1e3936f2c24e49bcb1dd33af2c872cabcb158332f2c7f048bcb09813cf2c896cb3cb1f8519715a796107a49e59c189c79612fa51e58433987962b0641e58b6d9fb9611f61e38af72c2bb4ddcb2115381053b9610a276e59b3395b96a24266e5b2e491b963a967ae585a596b963e966ae58ec592b962f1672e5862594b963c9662e58be590b963a367ce5862d9739613566ce58a8d93396c9ca74e5a4c49539615da1cf6b272c200489cb0c013c72c7f74b1cb36673472c26e491cb0c193872c2464a1cb15193072c24e481cb1e813fb2cd5b4becb1ebd37b2c23ec9ecb16213bb2c2964aecb083533b2c22848ecb16db3db2c7504b6cb09f135b2c32ec96cb08f1112d5cd96107a5365922598d9617a643658ee99f596d4ca5d658be39b5962eb64d6585bd9d596114e55658f1c99596127245658ef19e5962bc659658ac19a5962e3249658b519c59679962300a8b2d3994c2cb166f20b2c7a4cfccb51e12f32cf6ac17a56e658ee79ea829ccb17c73b32d6384accb175b3332c59bc8ccb0ba71d7e5e99618425a658fe0878b2d4cb7b612532c8ed454e9726585ad949963db662658bad9099613b67c65845397196174e6c6585138feb298cb2bd90fe95d196180254658ec49919617624465846b9e1967f9a0bd6ac32c3134b75168658ec4921963fa67065858e941963e3a60658bb7901963d266fa8bfd2c20f4bf4b1fd337d2c288c9f4b0a1f3bd2c2b8caf4b175333d2c2a9c8f4b63690ee95ee964e6215e2add2c7a4cd74b0bd325d2cef34190973a58426894aaa74b151b24c458e963fa643a58ef19f6962bc65da5901d8f602db4b09db0583536962d7675a584dd956963b7665a58bad9169639b679a584ed96696114e69a584139269612ce220eb8d2c536ca34b38fb14fb58696180241a5936887622fd4b1eed195557a963f1a59a8b752c2584e5814ea58470875daed4b15c10ea055a962b1266a58bb291a963ffe7aa58be596a9617566aa584cd92a96169272a58fd19d082a54b08893152c2614110942a58fe99f296914a5ca586399b296194e4ca586519d29611b654a58f23877d2c94b15892252c26a411b978a58f318bf1ab14b0a393452c2414108948a5a27087f4ae14b43e12852c97dcc14b77252052c5d6cfe4b1e3b2f92c229cde4b7be12792c9e6c426977258b5d95c9614ce6725bdf091c96e9822134bd92c570413315b258b5d9ac963d764b2584dd9cc962eb65325846d98c9639b6432584539f4962ece5d2584139b496611a09e2a692cf06413c575258fb29549619465478b292c7d948a4b09a53c92c324c110959258b9d9a496117649258bad9c49639b651258be39849614ce412585539f896bd8a220eaf12c3004dc4b0b712712c2214ec4b17052b12c2224cc4b33a72312c2264f44b1f9d2d12c7504d44b0ca92512c268488f172258fb29489664a262259d33908966ad67c258f52970962b5a6c258ed6930962b1a74258444950963ee24ec4b212c5d6c884b1cdb3c12c2decb04b14db3412cdf1c3c714825af6295782e04b5e052812d3014c04b5ec52012c883cff8b0a672fe2cd23cd4096fc58ec493f163eca77c58f8a95f16148a67c58f528e1028f8b1f653de2c7a2cb78b1ec304e95af163fba4bc58b219cf1618861ebca9e2c242460c163c5841e90f16900a7dc584be97716194e6dc58ffe8b5329b8b1f653ae2cc0ac7ad555c58b2399716c20a1e46a2e2c7624f38b1fd32ce2c242cd38b166905b2527163b1271c58e9487542a38b1edb30e2cf854838b09db3f62c289cbd8b083d3762c2d0c80094ec586009db163b1256c5841399b16144e46c58e6d9eb1613b65ac584dd9ab163db64ac58ea09cb16106217c8a962c3004c58b1d892162c7d94f98b083d2e62c7f4cd98b08a72662c329ce98b16a72a62c5d6cc98b08db2262c5b6cf18b0b5b2c62c776cd18b16bb2462c73ece18b09472862c5f1cc18b0a672062c57ecfe8b09872fa2c7504de8b17c927a2c2ce4ee8b3e012ba2d2d14ce8b0a6323a2c798cf68b097d2da2c31ccd68b1f1916d552d16180273458fb294d163fa66345aaa290d16142a7d458ef2975163b4a6d45863993516e57275458b6e99b02aa8b1d8932a2c7d948a8b083d3ca2c2ee4b28b1f1934a2cb754928b097d38a2c22d4a28b158d30a2c59a4828b17a93f22c31a4bc8b1f153722c7f643f414e4586009d9163b1256458fb2999162ac64645ae229e916114e5a458bad9a91616b64a458b5d9c9163bf652458ea0989162f92424584189f11612b22d7aae22c7b8cd88b0b43162753116ff0a7445be0295116900a644584f1911163bc678458bad96116104e68458ab1921161986704584fd9411639b66045b760901162df64f10bfc2c3004bf0b1f6537c2c20f49f0b1fd33bc2c229caf0b0ca733c2c5d6c8f0b08db3dc2c2d6cb70b16bb35c2c73ec970b1dfb39c2c251ca70b17c731c2c299c870b0b673ec2c5eecbb0b15fb36c2c761c9b0b1e473ac2c759cab0b750532c2d9c148b0b44853cc2c558cb30b4a8534c2c21e4930b171938c2c7c64a30b2dd530c2c7504830b097d3f42cf3fcbd0b0af93742c2d0c9d0b0be53b42c5594ad0b71c13342c31cc8d0b080d3d42c5bccb50b49c13542c28b43da94a858ec49ca163eca52858fe998a163bca42858ad29f2163b4a5c858be49b21618e64c85b95c9d2162dba54858a859921618da158ca242c3004f10b083d2c42c7f4cd10b0b392442d69e4e10b3bed2842c5ee4c10b0c732042c5c64fe0b1f192f82c798cde0b16dd2782c7504ee0b097d2b82c22d42b196705860091c16e60a7b05859c96c16b4f26b058bdc92c161062381ab982c3004a60b1d893182c7d94860b0c313e82c28c4ba0b1d413682c5f249a0b1719323c5d416180255058fb2994163fca4505850a9e4163f725905843c9a416167249058b8c9c4165baa51058ab18f93ac20b175b2082c236cfc0b0ca73e02578162f8e6e05841393816144e76058bad9581639b6660584ed918163c76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a35337ac5d6c8deb1dfb1c935ebd63c9a7024ad7ac2934d5eb4c45257ac5544e5eb0951272254bd62a9a62f5bffc9c29285eb17653e7ac779cb9eb6575367ac7db499eb54f53a7ac57e4c1e954f5854e993d63f2a44f58a7a9e3d63ed658f584759a3d63b1648f58bc59c3d63a3650f58f3592e42c1eb7ab5207ac90d4feeb47750a9857dd63f6a6f75852a9cc229eeb17d33bbac5f74aeeb0bdd33bac5a747f5147758bb29edd63ffe5b7585a59add63e964b75a8889cdd62f165375862598dd614aa437584d59f5d63d365d758a8d9b5d62fba4d758b4e9d5d6164655758e729dc82caeb169722bac27b4f2eb17652cbac20f4d2eb4ab524bac7d0ce2eb154328bac25f4c2eb17c720bac209cfceb175b2f3ac736cdceb08c7273ac229ceceb0ba72b3ac799ccceb63b5233ac57e4f4eb7ab52d3ac90d4d4eb0c0d253ada1d4e4eb1765293ac74c4c4eb1f4b213ad4444f8eb16c52e3ac2314d8eb0c4b263ac5e54e8eb1ce72a3ac205cc8eb151b223ac7a4cf0eb14f12c3adc7542fb968758be9921d63fa670758bb6941d63a6260758ea5901d63e967fb58ec597ed618966fb5860d93ed62a3677b5adda95ed618e667b58f7991ed615667bb5846e8d442b76b176535dac224c976b15d339dac5d4ca76b0b45050b58ed6192e43b585269f6d6564e5db58e989b6d63a964db585a59d6d63b1655b58bc5996d6175645b5862d9e6d6135659b5bf5a9a6d6134649b5b7609c6d62ac651b59275986d6112641b58ba98574afd6b17652f5ac5f4cdd6b09e3275ad72e4ed6b09232b5ac7bcccd6b0ab3235ac2a94ee417ab5862d96ad63b166ab58ea5854c2956b51d5395acb394a56b0a4d315ac5d94856b0c973e5acd654b96b1ce7365accf4c996b15f93a5ac74c4a96b1d4b325ac2d2c896b1d8b3c5ac5e2cb16b0bab345ac746c916b0c5b385ac23aca16b1765305ac7f74816b17d33f9aca8ccbe6b2ded379acc2249e6b0ba73b9ac5d6cae6b1dfb339ad34d48e6b16e33d9ac248cb66b3927359ac2bd4966b1cf5399ac5f9ca66b099d319ac2154866b0ab33e9ac7af4ba6b0c65369ac768c2af14d3584d19d4d6111a55358ab1994d63e1a4535ba6c893aaf26b25f72c9ad24d4d26b17632d1a524d6180271359ec8944d6655a61359f09904d62dc67e3585d3978d6d3ca6e358bad938d614ce76359dd5958d6153266359e65875028c6b15cf3d1ac2b8429ed5a3586009a8d6107a4a358fe99c8d6dfaa5235acea988d62eb642358be39f0d67c265c358bd39b0d610ce4c35846d9d0d62db654358f3d990d6198e44358b939e0d611f65835849c9a0d6a3c2483585fe9c0d63d4650358acc980d6112640358e799ff563f825fd58610874b2dfab0c0127eac7f4cefab244b2beac2a8ccfab1dd323eacf84cf7ab17c72deac7f1cd7ab082725eac5d6ce7ab08db29eac736cc7ab0b7b21eacdeccfbab15472eeac291cdbab1e6726eac78e4ebab17a12aeac5684cbab1d7522eac31ccf3ab0c0b0ec656756174e69d5abca9275611260bd2b8eac32743a5951d5b93298756faaa41d5b56a9fb562eca5ed595199bb563bc64ed58af19db56deaa56d58bad99b56174e46d585e99eb563d265ad5846285dbad5ab1d89256ac7f4ce5ab7aa1296ac5494c5ab0b25161650b562eca7cd5842897356a2426cd58ea593356169674d58ec5953562f1664d585d591356135678d58a729635639ca68d59b3392356137270d58b0c943562db260d59ab6875e281ab1d0919e95fd5667a65f559559897f2deab083d27aac7b1ceeab17c72baacc224ceab17a723aac236cf6ab0cc72daad4d54d6ab083d25aac57f4e6ab1dfd1df954d5612fa63558f4190d5613063a2cbeaac7624baab176536aac7f4c9aab6b953aaac5874aaab0b1d32aac22748aab15973caac2adcb2ab1e9f34aac537c92ab09b338aac28bca2ab176930aad395482ab08613f2adcd94bcab2a33372ad8954bf294e55ad2a9d956e6ca56559be3999563bee465585769e956422a6940ad2ac5d94d4ab09f9252ad4154e4ab6255292ac3134f729625586009095654667c558ef1971562bc66c558f9193156d3ca74558be3951562eb6645585bd911562c8e785585d3961561272685590e5921562f8270558a6a82fd2a0ab153f302ac213480ab7b953fcaca8ccbf2b1de337cad5e549f2b175b3bcac5f1c7ae55795841e99e5616f6479585938f9caf72b37c72dcad7b943bed6b95ae8a92e5610c27395b73294e566f8e6395972290e56952a7d958ac4976562eca6d958be993656fd2a7595ad8a95656144a65958b1291656124a7995b0289665689426995844f926563bc6719584fc9465610a26195a8909065612466fa0bf4ac2004bd2b1589374ac5ac49d2b1eb13b4ac30dcad2b1f57334ad81448d2b0aed3d4ac2cdcb52b1709354ac9654a2414a9584009ca562b1252958bb298a561102429585889f2562e225c958f889b25611224c95848b9d2562c025495b028992568942449586269e256192e58958ef19a2562a62489584fc9c2561246509585a5982562f1640958a959fc5613565f1584759bc56ee424f158b5c9dc56114a57159df587462ce2b09f9238ac2794e0417b15854d8250ab62b7aa1358ac5c7c962b099f398ac73dca62b0c4d318ac2bb4862b21153d205f45613a22afcae8adea84da2b0801268ac5d94ea2b0a252a8ac245cca2b0c37228ac323cf22b171f2c8ac267cd22b0b9f248ac597ce22b1dcf288ac5da4c22b5165208ac3134fc2b73652f0ac2294dc2b09f9270aca8ccec2b1de32b0ac578ccc2b0923230ac268cf42b5fe52d0ac2d84d42b1661250ac7a04e42b158b290ac7e2cc42b1d8b210ac212cf82b1eab2e0ac5aacd82b5815260ac2dece82b08fb2a0ac5d6cc82b16db220ac5f1cf02b08671c18560563c726815849c920563b327015860c9405613726015855c900562f227fe5b510854e2bfcb0c0137f2c20f49fcb4ee53bf2c327cafcb1f2333f2d7b948fcb1cf73df2da794b7cb17c735f2c7f1c97cb175b39f2c236ca7cb) (ReplayFast.packedGroup 6 0x58ed84b29a3b618e648ed8be49c3b6112650ed85518ac32c1db1d892076c7d94fedb1fd32fb6c7c54dedb15a527b6c7694eedb17c92bb6cc2ec18e5676d9b7591db615e21d2cbdb6c7624b6db1f6535b6c7f4c96db1f1539b6c7a94a6db09a5194758db62eca436d86069f5b6d91a5d6da1369b5b613ee4d6d8abb9d5b615ee556d8f7b995b616ee456d95199e5b66112596d85d39a5b62eb6496d8afc9c5b614ce516da126985b62dc6416d84919f9b610a25e6da8909b9b6490e4e6d99069d9b63a96566d85a5999b69c5a466db2e49e9b63b165a6d8bc59a9b617564a6d85b59c9b63a36526d8475989b62aea46cca136c5d94f8db32512e36d8d24d8db6d2d2636d4754e8db30892a36c8e14c8db33d32236c2e9cf0db17a72c36c7e9cd0db175b2436c236ce0db1cdb2836c5fecc0db0a672036c281cff5b1e872fd6d8734df5b25cb27d6db6b4ef5b7bad2bd6dceb4cf5b160f23d6c23143a1d7bad840096eb63fba6bad864a92eb62d2a3748b9d6d8eb4a75b5dad0fe758eb62eca43adaed69f6b6118a156eaed6decb4f3596dad8fb2936b63d2675ad99ed956b629e265adb34c916b63bca34eabcd6c5d94b35b1fdd34d6c5f4c935b0b3138d6c752ca35b0b4b30d6c5d2c835b1d8b3f56c5e2cbd5b084b3756c562c9d5b0bab3b56c2dacad5b1d1b3356c316c8d5b08eb3d56c22acb55b15753556d22b4955b16cf3956c2144a55b46cd3156c248c855b1d233e56c548cb95b16e33656c2acc995b1ebd3a56c268ca95b1f0d3256c2234895b0c653c56c75e4b15b74d93456c3164139d48ad8bb29c2b63fba50adb6c8982b6d65a40ad84289fcb68d9a5f2d8a729bcb639ca4f2d8a919dcb6cca2572d8f5e99cb61172472d8fcc85762f65b4e2d2d96c5b3cd65b17652596c921ce65b09232996c5b8cc65b1f0d2196c2234fa5b74d92e96c2d143e5d6d2d8baf934b6105e752d85c7954b63c7e652d8bb2914b62bf2792da896964b63bc6692d8af1924b61246712d84d190b52a25b57cd3096dc8b4825b23293f16cfb24bc5b61cd3716c7abc9c5b73a53b16c752cac5b0b4b3316c762c8c5b178b3d16c5f2cb45b0b6b3516c23ac945b15753cc65c8b61802522d841e988b614ce422d8b339f0b63cce5c2d8bad9b0b611b64c2d8e6d9d0b62e76542d85d3990b6138e442d8ba39e0b66ad6582d85e99a0b63ba6482d8fa69c0b63aa6502d84be980b62bfa402d8b719ff362ac65fcd9c549bf363d5e4fcd85509df3686c2356cabe6c5d94cf9b0b3123e6c752cf79b0b4b2de6c762cd79b178b25e6c562ce79b0bab29e6c2dacc79b1d1b21e6c316cfb9b08eb2ee6c55d4db9b59cd26e6c299ceb9b175b2ae6c2e9ccb9b1dd322e6c5d4cf39b0b450bf756736465269cd9f649273610a271cda0e6947363d5e61cd8ab192422839b46cd3f66c248cbd9b16e33766c268c9d9b1f0d3b66c2234ad9b25813366dd3642fdd46cd857a9eb365e9a6e4cad66c2d6cd59b14db2566c5d6ce59b1cdb2966c2e9cc59b1e67119450b363d867ccd860697336d91a6ccd907493336b19a74cd8413953365bda64cd8e6d9133613ee78cd84dd96a32b19b38ad3466dc334919b50cd04fb5c33664a24a8ca866c5624c19b17652066ca8ccfe9b30892fa6df234de9b0ba727a6c55dcee9b0af72ba6c7bdcce9b175b23a6c77ecf69b0a672da6d0934d69b16e325a6c248ce69b5a3529a6c949cc69b177721a6c7be4fa9b73a52ea6c752cda9b0b4b26a6c762cea9b178b2aa6c562cca9b17cb22a6c2eacf29b0b6b2ca6c746cd29b0c5b24a6c23ace29b157528a6de634c29b697120a6c2d24fc9b08652f26c2144dc9b08012726c7f74ec9b17d32b26c73d4cc9b0af52326c3154f49b08552d26c2674d49b1e812526c7af4e49b0ab32926c2964c49b1da30ebc509362eca7c4d8fee97136107a6c4d8be9931363fa6744d84d1951363cc6644d8ab19113614c6784d8639961362eee684d84be9213614e6704d8f7c94136e74a604d8abe901363a967f8d85a597e362e966f8d8ec593e362f16778d842595e362b16678d8be591e3617567b8d85b596e363a366b8d844d92e3618b6738d847594e3612d6638d8aba90e363d7a7d8d85599763618ca6d8dbcc6936363af2758d8a81956363e06658d8b819163642ba0bb4bcc6c5624b31b356d34c6c5b44931b0c5538c6c2e44a31b0b4930c6c567429e9418d86009fa36107a5e8d8f1c9ba3612724e8d8aac9da3612b22c34ab46d4bd4f269668d85e991a363ba67a8d85c188dd2b51b32513546cdf1c56054a8d9be39ca366ad6528d9f6498a362e76428d9c149d522f91b37c72e46cc9445ba56c8d852693236cdc2748da8ea95236b1c2648db1a4827da891b08013c46c5624b11b08813446c3204911b1d113846c2c44a11b17113046c7c44811b08913f86c5524be1b17173786c5e5c9e1b1d013b86c2e24ae1b08493386d0bd48e1b1ec33d86d7434b61b0b6d3586c7db4961b0aed3986c5a5ca61b1ce73186cb394861b2ded3e86cdf1c72595d0d8fee9b4362fa64d0d92e59d436f7ea550d864b994362a62450d8ea59e4361696590d8ba59a4363e96490d8ec59c4362f16510d8425984361896410d8b659f83618d65e0d862d9b83613564e0d840d9d8363b96560d84b5998362a36460d921a9e8362fba5a0d85ee9a836881a4a0da7ba9c8362d3a520d855998836149a420d8aae9f036d4d25c0d8e739b036472a4c0d8b669d0363b6a540d8fda9903612060a34a206c5f4cf01b0b9d2c06c55ccd01b09733b90520362d46700d8600940363b12600d852690036f6f27ff5b37097fd6b5ea6ff5a62293fd68f2277f58aa895fd612a267f58be491fd6496a52c4bdfac5f4cb7eb0b7535fac54c497eb1d4b39fac7d2ca7eb1d8b31fac312c87eb0bab3efac316cbbeb151b36fac90d49beb7e213afac5f74abeb0bdd32fac5a5c8beb099d3cfac2accb3eb1df334fac57cc93eb157938fac27b4a3eb273130fac5f9c83eb2ce53f7acb7b4bdeb1563377acc2249deb16e33b7ac2e9cadeb)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdb2ebec5cecdafb0c0726bec2a1ceafb0ba72abec541ccafb1e6722bec201cf2fb767d2cbedbef4d2fb0a1524bec2ba4e2fb151128bec948cc2fb1e9320bec53c4fcfb08852f3ecd16c14096e7d8ba9939f62c120a44bb3ec7d94acfb1de5333ec7f948cfb525d3d3ed3274a3395a7d8bb29a9f63eca4a7d96f69c9f66112527d99e9989f6470a427d85d39f1f63f4e5c7d84339b1f62eb64c7d8e6d9d1f62db6547d8bfd991f6120e447d8f439e1f63fb6587d8a889a1f615d2487db7de9c1f63bca507d9291981f629e2407d9fe69fef615125fbd84c282812df7b176527dec7d94ef7b1f152bded1ef4cf7b0b450b0b51ef62ea67bbd8b0496ef6148a6bbd854492ef62a0a0c04b9dec2f9ca77b1ec331decb7b4877b30893edeccf4cbb7b634936dec8e149b7b0ba73adec5e9cab7b175b32dec236c8b7b17fb3cdec241cb37b1ec734dec789c937b0a6738dec2d9ca37b0a0730dec759c837b773d3f5ed3af4c5795ebd86399baf612a678a4a75ec7d94ed7b17532b5ec5824cd7b0a45235ed7ea4f57b0c052d5ec7764d57b1e93255ec53c4e57b0a85295ec2854151162bd8bb290af63eca7cbd841e972f63fa66cbd8b0b932f6140a74bd8ea2952f6182e64bd8a78912f67f9a78bdadd2962f6ca4a68bd850a922f63bb270bd864c942f618e660bd8544902f612fa7f3d84a997cf618c66f3d9eda93cf610da1f82bb9ec5d94ae7b1f65339ec77948e7b1fe53d9ed24f4b67b1f65359ec20f4967b1fd3399ec5d4ca67b1609319ec7994867b0a893e9ec31ccba7b14f1369ec224c9a7b0c053a9ec5914aa7b0b59329ec25f48a7b17233c9ec5b8cb27b16f3349ec7f344951493d8b0b9c4f6140a513d9fe688d4ac27b2815041e504f6eeba7e3d8afb978f6157e6e3dbb1e938f6f47a0c2ebb1ec7b0cac7b2ded331ecb3948c7b38ad3e465e8f62eca5a3d8fb29a8f615b24a3da21e9c8f6118a523d85a2988f616de423d8ff79f0f63d265c3d8ba99b0f62c124c3dacee9d0f62ba6543d8ff2990f62cca64dca21ec20f4f07b5ddd2c1ec7d0cd07b1543241ec25f4e07b17c7281ec7f1cc07b0827201ec289cffbb3d652feec5d6cdfbb08db27eec736cefbb09db2beec5ceccfbb0bbb23eec2a1cf7bb15672deec75ecd7bb0bfb25eec5d9ce7bb09bb29eec5becc7bb1e6721eec7b6cfbbb3251324e577765bda6ddd98449377667a675ddb1a495776174e65dd8bad9177614ce79ddb64698732b3bb175334eec582493bb6add38eec2e9ca3bb1fa730eec319c83bb175b3f6ec736cbdbb09db376ec5aec9dbb17fb3b6ec241cadbb1e87336ec2aec8dbb32513d6ec2914b5bb33db06025ab76107a4add8ae99cb763ba652dd854998b762a8642dd84be9f3763f8e5cdd9eb29b37611b64cdd8ebd9d3762a0e54dd90c787912c9bb1d89226ec2e9cf1bb0c672c6ec5d6cd1bb09db246ec5aece1bb0abb286ec5f24c1bb177105445037610027f5d8b9897d7616626f5d8e6893d763b221e80bbaec20f4aebb42cd33aeda0748ebb1f433daec550cb6bb097d35aec5f1c96bb1fc739aec209ca6bb0c2731aec289c86bb175b3eaec236cbabb1cdb36aec5b6c9abb09db3aaec5cecaabb0bbb32aec301c8abb0a873caec269cb2bb0ba734aec559c92bb0c7b38aec75eca2bb0bfb30aec541c82bb0c873f2ec551cbcbb09c7372ec5d9c9cbb09bb3b2ec5becacbb0a47332ec799c8cbb08073d2ec7d1cb4bb1edb352ed347494bb585d392ed317416ed525d8fb2989763fa6425d8f329f1762ea65c5d86399b176112615d2a62ec5d94e8bb34bb2a2ec2d14c8bb1e93222ed06d411ed785d856882372b0bb1f65342ecc94490bb3d65382ed9274a0bb218f302edae7480bb1de53fceccf6cbf3b0c0537cedde749f3b711d28ce5de762eca579d99ed99e76180a479d8f679ee76e23a5b9d8ea28273ad73b176525cec7d94e73b1f1529ced3274c73b0c0521ced1674fb3b1ecf2ecec7514db3b09cf26cec5d4ceb3b16090b22556761662659d8b688dcd28b3b1d893cced8674b33b17c934cec5dc4933b0a8938cec5824a33b5c9d0bb2586761802419d8ec49fa763eca5e9d8fe99ba763aca4e9d84049da762cd2569d853499a7618e6469d85449ea7611265a9da9769aa7611e24a9d8eba9ca763a82529d8f5098a767d12429d84719f2763ac6098cae4ec2d14d93b08c50637532763d26749d8a7895276db7215d2b24ec7624893b1f653c4ec7f4cb13b5f1d344ec7c54913b1565384ec2594a13b0c73304ec5f24813b085d3f8ec5dc4f0395f1d86009bc763eca4f1d8ef29dc7671b6571d8ea099c761382471d85449ec763b125b1d8fb29ac763fa64b1da6769cc761012531d8b0498c763a72431d8be49f47629b25d1d85d29b476f6420c72a68ec5d94ea3b082f2a8ec27dcca3b1f4d228ecc944f23b356b2c8ed4474d23b4eed248ec23143add711d8b049c2e2a23b0c01308ec7d94823b1fd33f0ec7c54bc3b541d370ed08749c3b1d413b0ec2704ac3b15c1330ec2a248c3b08093d0ec5824b43b0b65350ec2814943b16b3390ec254ca43b1705310ec5e4c2ba5421d86009f07614125c1d8f509b0762cda4c1d84b69d0762ea645c4aa0ec5d94c83b1f65220ec2994f399781d8600960765db60ca8b40ec7d94903b1fd3380ed7bb4a03b17c7300ec7f1c803b08273ff6c309cbfdb58e137f6c5d6c9fdb08db3bf6c736cafdb16db33f6c2a1c8fdb08a73df6c269cb7db0ba735f6c321c97db09c739f6c26eca7db1e6731f6c7d1c87db0bd33ef6c774cbbdb2ded36f6c27dc9bdb1f4d3af6cc944abdb366b32f6c254c8bdb17533cf6cabacb3db179334f6c53cc93db1f7338f6c7c54a3db16e330f6c558c83db0b653f76c202471515eedad669bbb6715a636ca776c7624eddb1f652b76c7f4ccddb1de52376c7a94f5db09a52d76dedb4d5db17c92576c31cce5db0809115454bb62f3a62ed844994c8285db1d893e76c7d94b9db1d653676c799458754ced8ec49d3b63eca54ed8fe9993b6c1da44ed8ef29e3b62aca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167b3e31c2decb8c70a873631c2e9c98c71e393a31c28e4a8c71dd33231c94ec88c715c13c31c3074b0c715993431dbe8c90c71d413831c2444a0c723013031dc69480c71f313fd1dad04bf471db90f8a5be8e18024fa3841e9de8e3d4257a3855099e8e3c8a47a38a839ee8e3a0e5ba3846d9ae8e2db64ba38fe39ce8e124e53a39a158f382c747158921d1c7d94fb4717d32ed1c7f4cdb47162526d1c2494eb4761a32ad1c7a4ccb47089322d1c31ccf34715532cd1c7994d347368f24d1c5d6ce3470ba728d1c27b43ba561a3a7519068e3c727ea3847d97a8e2db66ea384339ea8a9d47253b3b51debd4ad475aa33351c5d6c8d470ba73d51c5d4c13a55aa385ad9aa8e2f8e4aa39be39ca8e854614f6a951c2934c547206b044f50a8e107a7ca38fe99728ea7866ca384be9328e152674a3af919528e3f4e64a384339128e39b678a38b6d9628e154e68a3847d9228e3c7270a3851c9428e193260a385fe9028ea0467f239ec085b8abe4717653791c7f4c9e4730093b91c274cae4772c33391c554c8e470c733d91c5c8cb64752233591c78e496470b7b3991c5deca6471f7b3191c5d6c864708db3e91c736cba470b5b3691c776c9a4716bb3a91c589caa471d673291c2a9c8a47220f3c91c5b8cb2470a4d3491c558c92470a8d3891c7c34a247089f3091c22bc82471ef93f11d388cbc470c033711c306440d54e2386009d88e3b1256238fb29988e185a4623856a9e88e2de65a238ea09a88e174a4a238fd09c88e3c1217c8a911c3004c4471f652111d408cf8470a392e11c2decd847177b2611c5d6ce84708db2a11c589cc8471d672211c300cf0470c2d2c11c93fcd04716f32411c2a84e0471de5160d5408e180260238bb29008e3eca7fc3860c97f0e15326fc384fc93f0e40d677c3844f95f0e149a67c38bce91f0e441e7bc39cca96f0ec78a6bc3845392f0e154273c38ef28f06aa787176531e1c2d4c87874dc33ee1c274cbb871e9336e1c331414dd4dc386009d70e174e55c384339970e2eb645c38b6d9e70e16b659c38f139a70e11f649c3a9e09c70e3c7251c3851c9870e116a76a4a0e1c3004fd870b7b2f61c5decdd8708fb2761c5d6ced8708db2b61c5b6ccd870b5b2361c281cf58708672d61c7504d58709d32561c2bc4707572c38fb294b0e107a62c38fe990b0e17a67cc3a0619730e13a66cc3851c9330e2aa674c385a99530e2ef664c386399130e12fa78c3846d9630e134a68c38b919230e2c4e70c38eb39430e180660c386168fd328187083d3fa1c7a4cbe870c9937a1c9eb413a54f438fb29dd0e3cb257438532823e2ce871d4b23a1c7d2cf6871d8b2da1c312cd68717cb25a1c316ce687151b243454d0e88826343984490d0e10ce7d438b6d9750e11f66d43b2a19350e10c268fcbaa1c5d44aa871cf106545950e127245438f1c9e50ea3c25943bb709a50e2eca494385769c50e3eee51438ea2823dac2870aed04fb5050e107a7e4385bd9790e174e6e43849c9390e17a676438ee99590e3ffa3f10b321c74248c871f6d3d21c73b4b4876c433521c7d9494871e8b3921cf804a48717bf3121c799c84872fed3e21c736cb88714db1be35b10e3eca4c43be819d10e16ea5443a4219910e2f7e4443a1fe9e10ef7fa5843a2fe9a10e142a7ffca421d180ce0875f832821c289cc0873d652021c276cff071edb1be357e0ef2066f838fb293e0e6f8e778384f095e0e3fc2678385ad91e0e3eb67b838a6d96e0e15b66b838bad92e0e11b673838e6d94e0e2db663838b9d90e0e180e7d838b839760e150e6d8385939360e114e7583863d9560e2ece658384dd9160e3cce798384039660e64a26983b0419260e2dde7183bd419460e83066183b24187c5283071f653f41c7f4cbd071de53741c56949d071da53b41d8694ad070c733341c73748d071e6333015ea0e2eca5a838fb29aa0ec9064a838f8a9ca0edc0652838b0498a0e151242838bb89f20ec34a5c83a6329b20e39ba4c838f349d20e2dc6548385468778ac90717652241c7d94f1071d452c41c547cd10716092441c5994e1070a892841c5dc4c34960838fb29020e107a7f038a7897c0e67b66f03854493c0e3bca77038b0495c0e140a67038b8291c0e110a7b03858c96c0e19326b038ac992c0e12fa73038f519ad02a60716e33181dfd0486070a6311805f40e9a065d038f1f9b40ed91a17bea681de40cea0737c72a81d0ff4ca070cbf2281c29348f2179038bb29640e7aca690399e99240e51367103b0a09440e4e366103a8f09040e3c727e038b779780eedc26e038ea28547a9c070b613b01c59843d015603a1fe9e80acc073db5148d5180e87fa40d4bd01deff48bf95a039be39a80e65a21e66a501c307481a9720384f69480ea3aa6203967295a328407154d229c5f00e2f8e5c03965d8574ad8072ded18445300e2fda356aba01d4bb4bd7954038ba987912c80717ed2201cef1c6ad578038aa983112b0071f653401c2e9c90071fa73801c5d6ca0071cdb3001c5aec80071e8712335fff63eca5ffd8ff29bff664a24ffd9d338e2b2effb083d2bfec2f4ccffb1dd323fec5a4c7e217bfd8b9d96ff615766bfd8bad92ff613b673fd8be394ff614ce63fd863388ca287fb37c73efec2d6cbbfb14db36fec7b6c9bfb175b3afec736cabfb09db32fec229c51f545fd9f649e7f63d1259fd85049a7f6505249fd969488ca2e3fb0c0128fec2704c3fb15c120fec2a24fdfb17052f7ec582414096efd8fb293bf629e276fd8f5295bf6c5fa66fdb09e91bf62f8e7afd841396bf62eb66afd8e6d92bf62e7672fd854394bf6137633dab17ec762485fb2ded3e7ec8e14b9fb38ad367eca94415114cfd8fb29d3f674ce54fdb09e993f6611244fd9c569e3f63f4e58fd99288d56ad1fb0c01247ec5d94e1fb1f65287ec7db4c1fb0aed207ed04f4fefb15812fbec5e04defb1e9727bec2b9ceefb73bd2bbec2b64cefb5a7d23bed84f4f6fb17c72dbec7f1cd6fb082725bec309ce6fb175b29bec236cc6fb1cdb21bec5b6cfafb) (ReplayFast.packedGroup 6 0x53b3845798ece3b1643b3849c9f6ce2b165db385d59b6ceffa64db3a450859e2eb6708012ad9c7f74cb670c9522d9c2a54f3671d1f102a566cef5ea69b39a5d926ce139e71b38f49946ceb96661b384f6906ce2ea67eb3be01984f2bd6709030f5e5bace8a664eb3ad599dace3f1a56b3844f99ace127e46b38eaf9eace192e6d40ad59dcaccd56709972559d8ccc2bed72b3b29994aceb4667932b159c7d9485671ec33e59c2094e4055cb386009b2ce107a4cb3a7999d2ce132a54b385ca992ce12de44b38aa29e2ce3d2658b38f269a2ce13da48b385e99c2ce4e6250b385d3982ce2f4e40b38bad9fcce11b65f3385339bcce198e63a4a799c7d94ee677af52b99d54643d9d67338ec591cce10967b338be596cce18b66b33848d926229667298f0f5e5ccce10aa53338a91873d2c66708012199c32dcfa671f8f2e99c237cda6771092699c586cea6717612a99c79847aa565338a708739a8a6714e10fab5e4ce100259338a709a4ce17ee493384079c4ce2aee5133857b984ce3dee413385b09f8ce2cc25e338f409b8ce2b164e338fc59d8ce3b1656338425998ce2c36463384159e8ce2cb64988ad19c538429ed6a33846f960ca946717973919c5624a46717653119c552484671e573e19c2d5cb8670c973619c7c2c65ed4c338fb29d0ce174a2b0caa19c30bcc8670bcf2219c7b5cbdc978338afb9378ab0670cb73419c7e3c90671fbf3819c25fca067177f3019dc4248067388f049f5ff4e51fe0c00afe9ccbdcda816fd38f3b93f4e862a0a0ebbe9c5624afa70a4933e9c26dc8fa72c77059b5ef4e97a65bd385339af4ec84a1e66a5e9c7624e7a71f6529e9c7f4cc7a748d321e9cdf1cfba709e12ee9c7f84dba70b5b26e9c7d6ceba714db2ae9c2b6ccba71edb22e9c5d6cf3a708db2ce9c736cd3a716db24e9c276ce3a7083b28e9c2eecc3a70b7b20e9c2a1cfda708a72f69c541cdda709bb2769c201ceda70a272b69cc944cda76cd32369c7794f5a71e652d69c5994d5a70c732569c5f24e5a7085d2969c5dc4c5a70ca92169d734cf9a730230ba85734e15465302b669c7d9499a71f153a69d634ca9a71d893269c7d9489a71ea53c69ce104b14958d386029a34e2c120844a469c78e4e1a70b7b2869c23ecc1a7175b2069c5b6cfea716bb2fa9c32ecdea7325127a9c57b47c057753860095d4e2b1267538bb291d4e3eca7b53841e96d4e2fa66b53ad8992d4ea4a673538b1294d4e124a6353b1d190d4e14ce7d538b339754e3cce6d538bad9354e11b675538e6d9554e16f6655384539154e174e79538a839654e29b669538ffd9254e104e71538f1c9454e14726153860c9054e2b827e53a0619794e3a826e5386029394e154276538b229594e108a665385a99194e14ca7a5384be9694e115e6a5385fe9294e3df27253a9518778aa4a717653129c7d9484a77b133e29d398cb8a761e33629d9b8c98a74b933a29d124ca8a709973229c32dc88a71f8f3c29c237cb0a771093429c586c90a7151b3829c27e4a0a71d8b3029c312c80a7158b3fc9c7d2cbf2740dd37c9c2cc49f2709af3bc9c2344af270a6533c9cfa3c8f2744413dc9c27b4b7276c1335c9c5d6c82854b9384009ce4e2b125393a54998e4e150243938b409f64e2d625d938f589b64e136e4d93843b9d64e3c0255938fab9964e2e12459384e59e64e2b96599385e59a64e3b1649938bc59c64e189651938e8d9864e10d641938ab59fa4ef6265e938fee9ba4e9cc64e93b3719da4e2afa5693b58999a4e3d7a469385ba9ea4e12aa5a938eda9aa4e12061fb4a549c2004e5271fdd2949dec4cc5274e632149d9b8cf92774932e49c3254d9270a952649c2c5c60a97493ab899524e891a6493a18a93c4a89271f653c49c7f4cb1271f193449c228c91270a393849c7deca1271cdb3049c2a9c812716e33f89c558cbe271e633789cad6c82814f13b5899dc4e13da6c8cab89c5d94ce271e572389d9c54101d7b1384f68f14ab6270c1d23015ac4e18024b138ec49cc4e3fa65313be0998c4e3c72431385bd9f44e2ef65d138fbd9b44e11f64d138bad9d44e11b655138e6d9944e2db6451385ad9e44e3bb659138b5d9a44e2c4e49138eb39c44e3d0e511385539844e10ce411384e99f84e17a65e138aa99b84e18e64e138b919d84e2dc656138ef19984e3e1a461385469e84e9c465a1386019a84e15324a138ea09c84e3f4252138bc29884e3c124213a6e285f22f82751632e09ddf8cafc56c1386009304e13da74139b359504e2ea6641396729104e174e781384339604e2eb668138b6d9204e2ff6701384839404e11f66013851c9004e2b827fe3864c97f8e3a826fe3860293f8e15421644bbf1c307487f957e3840099f8e2b1247e3b1f19ef8e2d625be38f589af8e3eae4be3859b9cf8e2e1253e392ca889d2c7c7176521f1d378cfbc76de32ef1c795cce296de3a24690c529bc70bf73af1c203cabc71ce732f1c7bdc8bc722753cf1c752cb3c71f4b34f1c762c93c70c4b38f1c5f2ca3c70c5b29d25878e16da41e3a3019fb8e15da5ee385fb9bb8e101e4ee38e739db8e3eae56e38afb90b32cdc7083d2371d0b8cf5c71e392d71c2decd5c708fb2571c5d6ce5c716db2971c5f1cc5c7086737a150b8ecd467ce386009738e3b126ce38fb29338e107a74e38fe99538e16b664e38b5d9138e2ff678e384839638e2f8e68e38f139238e4bee70e384be9438e16a660e3a3e29038e2f4e7f63843397d8e11b66f638b6d93d8e187677638bdd95d8e3ace6763847d91d8e14727b638ae096d8e3a826b638f5092d8e154273638fc194d8e6a9e63638b2290d8e18c67d638ef29758e3fca6d638b329358e180a75638e829558e18e66563a9769158e2f927963858c9658e10ba230cb4b1dc42492c73e0b049f5c58e10967b14a8b1c2004c2c71fdd20b1c2a54fcc708df112a5798e3eca6e6385328cc9a9cc70c013b31c7d94acc71fd33331c7a4c8cc708933d31c2a4cb4c70c733531c554c94c71e653931cda3ca4c7175b3131c2f6c84c7))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4aab8b909caae2c3652ab959f85c22c557082b2155c246cf957165b2434572ae3afa5898b655c27142ec94cab8b359d2ae12d654ab8ec5992ae109644ab8be59e2ae18b658ab848d921a2d15708012455c7f74e157672b2855c3254c1570a952055c747cfe5716df2f95c76d4de57166b2795c762cee570c5b2b95c90d4eb65672ba69591cae146e4314bd95c5f74b6570bdd3595c2d749c154b2b8e8d9ccae2e36532b8ec598cae1096432b8b0d9f4ae2cb64f74ae95c7e2cda5721012634534ae2b12752b8bb2954ae2fa6652ba18a914ae2c4a792b8f12964ae124a692b8a8b924ae111e712b858f944ae2b3e612b8bc4904ae18927e2b8b19978ae2a666e2b84f2938ae2eca762b8fb2958ae3fba662b8fff918ae2a8a7a2b8b72968ae198a6a2b8ba2928ae2d8a722b84e2948ae3dde622b8ae7908ae12be7c2b8f45970ae3d866c2bacc5930aeb796742b85ba950aee916642b8b0d910ae3c36782b848d960ae3b16682b8bc5920ae1096702b84f5940ae3a36602b8ef5900ae12d67fcb854d97f2ecf126fcbbde593f2e153a77cb8fca95f2e3b6a67cb848191f2ecc160942bde5d91cc153d5bcb844f9af2eab964bcb854f9cf2ec61653cb845798f2e81ba43cb85a59f72e3e965dcb8bc59b72e18964dcb840d9d72e2a3658c0aae5c2004cb971fdd22e5d032cf39709cb2ce5c772cd3970bcb24e5c762ce397084b28e5c312cc397094b20e5c2cacfd970bab2f65c306cdd971d1b2765c266ced97174b2b65c246ccd97156b2365d9c2cf5970b312d65c5f74d5970bdd2565dd32ce5970a012965c2c84c5970ad12165c76d4f99708dd2e65c2954d99714cd2665da284cad174cb84009532e3fba64cb8fff9132e3d0278cb8b2a9632e3b6a68cb84819232e3c1a70cbad409432e2cb260cb8fd1879e2819708013fa5dde2cbe976d8b37a5dcd2c9e971d8b3ba5c752cae97092b33a5c7aac8e97169b3da5c2cc4b697173135a5d7c2c96970b2127ae5cd2e1002534b8f2598d2e2d96434b85b59f52e2dd65d4b85f59b52e18364d4b8e8d9d52e12ea554bb9259952eb496454b8ba59e52e3e96594b84259a52e1896494b8a8d9c52e17ba514bb7259852e3d02414b85f89f92e2caa5e4b8656876d2dc9708012725c7f74ec9717212b25c5484cc9715f12325ce554f4976e0b046e5692e10026a4b85989292ebb161730b925c2004a4971f653125c5c2484970a713e25c7a04b897684b3625c2f749897151b3a25c312ca8971f4b3225c2cc488971cd13c25c22bcb097173925c55a12e3fba484ba6b49c12e3b6a504b852a9812e399a404b8f5e9fe2e3c065f8b8a819be2e135a4f8bbc2e82282ef171f652bc5c25accf17084b23c5c5d2cf71717392dc5d0374d71708af25c5c2934e71766e129c5c7964c7170a6521c5c558cfb17653904535762e2a424f5cb6c5c20049b17670b3ac5c7ed4ab171d1b32c5c59548b171d8b3cc5d13443d01598b8ac59a62e1716498b8ec59c62e2f16518b8ea59862e1396418b84959fa2e3d565e8b8b359ba2e3fd64e8b8b0d9da2e2d36568b8aa599a2e3d96468b8b959ea2e2f565a8b8acd9aa2e2fba4a8b85ee9ca2ee916528b85ce98a2e8916428b8fda9f22e2f6a5c8b8b669b22e89a24c8b970f85c22e9170b752a45df884c9177173054f5122e1002788b8fee9622e3ffe688b85ce9222e1662708baf859422e1206608b8f069022e16427f0b8b2c98662be171fff3785c76d49e1740293b85c2954ae171d1928cc59c2e1002470b8fee9ec2e3f6a5b0b8bda9ac2e2caa4b0b852a9cc2e3d02530b841a87af2c6171eef2185c7964eea57d0b8ac59742e17166d0b85259342eae22750b8ec59542e2f16650b8b259142e2cd6790b8b0d9642e1436690b8f8d9242e3f6a710b85ee9442e10aa610bb984823728217154d3f05dffe4bd895e0b85ac825f2dc17160316a05382e2eba3d74bb05dec941801560b864990f02cc171d7d2305c2df4f41738672d05dffcc13996a0b84e59282e3b96720b8ec59482e1096620b862d9082e12367c0b921a89cfab81717cb3605c30ac98171d8b3a05c592ca817161b3205c796c8817243505ee5e02e9d72097cac05c20f4d0170bfd2405c76e43d45700b8aac9402e2cc6600b851c9002e40364e20bff9c5754e8815ff385bd9bfce556a1f7aa7f9d9b84efe755f32bf9c229ccfe709d323f9c5d6cf7e70c93118756fce6b2a6bf38bb292fcea86673f38af29e902a7e7176531f9c7a3c87e709df3ef9c5f3cbbe715f92dd45b7ce3fa64df386399d7ce2f3a42a4aaf9c2e9ccbe71fa722f9c5d6cf3e71cdb2cf9c299cd3e70aa72452527ce13da71f39398947cef74a61f385e9907ce3bc67ef385d397bce19466ef38bad93bce3fa676f38f6395bce14ce66f396b5831ca8de717a73d79caf3415095af38fee9abce2fa64af3ba799cbce157a52f3859998bce2e6642f38f2b9f3ce10ee5cf384079b3ce3e7e4cf38fc69c502e9e708012a79c5d94c9e715452279c5b94f1e714e52c79c7394d1e75b732479c2894e1e709172879c30dcc1e70c8f2079c5c7cfee7099f2fb9c2e7cdee70c9f27b9c73dceee71f8d2bb9db8cccee75ee523b9c5d84f6e71e610f4056dce18026b738bb292dce107a7373b8b994dce17d263738bf490dce3aee7d738662975ce2e8a6d738b62935ce161e75738f07955ce3d2665738f61915ce14727973847d965ce67fa69738b6d925ce10ce47c4b8b9dbacca2e70c4d30b9c200482e715893f39def8cbce74e733739c53dcf0654e738bb29d9ce198a56738ba2999ce2d8a4673b9399e9ce11ce5a73851b9a9ce2a6e4a738b5b9e902e4e774732939da58cc4e75c732139c2254f8e70b1f3d20571cec8e66c738a8b931ce3e2e7a40ba39c5624a8e709492246591ce100244738ac49e1ce2fa65873acd99a1ce884248738f619c1ceeb665073b320981ce124a407384479fece113e5fb38f779bece14de4fb390359deceeea657b3913a99ece3d2647b3860c9eece3b325bb38f2c9aece3ab24bb38ea59cece8386) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58292f9dc7a04de771f6f279dd35a4ee771ea51a9355ceecb926650b39dc20048e771f653d9dc7f74b67717d3359dc7ffc967716f9399dc7454a6770b15319dc5f9486770c153e9dc7854ba77563b369dc22f49a770cbd3a9dc5f0caa771fc3329dc308c8a771f333c9dc22ccb27708ff349dc7fe492770bf9389dc58bca2771daf309dd9724827747c93f1dd0374bc771e81371dc752c9c771cd13b1dc762ce2f1563b8fb2998ee3ffe463bb11d9e8ee3dd25a3b85479a8ee131e4a3b85a79c8ee3ff2523badd48783ac4771f65211dd066cf8771ff92e1dc2fe4d87757db261dd90ece8770a252a1dc767cb7b5643ba56d910eea7e6783b908a960eeffb6683b84f3920ee15ae703b8647940ee109e603b8f27900ee3e9e42dabfedd1b6cbfb75ba937edc78bc9fb71d2f3bedc773cb5b557db8be999f6e196647db8fc79ef6e11be43eaadedc5624d7b7176525edc5f4ce7b771db29edc5894c7b71e2521edc2494fbb7088f2eedc747cdbb7178926edc3124ebb716332aedc54cccbb708af22edc573cf3b770d12cedd7144d3b709e524eddf42c81a171dba56d9476ea7e661db908a9076eedb67edb84f397b6e15ae6edb842793b6e3e9e6cdabb6dd1b6cadb77adb336dd6ea43a5d46dbadd4828baf5b75ba92d6dc275cd5b70be7366d52b6e100272db8fee94b6e192a62db854a9056285b717653e6dd4fccb9b709e5366dc200499b71fdd3a6dd436ca9b709e9326dc57a489b7160f3c6ddd964b1b70843346dc576491b71f2b386dcdb94115550dbb32d9836eb75240db85bb9fd6e2d9e5f5baace9bd6e3a964f5b8fa59dd6e3b16575b862599d6e2f96475b862d9ed6e2a365b5b8bf69ad6e2fba4b5b85ee9cd6e9312535b946f98d6e3f9e435b84179f56e149a5d5bb8ad9b56ec27a4d5bb1a49d56e6112555b85d39956e2f4e455b8bad9e56e11b6595b85339a56e16ce495b8eb38ea32e2b71fd328adc5f1cc2b71fc720adc209cfcb7175b2f2dc236cdcb71cdb272dc559cecb717672b2dc799ce805665bbee09196eb7527a5b8bb29696e2d9e6a5b85979296eab3a725b9f729496e4ace625b85629096e3e8a7c5b8ea59716e3e966c5b8f679316e139e745b8ec59516e1896645b8b049116e3a36785b8a8d9616e61ce685bb5e29216e2fba705b85ee9416e3f9e605bb6c59016e3f6a7f9b8bda97e6e193a6f9b8f2e93e6e149a779b841795e6e2f2a679b84ea91e6e2bda7b9b8a7896e6e15126b9b9ad392e6e2e76739b8f9d94e6e1176639b865d90e6e2eb67d9b846d9766e39b66d9b8b6d9366e3d8e759b8be39566e16ce659b86639166e3ace799b85539666e3a4e699b8ab69266e751a719b8e969466e29a6619b8ec98770a833717653f4dc7d94bd371fff374dc57fc9d3716573b4dc7edcad371d4f334dc7e7c8d37085f3d4dc777cb5370bdf354dc59fc95371e7f394dc53fca5371ff7314dd6ea48537092f3e4dc77e4b93717af364dd9724993740dd3a4dc8454a9371d4b324dc5d2c89371f4b3c4dcfb94b1371d8b344dc212c91370c4b384dc746ca137085b304dc546c813717dd3f8dc2f74be370c9d378dca37c9e371e5d3b8dc56fcae3715ed338dd846c8e371dff3d8dc2b14b6376bc5358dc7d14963714ef398dc7ed4a63717b5318dc587c863714f13e8dc5e54ba3709d5368dc58249a370a893a8dc5cecaa371f3b328dc5d6c8a3708db3c8dc7b1cb2370cc7348dc55b492371d2d388dc7e4ca23709130f695846ebc36411bab0d9f86e59ca37c6af0dc20f4dc370839270dc5d0cec370ac310815586e2fda7a02b30dc7ffc8c371d093d0dd906cb4371f9f350dc777c9437167f218a5c86e1272521ba650878e2c4371fdd210dd8624f8371f952e0dce19cd8371db5260dc75f4bd65741b8be59506e18b64708b20dd9fac88376feb3c0ddc06cb0374315340dc7b7c90371fdf2af55c06e144a501b8ecf9806e14be59eaa00dc5a3cffd7154f2ff5c533cb3d56feb862793fae133e77eb843f95fae2afe736ab3f5c7d948fd717d33df5c5be4b7d71ff935f5df7ac97d70cb339f5c7e3ca7d708df31f5c7efc87d75ba906175f7aedbd65deb908a9d6cadbd7176526f5d6fccebd716c50ae7557aeb3d665eb8512917ae2e3e79eb84cf90c52b3d70c0134f5c5d9493d71f6538f5c20f4a3d71fd330f5dcdac83d71ee93f75c2fa4bdd717e93775c20649dd70a8f3b75c263cadd70c4f3375c293c8dd7094f3d75d03acb5d761ab3575c551495d70cc53975c5d14a5d716c53175c271485d708433e75c2c3cb9d71f0f3675c783c99d70acf3a75c28e4a9d70b7b3275c23ec89d7175b3c75c5b6cb1d709073475c299c91d708673875c5d4ca1d747c53075d582c188940ebbdb585e3afed70b7b2fb5c23ecded7175b27b5c5b6ceed70a672bb5c219cced71fd323b5c27b457217b6bb65596dae159e6b6b8bb292dae2a8a7d72b9b5c5624a6d7176531b5c7d9486d717d33eb5df6acbad7161d36b5c54749ad71d1d3ab5c765caad716b732b5c7e3c8ad708df3cb5c737cb2d71fbf34b5dc42492d7161b38b5c786ca2d7091b30b5c546c82d71d8b3f35c5e2cbcd7084b3735c312c9cd7158b3b35c746cacd71deb3335c2e6c8cd7096b3d35c7d2cb4d721153535d61ac94d70abf3935c5514a4d716e53135c5d1484d716c53e35c2714b8d71fef3635c30bc98d7177f3a35c7b0ca8d71e8b3235ddd4c88d71e593c35d0374135d586b8bb29a1ae3eca486bb3859c1ae1086506bb538981aed78a406b86179feae2efe5fab84129beae3d164faba5d59deae127e57ab866299eae2e8a47ab85b79eeae3fde5bab8ba99aeae149a4ff2a5d5c5d94e7571fdd29d5de0a4c7576d2121d5c3314b9557dabb455976ae3d3e6dab8a6f90c529b5708013ad5c7f74ab574cab32d5d8aac8b571fb53cd5c5ed4b357084b34d5c5f5493571fd538d5c7e2ca357171b3184586ae100241ab8bb29faaed4165eab84f29baae7ad24eabae959daae3f6a56ab8bda99aaece1646ab8b2a9eaae3a365aab8f409aaae3b16) (ReplayFast.packedGroup 6 0x752784009549e180265278bb29149e3a96792785a59649e3e9669278ec59249e2f16712786259449e2f96612785559049e18d67e278b759789e2a566e2784d59389e3d3676278a8d9589e2fba662785ee9189e39ca7a2784e29689e3e8a6a2785629289e101e72278f0f9489e39de6227b0139089e3d027c2785a09709eb04e6c278f9f9309ee4f674278f4e9509e3b7e6427bde99109e3ab27827a28187502b04f15893413c3154904f159d3813c76d4a04f468105a45809e100240278ac49ff1e2c425fc785009bf1e3a324fc7b1e39df1e96d257c7903599f1e2b3a47c78edf9ef1e2a725bc785a49af1ef7a64bc78e689cf1e86d253c78ecc95a92c78f158921e3c7ffcfb8f1f3f2ee3c2c8cdb8f67a926e3c2d24eb8f0aa92ae3c9ca4cb8f0a4d22e3c5824f38f51c52ce3d6494d38f4da524e3cdf1c957171c7a4909471ec98e1ed2b0e3daf14838f56873f63d2484bd8f1fb53763d13449d8f174b3b63c7d2cad8f1d8b3363c212c8d8f0c4b3d63c5e6cb58f085b3563c546c958f42c705ee5cb1e3fba52c78e9e98b1e187a5946a163c5d94f98f1fdd2e63c5f4cd98f1ebd2663d36ace98f1cfd2a63d861c3da564c794048216a898f0b213c63c5344b18f1db53463c2d24918f27eb201c5c31e3eca50c78e859831e2a2a40c78f459fd1e7c025f47b7109bd1e7dca4f4785339dd1e3cce57478bad99d1e39b6474785ed9ed1e16f65b478a6d9ad1e104e4b47af629cd1ed50e53478fee98d1ea48e43478e9e9f51e2e7a5d47861e9b51eb28e4d47b7e99d51e6f8e5547849c9951ea3c245479acc9e51eedc24186aca3c5d94d28f1fdd24a3c5f4ce28f0c4328a3d2484c28f17b520a3db62cfc8f0b4b2f23c5d2cdc8f1f4b2723c2c0cec8f178b2b23c212ccc8f0c4b2323c2e6cf48f085b2d23c546cd48f1ed32523c5f74e48f1e7310cb5491e180262478bb29091e3fba7c47841e9711ebf0e6c479be39311edfa67447bd209511e101e64478abb9111e3d7a7847ab439611e2afa68478b109211e12fa704784889411e2b826047851c9011e16b27f878fa2823dabf0f080137c3c5d949f0f1fdd3bc3c5f4caf0f093933c3d47848f0f35993dc3ddb84b70f2e0b35c3d061c970f6e8739c3c5c04a70f1ebd31c3daf14870f49213ec3c7ed4bb0f44d136c3d36ac9b0f174b3ac3c7d2cab0f1cfd32c3c762c8b0f084b3cc3c312cb30f179b34c3c216c930f151b38c3c7b4ca30f0bdd30c3c27cc60e941878bb29fa1e2a3e5e878ea285bbadd0f17652743d5a1ced0f1f450b8755a1e100266878fee91a1e3d027a878f5e96a1ed78a5b08b543c746c950f29670b8d5ca1e3eca52878fee98a1e2fa642878fff9f21e3e7a5c87865e9b21e17864c878be19d21e3f86548786119921e10ae44878edb9e21e129e588785cf9a21e13be4887863f9c21e11fe50878e7f9821e147a40878a9e9fc1e14665f0784999bc1ecc364f07b39d9dc1e17ee5707aadd99c1e15b247078fe29ec1ec4f65b07b2839ac1e7c024b0785339cc1e3cce53078bad98c1e39b6430785bd9f41e29b65d0784139b41e6f8e4d07af629d41e831a5507b9dd876baca0f08012283c5d94f20f1fff2c83df7ecd20f44072483c752ce20f0b4b2883c5d2cc20f1f4b2083c762cfc0f178b2f03c212cdc0f0c4b2703c562cec0f17cb2b03c26accc0f096b2303c2a6cf40f151b2d03c7a04d40f68292503c74fce40f70fb2903dc9ecc40f1f0b2103c5bfcf80f09432e03c2934d80f1ec32603c7ed4e80f71692a03c59543d7d64078af69410a880f0b313c03c5cc4b00f08d13403c5e44900f15893803c5d94a00f63fb3003c2d24800f16d13ffdc76bcbff7156337fdc5ce49ff7497b3bfdc89d4aff7304f33fdc959c8ff71d3f3dfdc5d6cb7f71f0b35fdc293497f708a739fdc5bfca7f71ec30af158fee100243fb9706820aafbf708012efdc5d94dbf7162126fdc2804ebf771fb2afdc7c2ccbf716ff22fdc7b0cf3f71f652cfdd69ecd3f70a1524fdc5fb4fff971fb8bb2947eedc4261fb9f72907ee2e727efbb9dd97bee3b5e6efbb0bd93bee3b1676fb8be595bee2f3666fba4bd91bee16967afb8ba596bee3e966afb8bc592bee109672fb862594bee2a5662fb84d590bee10367cfb842d973ee2a366cfb8bee933ee17ba74fb864e953eee1f664fba47d913ee10a278fb8f5c963ee2d7268fb84528746291f750fb0e9f5c3ee7a1a1764a87dc3004c1f71589207dc2d24fef70b9d2fbdc2aa4def71d5d27bdc558ceef70a4d2bbdd4714cef737c723bdc7504f6f77d7b2dbdc210cd6f71ec325bdc7ed4e6f716ff29bdc2b34c6f71ed321bdd11ec2ca57d7b8ec4975ee9b4a6d7b8af1935ee64a2757b8be4955ee194e657bba08915ee3ca2797b8eb8965ee11b6697b8f928b8d292f7158938bdc5cc4a2f74c7b17f2585ee3a96417ba2689f9ee16625e7b913a9b9ee10864e7b84689d9ee3a7e567b8ab1999ee149a467b98279e9ee783215e2ad3dc5bfcd4f71ec3253dc5fb4ac05727b8ac4949ee95d20b48b13dc7d9484f773bb3e3dc76bcb8f70a65363dd11ec183d4c7b84009d1ee1662547b8b98991ee29a24f5ca23dc5d94f0f71fff2c3dc2794d0f71ce5243dc7514e0f71f45283dcfb94c0f76fbb203dc250cff770c9b2fddcdb9415356fbb840093eee924277bb8fda95eee169667bb8bc591eee2a567bbb84d596eee3d726bbb855c92eee11821d18b9ddc5d94a77765c931ddd037487771d4b3eddc2d2cbb771d8b36ddc5e2c9b7750213addc26ac7a1955bb8ec4996ee2eca45bb8fb29e6ee2c5e59bb8afc9a6eef27249bb84219c6eef41251bbb09e986ee3d1641bb86129faee104e5ebb8e6d9baee13764ebb908a9daeedc4256bb9f7299aee924246bb8bda9eaee3a965abb85a59aaee3e964abb8ec59caee2f1652bb862598aee183642bb84d59f2ee2a365cbb85ee9b2ee39ca4cbb85a29d2ee183e54bbb85d992ee74ce44bb8b329e2ee14ca58bb8be49a2ee3b5e48bb8fe494082e1770801285dc7624c1771f65205dd7044fe77)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d7f376b508de3b127c378fb2970de3fa66c37a1eb930de85ae74378b8e950de113a64378427910de3afe7837b76b960decc366837aef3920de3efe70378efb940de2a7e60378f45900de149a7fd7b1eb97f5ed5ae6fd7859893f5e11a277d7a06e95f5e2b5e67d78ab191f5e2bc67bd79fba82632b7af0b5b35ebd6ce497af175b39ebc298ca7af08a70af158f5ebdae16bea1ebc7624fbaf1f652eebc7f4cdbaf1d2526ebc5c94ebaf0c8f2aebc597ccbaf661b22ebd779cf3af1cf72cebc327cd3af0a4d24ebdbb5ce3af155f28ebc7a2cc3af4ed720ebdab5cfdaf169f2f6bc57b4a3a96ed7b9639871a9daf0b313b6bc2344adaf46d7336bd0374195d46d78ab19eb5e39f25ad7967d8578ad5af1d4b256bc7d2ce5af1d8b296bc312cc5af151b139f50b5e81ae5cd6be6bc5f7c95b55cd78fee9b35e2fa64cd7a7ab9d35e2fc654d784099935ebace44d785ff9e35ed1ae58d7bd208203ad1af70d7246bd2da4d12d70d7ad89876faa1af1fdd306bc22f4e50d40d78fee9fd5edeae5f57855e9c31adeaf4adb386353d5edcae7757b3ab95d5ebace56e6b3abc59348eaf51c53dabd3694b6af24d535abd695c96af158f39abde78ca6af3fb531abc2cc486af46573eabc55dcbaaf4d5736abdfa94171d4d578ac49d55ed4165557854e9955e2fba45578b0d9e55e3b1659578be59a55e169249578b549c55e2da251578b849855e121e41578b389f95e5c565e57ac088743adcaf6d97272bda95cecaf16112b2bc5934ccaf4da5232bcc944f4af0bed19c65695e972e5856b52bd178c94af164d392bd4714a4af24d5312bdb15c84af4b973e2bc7bdcb8af54570bb25b15e2eca4c57ac2b9d15e3dee545784e29915e465644578ef6832faf0af3cab04535615ecf226857b3709215e114e705786539415e154e6057ac089015e2eb67f97846d97e5e39b66f978be393e5e3cf677978fbd95e5e6b326797849c91e5efdc27b97951a96e5e2b326b9785aa831d2972f5a4139cbc229ca72f0aa731cbc5d6c872f1cdb3ecbc5f1cbb2f1f7b2ae05b65e8bc64d97b74b9d65e3a9655978fa59965e3b16459786259e65e2f965997862d9a65e2a3649978bee9c65e17ba5197af449865ebace4197ab4b9fa5ef12e5e97b34b832fadd2f0b31274bc5cc4ed2f09913d4b55a5ebace5b16b34bd6c4c3c7d4697a9f387d92f52f5d672d4bc2004d52f1fdd254bd2484e52f1d91294bc7a04c52f497b214bd31ecf92f0b212e4bc20acd92f1db5264bc212ce92f17952a4bc5df4c92f3955224bc280cc02d789785269625ed4d26da6b44bc7cfc912f0a4d384bd4714a12f66e1304bcdf1c812f08a73f8bc2a9cbe2f175b378bc736c9e2f17c73b8bc7decae2f55e1338bc24e48e2f1e393d8bddb845c155b17b7e99ac5ef4824b1784079cc5eda825317852698c5ea38a4317b3709f45e114e5d1785539b45e2eb64d178e6d9d45e39f655178efd9945e2f8e45178fbd9e45e901a5917a70b9a45e3a9649178fa59c45e3b16511786259845e2a364117a8289f85e2fba5e1785ee9b85e51be09f6a70bc2cc4ec2f17312b0bc2344cc2f0991230bc2004f42f1fdd2d0bc74e4d42f497b250bd31ece42f1d91290bd0374c42f082b210bc7a04f82f17772e0bc212cd82f1621260bc2c84e82f418d2a0bdcf04c82f3955220bc93fcf02f1db52c0bc5564d02f0c3d300b5205e3eca701784129405e3f8a6fd2b00bd25ec802f17cb3ff3c762cbfcf1fab37f3c586c9fcf09553bf3c5f74afcf0c9d33f3cf5d48fcf1ef33df3daf9cb7cf63e736a05af9e3eca4be7b1f39cf9e197e53e78bf69110ac7cf59b921f3c2934fbcf55c504065779e10026de78ac49379e69f675e7bcf39579ef3c665e785989179e7f6a44c6bcf3c2004b3cf1fdd34f3c7a0493cf0b9138f3c3154a3cf173130f3c76d483cf1fb53f73c752cbdcf67433773c240c9dcf1d8b3b73c31ac146956e7840099b9e3eca46e78fee9eb9e3ffe5ae784f49ab9e2bd24ae78ef49cb9e2e9e52e7848098b9e2e0242e7849e9f39e2e7a5ce78e679b39ecc364ce784129d39e3d8654e78abb9939ea1ce44e7b8739e39efc4258e78fca9a39e123648e7b8b187ed2e1cf5b1305c75439e2b1e60e7afd39039e16627f678b9897d9e2b126f678bc893d9ee34e776785a495d9e149a67678b6891d9ea38a7b67b37096d9e121e6b679be392d9e114e7367855394d9e2eb663678e6d90d9e2f8e7d678fbd90632bacf080136b3c56249acf17653ab3c7d94aacf1fdd32b3c2b4c8acf1f0b3cb3db884b2cf3ee534b3daa1c92cf74a738b3c27a4a2cf15e930b3c77a482cf174f3f33c2404bccf17013733c24f49ccf173d3b33d986caccf15773333c7f148ccf5da73d33c2dd4b4cf5fa73533c2cc494cf17313933c2344a4cf17393133db69c84cf17913e33dc69cb8cf5ec53633c2d0c98cf0cc33a33c2d24a8cf1fc73233c209c88cf0a4d3c33c5b44b0cf08db3433c736c90cf090f3833c2feca0cf16fb3033c558c80cf1d393fd3cd54cb9715fa78ea59be9e16964fa78fa59de9ece8657a7a77899e9e3b1647a78bc59ee9e18965ba786359ae9e10d64ba78a8d9ce9e146a53a78bee98e9e17ba43a78eda9f69e51be0954aed3ccbdc2b1d6da785269369ea38a75a7b3709569e114e65a785539169e2eb679a78e6d9669e2f8e69a78bed9269e3ef65346b8d3c5624a34f17d330d3c5f2c834f1fcb3f53c30acbd4f5c0b3753c762c9d4f178b3b53c592cad4f09a93353c7aac8d4f161b3d53c552cb54f17ab3553c796c954f17dd3953df29ca54f0ab33153c9334854f0973055c5f29e2fa65ca785ae9b29e3be64ca78af98bedae94f08012a53c7f74c94f17d32253dcb1cf14f15452c53d871cd14f17e32453c7f8ce14f08132853c58f4c14f0c332053c78ccfe4f71c72f93c210cde4f75272793c2cc4ee4f17312b93d25ecce4f1d912393c5f2cf64f1fcb2d93c7a04d64f1d8b2593c5e2ce64f0b212993c2b44c64f15212193c586cfa4f17eb2e93c286cda4f09ad2693d929417b9) (ReplayFast.packedGroup 6 0x2b02bee7c2decbb9f1f7b36e7c23ec9b9f175b3ae7c736cab9f16db32e7c5f1c8b9f0a673ce7c2a9cb39f086734e7cc144939f35fb0b715c73e3eca51cf9abd9e10ac39f166b20e7c25acfd9f1d8b2f67c212cdd9f091b35a753b3e5e1e76cf8bda95b3e17aa5686b367cfb948d9f25672d275eb3e3a365acf8b8d9ab3e3b164acf84259cb3e2c3652cf841598b3e2cb64708a167cf5a4f99f5d2b2e67d2cacce156ccf8fee9333ec31274cfb7199533ecf1264cf8bee9133e17ba78cf962b9633e3b1668cf8b3594e22919f3ee52ef35c33e7ad250cfb10d99c2ac19f1fdd2067c7e54fe9f1db52fa7c5754de9f1dd527a7dd104ee9f1ebd2ba7c2df496d1674fb54391d3e7dca7b4f92b39bb5ab69f17df25a75ad3e2f1a741aa5a7c313495b5734f8f3194d3e29ba634f84698542a869f1fcf3ea7c58bcba9f152f36a7c7b5c9a9f3cfb22f15d53e3eca554f8be29953e3d26454fa8ea9e53e17a6594f860a91bcad29f0bdb24a7d853c3fb5714f8f0b9453ec96215ceb0a7c5d6c829f16db3f27c5f1c5f655e4f8fb29b93e17f24e4f8fee9d93e2fa6564f8be19993e3f86464f86119541af49f082b15725693e3b126a4f841e9293e3fa6724fabc79493e3a4a624f8b929093e3a2e7c4f8b1b9713e2d1e6c4f8f8f9313e2cbe744f8f2f9513e9f1e644f84a69113ebc6e784f8b4f9613e2aaa684f8b1a9213e3dda704f843a9413e170e604f8fc39013e2eb67f8f8e6d97e3e2f8e6f8f85538b8b29f1f79773bc7d6ea43b9d578f852699e3e107a478f8fe99ee3ee61e5b8f853e9ae3e2cfa4b8f85f19ce3e1826538f850998e3e2c26438f8ed99f63e3aae5d8f8b3b9b63ed11e4d8faf479d63e3e96558fb56b9963e1896458f85df9e63e2a36598f8f769a63e2aaa498f8b1a9c63e2fba518f843a9863e193a418f8bc39fa3eaf52162caf47c5d94dd1f788f2747c229ced1f0aa72b47c5d6ccd1f1cdb2347c2d6cf51f16bb2d47c7e9cd51f428f2547c303ce51f09c52947c5514c51f09d30bff50a3e2eca7c8f947a9723e64a26c8faf8c9323e2ffe748fb2479523e3d8a1d2eb247c7d94891f1fc53d2b5e23e5c56588fa06e87ebad11f1f652447d6ea4e11f661b2847dbb5cc11f1d2f2047c303cfe1f17ff2f87c7f14de1f09d32787c2e9cee1f0c672b87c5d6cce1f09db2387c2d6cf61f16bb2d87c2aecd61f37c72587cc9449805730f860094c3e107a630fb50790c3e17d27d0f8bf49743e3fd26d0f85279343e119e750fb4879543eb752650fb30d9143e3c1e790f8ebb9643ef41e660eb487df83c921f6ad73887c5e3ca21f1eed3087c5554821f163524075f83e16625e0f84689b83e81ba4e0f8a879d83e5c56560f967d9cf02cc1f1f652307c7f1414717a0f85bd9683e8be61f7ab507c3004941f083d3907d3bdca41f09953107c5654841f0b953e07c2b7cb81f083f3607c2e04981f08413a07c76f4a81f1fbd3207d803c881f71f73c07dab5cb01f1f5f3407c7bb4901f08753807c2e1ca01f45f30fc35803ea7e6400fb30d9ffdeddae5ff78aa29bfde2dee4ff78b1f9dfdeabe657f7b8fb99fded5ae47f78faf9efdeced65bf7860e9afde93e64bf7bdd29cfde4e6253f7853398fde2cce43f78ee99f7de3d265df78ab19b7de3bc64df78bad9d7de11b655f78ba9997de2d4645f78b3d9e7de16f659f78ebd9a7de39b249f78acc828e2e3ef0b3128fbc2344c3ef497b20fbd0374fdef5c0b2f7bc5abcddef1e5d301453bdee1ee76f7865a95bde81ee66f7b37091bde114e7af7865396bde2eb66af7846d92bde120e72f7853394bde140e62f7a67b90bded9ee7cf7bcbb973de876e58f6b67bde90415cd4cf786009d3de3b1254f78ad8993de3b6244f785d89e3de9a6e08d6ac7bde5dcd1ef5ba9247bd50cc16ed70f78e84943dec2ee60f7a7bb903de172e7f778f5b97dde3afe6f77bcbb91b6a9eef59773bbbd6ddcaeef0a7733bbdbb5c8eef5ba93dbbd45dc12ed5b778fee9adde2fa64b77bcbb9cddeaaee53778bf198dde3fc6437784099f5de2c7a5d778e9e9b5de18664d778f199d5deca32152eaabbd6ea4caef6ed722bbd45dc165d7977856c9b8dab2ef155734bbdbb5c92ef5ba938bbc5d5ca2ef23fd3534585de3b124177a65b9f9ded8ee5e778ee49b9de2aae4e77b3c89d9de8f225677b370999deabe6467784539e9de194e5a7785539a9de2eb64a77846d9c9de39b6527784a3989de2f8e427785339f1de3c8e5c778fbd9b6dad8ef4bb7263bc75fce8ef17652a3bc20f4c8ef1545223bdbedcf0ef1ec52c3bc7d14d0ef0ac5243bc28bce0ef081f283bc5dbcc0ef1611203bcdfdcff6f73a12fdbd60445c596fb78fbf93edeb7ae77b7850e95edec7ae67b7947a91edef5c27bb7b56b96ede5c566bb7a06e856ba976f479139dbca3d4a76f6cb7337058edee1f60b48a1dbc5d94fb6f152f2edbc5b14101d6db78600936de3b1275b78fb2956deb96e65b78648916de152279b78f48966deed6e69b78f4b926ded5ae71b7a75b946de3f8a61b78b08906de6b327eb79aba97ade3cba6eb7ae05925ea9d6f6ab705f35dade107a56b7840e99ade2aaa46b7843a9eade7db65ab78f1a8bc42d56f1765255bc5514e56f1ec5295bc2314c56f1757215bc305cf96f0a1d2630572de51ea6cb785f69eb82996f0c013a5bc7624a96f15b1325bc76c4896f0bb13c5bc2724b16f66e1345bc229c916f0ca7385bc2a9ca16f175b305bc236c816f1cdb3f9bc241cbe6f0a67379bc281c9e6f08bb3b9bd34dcae6f08d7339bd0cdc8e6f09d73d9bc5d94b66f1545359bc7b14966f08c5399bc25dca66f0bd7319bc2874d1c143378fb29f4de3f8a5d378b089b4de17da29aca69bc5d94ea6f1f652a9bc7f4cca6f1545229bc2714f26f0cc52c9bc5d14d26f0977249bc2f5ce26f1fd7289bd9494c26f0c73209bc7994fc6f15530522578ded5ae4ed6b71bc7d949c6f50d73b1bdf35cac6f4237331bc54548c6f48173d1bd48dcb46f7237351bdbb5c946f165f2eb35c8de191e5d66a91bc213cc46f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7adf8ade96b7e3b8616e2b56fc20f495bf1fd3396fc7ffca5bf0a09316fc582485bf61a53e6fc2814b9bf7361366fc5c1499bf08853a6fc7a64a9bf0899326fc564c89bf25cb3c6fdfd7cb1bf0a23346fc588c91bf14ff386fc5ef4a1bf16e3306fc278c81bf164d0ee15fd7e107a5f5f8fe99bd7e3ffe4f5f84be9dd7e18e6575f8fa999d7eb6be475f8e709ed7ef14a092eadafde294c6bd6b5f846f92d7e2dbe735f851f94d7e39da7cd6b1afc7ffc86bf09ff3eafc295cbabf17b736afc753c9abf1f9f3aafc777caabf08ff32afc24bc8abf1fff3cafd6194b2bf1ced34afc77fc92bf4a6f38afcf6d4a2bf0b7530afc2eb45409415faf2f9f97e973e0a88af2fc7624dcbf1f65272fc7f4cecbf173b2b2fc7cecccbf08bb232fc5d6cf4bf08db2d2fc736cd4bf16bb252fc5fece4bf1ec7292fc5f1cc4bf0a67212fc30ecf8bf17bb2e2fc281cd8bf0cc7262fc759ce8bf1e872a2fc7c54c8bf4b9f222fdbe7cf0bf08852c2fd0bb4d0bf0a05242fc31cce0bf1665282fc5f24c0bf4c33202fc2174ff3f0aa32fcfd9db4ea856f9f841e93e7e3fa6779f8ac995e7e3b26679f863991e7e12fa7b9f850596e7e12166b9f8b9a855b2973f176539cfc5824a73f0b450a8f58e7e107a439f8ade9f67e3dfe5d9f84df9b67ede3e4d9fb3b79d67e29e2559f8f499967ef13e459faf4f9e67e2e76599f8f9d9a67e1576499f8bad9c67e11b6519f84ed9867e2ff6419f85039fa7e18ce4beeaf4fc3004dd3f0a89274fc2624ed3f0a092b4fdaa7ccd3f175b234fc2f6cf53f0c072d4fd8fe42a216a9f860092a7e16b6729f8bfd94a7e3a82629f8ee090a7ee3fa7c9f85039727e3c0e6c9f846d9327e13b6749f8bd39527e2d8e649f8ae99127e3f5a152cbc4fc7d94b13f1fe5344fcc944913f5803384fc5aeca13f09bb304fc5d6c813f1cdb3f8fc301cbe3f1ffb25f75bc7e2eca4f1f8fb29dc7e142a571f8ef299c7ec63e476ea38fc3014dcf97b1f854496c7e2ee26b1fa8dc92c7e2eb6731f85ed94c7e174e441eb18fc7d94863f14f13e8fc7a4cba3f16a5368fd63bc9a3f16bb3a8fc26ecaa3f232d328fc5d6c8a3f1cdb3c8fc2f6cb23f173b348fc59ec923f0c07388fc2e9ca23f1ffb308fd107c823f760b3f0fc281419095e1f8bb29b87e3eca4e1fbdb79d87e18ae561f85db9987e3dfe461f8bfb9e87e137e5a1f859f9a87e3d164a1f86129c87ec3de521f8bad9887e17b6421f8b9d9f07e17765c1f86039b07e174e4c1fabf79d07e142a541f8ef29907eaede441f86009e07e2c12581f8ba99a07e7c06481f85449c07e2ba6501f84789807e105a401f8a889ffbe3d425fef8b509bfbe12da4fef8f229dfbedb4a15c6abf7c5d94cfdf7def23f7c26ecf7df1cdb2df7c7fecd7df476f25f7c53c4e7df1e9329f7c574cc7df088521f7c5d4c14097def8600977be3b126def9928937be6eea75efa4f7957be141265ef8404917be3e1279ef8a88967be2f9269ef8f608e96a93df0a8938f7c53c4a3df626f28ce587be16b641ef8b5d9fbbe2ff65eef99289bbbecede4eef8a789dbbe3d2656efac7799bbe85de46ef84429ebbe140a5aef8b049abbe2ea64aef85449cbbe2ba652ef855d98bbe13b60c66a177c7624f9df0a072e77c581cd9df08db2677c736ce9df1f3b2a77c7eecc9df37752277c2a24f1df5e2f1528563be3b1268ef8bb2923be3eca70ef8f52943be2f9260ef8404903be15127f6f855d97dbe13b66f6f863393dbe2ba6776f8ba995dbe168a0a1eb3b7c5d948edf08c504775edbe3eca5b6fa1b79adbe11ae4b6f85079cdbe15ce536f8f4598dbe2a8a775ca1b7c3004fadf1f652eb7d95bcdadf0c4126b7c5d5ceadf1e8b2ab7c3094d1f9656f8600915be3b12796f8fb2965be94de696f8f45925be184a716fbbae945be2b62616f8ed8905be3b027e6f8fc0979be116e6e6fa337939be2d12766f8a88959be17b6666fad379a53a8cdf173b3d37deff4b4df175b3537c5f1cc2794a6f865f9c9be12ee526fa3d785efac4df0c012137c7624f8df1f652e37c5dc4d8df08f12637c5f24e8df16652a37c7c54c8df0a872237c7a1cf0df175b2c37c736cd0df0b5b2437cb06ce0df08bb2837c7504c0df16a117ba501be2d767faf84dd97ebe3b766faf8bad93ebe39b677af84ed95ebe114e67af84139c4828f5f17653dd7c7d94b75f0a4d35d7dbabc975f154539d7c2d14a75f08c531d7c547c875f16ef3ed7c5824bb5f14f136d7cd69c9b5f49af3ad7c2a24ab5f1fe532d7c28548b5f32513cd7d79e4b35f4da534d7c758cb64949af8fe99c6be2e7651af8f9d986be2eb641af846d9fabe3ace5eafba929b8badd5f1d892757c7d94ed5f16152b57c5454cd5f17152357cf804f55f2fed2d57c299cd55f16672557c799ce55f09672957c5d6cc55f08db2157c736cf95f09db2e57c5cecd95f0bbb2657c31ece95f15472a57c271cc95f1da72257c536cf15f1dbb2c57dc2bcd15f5e2f2457ca9446b4d70af8600942be3b1260af8fb2902be2ee27f2f847897cbe3e126f2f8be493cbe3a82772f8e6e95cbe1942672f8f9a91cbea78a7b2f8ac696cbe79126b2f8ab692cbe2cca732f85318734aa65f0c013197c7d94865f16153e97c5c54ba5f3e013697cbfb49a5f0a673a97c799caa5f35a73297c5d6c8a5f1cdb3c97c2824b25f173b3497c301c925f14db3897c7feca25f71fd0ea0584be29a2412f85c887a02fc5f4d250b5d578be3f3a7f1cb717c31cc9c5f08d311875d8be3cca734eab17c3004cc5f083d2317d9f3cf45f09392d17c78e4d45f20852517d50bce45f175b2917c2d6cc45f157b2117d0634f85f76e12e17c7504d85f1cd92617c3084e85f1783053a550be3eca642f8b9d910be118e782f8ee3960be1312682f8a74920be3ed2702f9a9698692a05f14f13017d9f3c805f51e13fe7c2d6cbf9f14db37e7c5d6c9f9f1cdb3be7c5cecaf9f09bb39e759f3e16f647cf847d9ef3e2eb65bcf8b6d9af3e2d764bcf865d9cf3e64a20988a9e7c293416bd63cf841390f3e6aca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6818a72a9a0639cac68185a2a1a062a3efa818f18aea06b0cada818626a6a062edaea818fb6aaa062f7eca818b04a2a0629e2f281a997aca066b4ed281d140a4a06142ae2818e8a9b6fb45031f656140c2a250503173b7e40c5d6d7903a4816e40c2fe53903086f7640d9725590340dd6640c752d19031f4b7a40c762d69030c4b6a40c5f2d29030c5b7240c546d3101a4818fb2b12063fa68481b2b7be20616eab881a0afb6206134a6e2ecc40c7d95d1030bf95440c21bd9103573b4440d9725e103497b5840c752da1030b4b4840c5d2dc1031d8b5040c5e2d8103084b4040c792dfe0316cb5f80c78adbe030bab4f80c2dadde0316eb5780c746d9e03089b4780c5e6dee031d5b5b80c23adae0308ab4b80db645ce03c7015380d26bc197dc7018428a1c077602fb0184e88e0f376031fdd6d80c55d536037e6d7580dccccae59ab018a7894cbb960327fd0fb262c063ecaf3018fffacc06169ed3018f4582b3b2603613d7180c5afd460317c76180c7a4d060314f17e80c5d6d7a0308c7049677406ec160a84ce80d3275da031de519ed6b4061802cd018ec4a34063c82f50184a0ad4062b62d5018ed8a540708020a88f280c2aec1511a5018600b1406107a850184cabe406172ab90185c0b64063b7a9901bc3c87d7bd2031e935480c53c4bd3dc901fb00a2406b0caf1018fb685afb620374656880f8404116d91018bc7b84063eda5864d080c7f9582030a154080c7455fc0332515f00d600dbc031dbb4f00c276d5c01ee018ff8821135c03096715757380614121d40c700c25348f21f6018a789a1936c0317532cff75806174e96018badb980614cefa00d300c5f1d8c030a672630618062b8236dafd00c300574031d896d00c7f4d3403377b7500ddff5540338ad6500cc9ad14030ba77900c5e9d640308676900c5d6d240308db7100c5b6d4403087b6100c5fed04030b677e00c281d78031d676e00c7f6d380371fd7600dbaf5580315116600c31cd18030ca17a00d4f14aaf1b4018533b50063cce94018badb900639b6a40185d3b1006104e77fcc200c5cedf0030abb5c00c5d6db00309db4c00c5f1dd0030a675400c319c98c1c8018fb2a2006e39ef0018e8a9c3fb60030c016800c762520031f657000c5c5540034bf96000c299d00031e673fffc259cbfff175b37ffc736c9fff09db3bffc5cecafff14db33ffc76ec8fff28f526ff5effe18025bff8ec49affe2f8e4bff84139cffe144e53ff8bad98ffe39b643ff84ed9f7fe2e765dff84dd9b7fe3db64dff8f449d7fe131255ff85b8997fe3ee229b8a2ffc23142ec979ff850e9bbfab3ff6d7f373e5a7fe3fa649ff85e99c7fe29e651ff8bd2987fe2f2641ff8bb89fbfe60561e2caf7fd55bc3ec96eff8fb293bfe107a76ff8fe995bfe144666ff8b1191bfe176e7aff8f7f96bfe3d166aff861292bfee9fe0ae2b97fc7d94a5ff083d317fc7f4c85ff16233e7fc5fdcb9ff1eff367fc7a2c99ff0c253fd25d3fe114e54ff8553993fe2eb644ff8e6d9e3fe16b658ff8b5d9a3fe51ea48ff992897b02e1ff357b2b0d543fe3b1260ff8fb2903fe3b8a2a0ebfbfc313444515f7f84009bdfe2b124f7f862d9ddfe2cb6577f8f2d99dfe3b16477f84259edfe2c965b7f8ea59adfe3f164b7f86159cdfe1662537f9fda98dfe2e62437fb09782d22faff1d8b04f5575fe188a6d7f93938774a9aff083d3abfc7c8caaff0ca33c05595fe15da5864a2bfc3134bdc9797f8fb2965fe3d26697f8be282f4a92ff4fa128905c5fe109a6e32a8bfdb2ac2dfd617f9f00905fe14ce7e7f8f33979fe2eb66e7f8e6d939fe16f6767f841394782acff1e77333fc5bb43ead467f8bb29e9fe2b9e5a7f8afc992c2d4ff0c01253fc299ce4ff175b293fc301cc4ff0a85213fc2214f8ff15c12e3fc7504d8ff0aa1263fc5a84e8ff1edd2a3fc299cc8ff1667223fc799cf0ff175b2c3fc236cd0ff1cdb243fc231ce0ff1f67283fc541cc0ff09c7203fc7fecff7f77bf2fdfd1efcdf7f0a0527dfd500c131577bf8fe995efe16e667bf8bb9874b28f7f1fd33ddfc7fccb77f17f30ab65aefe18024bbf8ec49cefe141253bf840498efe3a8243bf8be49f6fe3f3a5dbf8f289550adb7f1f6526dfc25a4eb7f1fe52adfc2ba4cb7f1f6922dfc53a4f37f32512cdfce99cd37f16bb24dfc7aece37f09bb28dfc56ecc37f1dbb20dfc5d6cfd7f08db2f5fc736cdd7f16db275fc276ced7f083b2b5fc5ceccd7f167b235fc27ecf57f0c072d5fc231cd57f1dc7255fc549ce57f08a7295fc559cc57f0bfb215fc271cf97f17672e5fc536cd97f1ffb265fc7bece97f09672a5fdab7cc97f1689225fc2184f17f28f52c5fcdf1cd17f0c4d245fc5d94e17f40bf285fc79dcc17f1ec50f6b502fe4b967f3f8fff97cfe967e6f3fb91f93cfeea7e773fb19f95cfe13fe673f8ea791cfe3f3e7b3f847f96cfe3bfe6b3f8e7696192967f1765399fc2d5ca67f1ec50ef358cfe107a433fb21f9f4fe2f7a5d3f84de9b4fee47e4d3faa9f9d4fe3a3e6b5eaa9fde824ca7f1765229fd64fcf27f1ec504af564fe3fa6693f9a54924fe17fe713f8bbf944fe399e613fac32904fe86de7e3f85ba978fe4e1a6e3f8600938fe2b26763f8542958fe2b82663fbb05918fe3a827a3f85a8968fe15466a3f95c7928fecb822eaab91fc5d94a47f0c2f311fc573c847f162f3e1fc54bcb87f0b2f361fc2f3c987f160f3a1fc7c2ca87f1ced33a7590fe1802443f841e9e0fe3fa6583fbb6f9a0fe12fa483f8ec99c0fe150a503f8442980fe2b82403f8b4c9ff7e17fa5fdf84fe9bf7e10064fdf85029df7e3a8257df8e9c99f7ee29e47df8b719ef7e3a5a5bdfaf319af7e2c424bdf8f509cf7ed6be53df864e98f7e739643df86399f77ea2825ddf86069b77ecbbe4ddf86179d77e165e55df8e7690d3acbbf793922efc73b4f3bf16ff2cefc2ffcd3bf177f24efc733ce3bf211528efc21bcc3bf0cbf20efd38b4fdbf310d2f6fc2144ddbf244d276fccf343bb976df841e95b7e3fa666df851191b7e2c46) (ReplayFast.packedGroup 6 0x58656650fd28519430a4d054b7d2862ecab4a18fb2b5287c20294a1af7fb9286168aa4a18e8ab12862fca84a1f390be286149ab8a185f7b6286cd321e3ecc50c5d95d143c8a15450c2d14e5fdc8a18600a22863ecaf0a1fce0ac2871b82d0a1ac32a4287de42e0a18ac0a82862f02c0a18626a02863edaff21af0fafc863d2edf218e8aa7c87c8822dd2f790c7d955e430c4d6790c7db51e435e1f7b90c74556e4317e56b90c30552e43c7217390d46754e43c9810eb771c8708028721d6c0bec879f021e3edd90ef085b6430b8d4d90c5935d6431d895590c7f4d9643f2214590e4c85e64395215990c5495a6430b2548e064c863b12e3218fe9a8c86163ac3218f8ea0c8614fefd218bb7af486f892dd218fb6a748616daed218b5fab48629e2cd218f49a3487ec02f5218496ad486c27ad5219e558231b2a431e317290c5fb54a4317656290e44850a430c577c90c2edd724308ef6c90f8405324309bf7490c2d15524314f16490c7a4d12430a1f7890c5825624317536890d42442ba591218bb2b84871c42a12185ebb04871b828121f080bf886c27abe21845bb7886168a9e218be3bb8863d26ae218febb38862ea65c02c710c5d95ec431f655b10df125ac43e1014b10d7bfdcc430b455310c74558c430c154310c738df443aa215d10c305db4431e974d10c585dd443840152206a887ab02ca21c200a2887d202ab80f910c7d95644308976910c74dd24431f1f7110c2b7d4443096f6110df12504430b6d7e10c7db5a481bc21f4e0b70863c629c21865abb0879842ac218f8fb690398431d894610c7f4de843b8215a10c2c75a8431f1d4a10c29fdc843176f5210d61958843e1014210f0105f0430b6d49806e0863ecad8218fe9a6087c042e8218fd9aa08618aec82185dba2086175ef02185fcac086b0cad021f080a408616da639ef010c30054043f9c16010e0f05004315437fe0c7d0d7f83613d6fe0c5f1d3f831fc777e0c209d5f830c2767e0c5d6d1f8308db7be0c736d6f8316db6be0c2f6d2f83173b73e0c59ed4f830c0763e0c75ed0f8315077de0c26ed778308076de0fda053783cbc175e0c760557831f8142a072f063eca8bc1cee0bcf063ecab3c19928b4f06b0ca93c18626b8f07c202a3c1c0a0b0f0617f2775cc1e0fda05fb831f655ee0e3705bb83b5c14ee0c7f9ddb830bf956e0d61959b830c4d347e637063ecaf5c1cc2082f5b6b831f656ae0ebe052b83172f72e0c2fe54b83586562e0c31350b83e101340e7e7063b12b9c18fe9b67062a4a99c18592b8703d3831d8954e0c7f4d93830c7944e0e3b05e383152558e0c2c95a3831f1f48e0c5e7dc383166f50e0d61958383e10140e0c2db5fd83169f5f60c53c5bd831e934f60c97f5dd8308855760d84f59d833cab060363b06107af6c18fe9adb075e82d6c1863ea5b062c46e6c18bd9a9b0618aec6c18477a1b063c62fac1908aaeb073582dac18b619e7fb358317657560c7d95558358656560c31351583e1017960c2db56583176d6960d9725258317317160cc835458309bf6160c752d05830b4b7e60c5d2d79831f4b6e60c53c539831e937660c539559831ce56660c2d1519831d8b7a60c5e2d6983084b6a60c312d2983573b7260dfe9549830a1f6260c792d098316cb7c60c5f2d71831e2b6c60c2ead31830b6b7460c5bad51831d1b6460c226d1183179b7860c756d618308eb6860c22ad2183151b7060c210d418316096060c5d4d0183c7017fa0c574d7e835e1f6fa0c319d3e831d1577a0c276dca01af418ec4b3d06107a8f418fe9bdd078482b7418b61b5d062a8697418fa1b9d07b482a74184beb1d062f8e87418fe3bed06104ebb418613b6d062eb69b41846dbad0639b6ab418b6db2d0617b68b418b9dbcd062cf6b3418603b4d06118e93418ebdb8d062a0ea34184ddb0d06100e8341daa0bf506163abd418f8eb75062ede9d41ac32bb507c202ad4185b6b35062d7e8d418a78bd5063d26092cdaa0c3005aa831e314aa0fe505ca831d8152a0c7e058a83f68142a0c54445359f9418bf6ae5061802d9418fb2a65074282e9418ac0aa506182ec94184cca2506b0caf1418626ac507c202d141b47ea45063d2ee141860abe9034283325140a07050695f243f8c0a0c5d95fc831f655f20d6195bc830c4d4f20f8405dc83775d5720c2d159c8317e54720c3055ec83d6415b20d1c7c18ddd641bdffa5906ec16e64190c7a9907f482c6418bf7a19062ea632ecfd20c53c574831e930542769063eca9a41844bba9063a6eaa41856fb290612de8a41ac32bc907c202b24185b6b49063ebe9241d280b8906142aa2418e8a9e27b84830c014120c7625f8831e315e20f1105b883a8414e20c5905d8831dc95620c5605988317814620fda05e8830cb55a20f8405a8831e974a20d0355c883694f0a886910629e27298e220c762508831f657c20c272570830bd76c20fda053083ad017420c28556201a841f020b210615be884184b7bc107ed02b041c820b4107c202a500c820e84043ec9e041cfc0a81062edec041ac32a010616dac900ffc0c5d4d7f0316096fc0de3643cd99f81eac0bbe06eaa2af81fbc0961939f03377b47c0f5804eff9f7818fb2ade0616dad781c200a5e073702e7818ff2a9e06142ac7818e8aa1e0674cefb81ac01aee0691c2db81da008d7eb3703ad8175c0c7db557030c0165c0c5d9517031f6579c0c3135670368fd69c0c2d15270317e571c0c5fbd4703175361c0c58250703561b7ec0cdded7b035fa96ec0c2a253b035acd76c0c5a84ac41ad818600b360659ca8d81bfaabd60629e2b581c3009d53bab031f654ac0e6605cb03586552c0c31358b030b6d42c0c7db5f303519d5cc0da3f5b303e9810eb766606143ac800f4c0c7455530317e564c0c5d4d1303160978c0deff4f63db1818fb2b46063a2a9181a0378c943c3031fff50c0c58fd83031f7f40c0c5d5dfd0316ef5f40c77fdbd03155f4f40c7bfddd0309775740c5ffd9d030cb54740eda05ed030b6d2c326da062ecad6818fb2a5a0613ca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90110ee76bc461002cf118ac4a3c47f622f7118440adc463a22d7118588a5c462e22e7118f88a9c461122c71184a4a1c4611ce87e0fd88c5d957623467f6d88fac45362315f93c9c7ac4616eeab11f988b2c462c1e8b119bed9e4e3e62317655988e4045a62391114988fb445c623b0115188c7f3d86230a4d4188c972dfa2321155e88cf5a5ba235d2b4e88daa1c9eeded118400ab4462ecacd118feea3446f59ef511b0e7ad4469de2d5118aeaa544612bae511e208a94463b6ac5118bdaa144614aaf9118b2aae4463d7ad9118b01a644652b6e9118f40aa44615a2c9118598a24462e1af1118af2ac4462dd6d1119d509ecab222317657088f204542237acf6088d873d02234ef17f08f10457c2309e57b087784616629e118f2dbb84615a2ae118b25b38463d028e11861595523ec2308015b08c5625ac231fdd4b08d74adcc237b2b5308d0b3d8c23161b4308c786df423091b5d08c762db423178b4d08c212dd42317cb5508c2dad942316eb4508c27ade4231deb5908c25d5a42335b54908f3045c42316b55108c775584230bd54108c7af5f8231e815e08c2df5b82362694e08c2f35d82315315608c79c49821cc118400a30463fbaf4118edaad04672aad4118b2aa50462c06e4118f40a904615a22d40e208c5d9508231f957c08cef6d70231fb56c08c579530237e217408d833d50237d7f0b0d720462eca8811baccbc0463f9eb011b719b404613caa010c808c5d95c02315f92c3268046c31270cee008c2005002317657ff0c7f757fc30c956ff0c2a553fc3169577f0c7a555fc30b1767f0c7c5d1fc315377bf0c747d6fc3171f6bf0c5b7d2fc30af773f0c2f3d4fc321b963f0c5794f27187e1842490bd3f7c3169f67506ef87d7c2dbe18573a6f8639ee62b2f5f0c7d9557c30ae965f0c284517c31d8979f0c7d9567c31fd369f0ccf4d27c3152571f0c749547c31d1761f0c7c5507c32b037ef0df2843d0dbde185769986bbbc308994ef0c25643a81ede1daf0ab786e436cde185bda378611f6f5e18badaa7836bc30b5b6af0c536d2bc3175b72f0c736d4bc30ba762f0c799c98c185e18bb2be786114ab9e19b33b678647d699e18a91ba7863a462b9ad4f0cf0b54c01c9e18ed089b6313c3093978f0c78e563c30c992f05747863bda81e0c8f0c7625c3c30b6550f0d171583c30a690f46607863fa6fee1843aafb86170edee18fc3a7b86108eeee18badabb8639b6cee18b6da3b8614cef6e18553adb8610ce7160eb70c7d952dc30c257370c209416eda6e19ff5859138dc365c94370dab5c81b9fae1856caeb87f2c2dae1f570a6b868afe1cf6f570c7ffd55c3d2e16570f338515c31f657970c7a2d65c33595050774b87c5c292e1a2bf8283bc5c315455170ff38585c3457f0efb60b862a8e1e8cfe70f738579c3457f046b773863ffe9ce1fb40bb386b0caace1c670b33866b2a1ff6c670ed385e9c3c5616a706d3868afe0c0eea70f138529c31f6d7270d850d49c3856146b071387f1c284e1a2bf875dbf1c317655c70c7d95b1c31f6d4c70d850dd1c30aed5470c313591c3176d4470c2b9de1c316f75870c8455a1c3413d4870cc425c1c30c155070c2fe581c30ba74070c5e9dfec317775fb0c5d6dbec308db4fb0d9725dec340dd57b0c759d9ec31d4b47b0c2d2deec3174b5bb0c7d2daec31d8b4bb0c5e2dcec3084b53b0c312d8ec31e4b43b0c5b2df6c317cb5db0c78adb6c30bab4db0c2dadd6c316eb55b0c746d96c3089b45b0c5e6de6c30c5b59b0c756da6c308eb49b0c22adc6c3151b51b0db64586c314e541b0c7395fac30b455eb0d5cedbac308f74eb0f1c05dac3175356b0c7bdd9ac352ed1187635862ecaf5618b62ad5862deed561b09ea55862f8ee5618bada9586174e4c5ce2b0d95fc2fed85619aca875dbf2c30c015cb0c20f5b2c31d094cb0d17fdd2c3cb0154b0f598592c30be944b0c2065e2c30b0f58b0c2b3da2c38b0148b0e8585c2c30c1d4880685862ecac16185a2a05872202fe618a78af9863d26de6199fea7986190aee619de68574b5cc31f0f6730c7d951cc3b6017b30c77956cc317e52748759863eca9661841eb99863fa6a6618fffb1987c3028661f630be9861826ba618509b69863b669a6185d9ba9863aaeaa618b3bb29862bfe8a618577bc9863d16b261ac32b49862eca926185b6b89863edaa2618ae9b0986177e826185a2bf186174ebc618633b718629e29c61a34c8247bd8c30c015630c7d9598c31fff4630f7685e8c316575a30c7edda8c3085f4a30c2f7dc8c31e7f5230c53fd88c314ef4230fce85f0c316155c30c2c55b0c317154c30d2fe5d0c30a675430c799d90c309674430c5d6de0c31cdb5830c276da0c30bdb4830c5cedc0c30bbb5030c301d80c31d474030c536dff431ffb5fd0c76edbf438ba14fd0e9e85df434d2157d0d61959f43e10147d0c2db5ef4315bf5bd0c53c5af4337754bd0dc7f5cf4364c1054469e863ffec7a18f6ea1e86c806fba18ea6aee86b0cadba1f080a6e8616daeba18adfaae8629e2cba1b5df82a2317430a1d58007ce862ecab3a18fffb4e86b0ca93a1f080b8e8616daa3a18adfb0e8629e283a18f49bf686168abda1f8908587bbb431f654ed0c7a2ddb43bb2156d0c32d59b43ac2146d0c7f4deb43e2a15ad0c550dab431f434ad0f6a85cb43a9a152d0c7ecd8b430c5742d0c2eddf34308ef5cd0d6195b34317654cd0c2db5d3431f6d4c906a686c27ac9a18be3a26863f8ef1a18413ac686184ed1a18bada468611b6e1a18e6da86862db6c1a185eda06862e76fea18b3dafa86180edea18ebda7a862a0eeea184ddaba86100e8ea0e750c2db4bdfd8ea1fce0bda86b0cab6a18600b5a8616da96a1fd50b9a863b02a6a18fc0b1a86535a86a18f1885443f543cbc15d50c31e57281daa18ec4a6a863fa6eaa1858eaaa863e3acaa1853fa2a862edef2a1b09eaca862f8ed2a18bada4a86118e9d40f150c78c5454308516150e8105054317ed7e50e628579430b8d6e50d61253943f9c17650e37055943) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d976698c32dd1a6316b77a98c7e3d6a63099f6a98c237d2a631fbf7298c25fd4a631f6d6298c31350a6309dd7c98c586d7263091b6c98c762d3263084b7498c562d52631d1b6498c25ad1263a1317898c30bd626308256898ec345226315f77098d8cccabd5a131b538b04c75922670ac098c3135fc631f655f18c7f75bc6317d34f18e68c5dc630abd5718c5ccd9c631e574718c555dec6308775b18c29ddac63165f4b18c75fdcc631f6d5318f68c58c63080f4318c3095f463b0d15d18f73442a5dda318a7090c5334631f657518fab4554631d096518c53b51463a9d17918f88c5646392316918c2095c06192319aca87b5bc463d0315118c2005846315894118c5d95f863d4315e18c2205b8630c814e18c2c45d86317115618c2245986309494618c5e5de8631de75a18c2b8499e9d431dc18a50c63fbae4318be9a90c6117ac4318459a10c62c5ef831857090c53706355eb6c18d18d53063cc917418c2005506317616418c798510630ae17818c583d60630bcf0f40740c63eca90318412b3743c06308015018c56258063cdd14018c5ac5ffa31eb15fe8c26c5bfa30a494fe8c5925dfa30c3757e8c26dd9fa30b0147e8ebb45efa3c6d15be8c2185afa30b374be8c5c25cfa309cb53e8c572d8fa31dcb43e8c762df7a3178b5de8c212db7a3094b4de8c316dd7a31deb55e8c5d2d97a3091b45e8c90d5e7a34f7559e8c5f75a7a30bdd49e8d2905c7a30c9d51e8c293587a3099141e8ddd85fba355c55ee8d57cdbba3080d4ee8c2f4ddba3179556e8c244c1799cdd18400a37470ba2f5d18473ad74615aed5d1851ba57462a6ee5d18edba97479922c5d1a3b9af7830ba3c1d17ce8c218573a355eb6ce8c562533a3094974e8c245c8919a9d18400b27462b2e89d1855bbc746109eb1d18f4fb474629be91d1863fb8746862aa1d1e64891dcb83a3aed140e8c5625fda3eed15f68c2525bda309174f68d94cc8919eed18a70957ab5da308016768c56251da316b17b68c26c56da316496b68c30dd2da309b77368f1b454da3cb91059b71b46153a86d18fcabeb469072bad18ae6b6b46486a9ad19954857abd5a315895568c7d9595a3ecd14568c2ac5e5a30a495968c5925a5a314e74968c30ddc5a30ab75168c7d5d85a30c254168c7db5f9a3b0d15e68c7b5db9a32b274e68c73849c71ecd18fb2ab347f1a2ccd18612a3347adc2f4d1857bad3463edad4d18abba534639cee4d185fba934629eec4d1e648a134759229010fc68fca4571a30ad96c68fa34531a31f6d68687a3463a22a8d18473b2346122e88d18acbbc34639ceb0d1a1fea2643a1a3fd914868f2945c1a3db515068f3d4581a39f514068edd45fea3084f5fa8c7a7dbea314df45a867d4613ceef518a8babd463e2e8b50e7a8c2b5d1ea30a377ba8c54dd16a1b751fda8b5d478ea29751a1feb9d46144aa7518b8fa2d438ea30af743a8c53dd16a1fb518647aed4687fa1576eda8c215d36a31db775a8c2e7d56a30c7f65a8d0ff417ed8b518ec4bcd479922b351dea8b4d463d92935184e4b8d4611aea351ce28b0d4767228351bacc85cdbfaa317fd0f6a6f5461802dd518ec4a7546107aed51c328ab54712a2cd518648a35463d22f5518ae4ad5462b02d551ce28a55476722e551854ba9546149ac551bbb0a1546cdc2f951aaf9ae5467db6d9518653a654617a6e9518bfeaa54611b6c9518ec387b5312a31e3178a8e714562a3b39168a8f054522a31cf770a8c327d42a3aa511be3705462eca8151a1febf9463deebe518526b7946f41e9e51a406bb946a38aae51b370b3946b1c28e518453bd94613f2b6518badb5946422a96518e7db99463bf6a6519eb4b1946d5ae4e16c328c2e5df4a31df75d28cdf1db4a39c514d28ece45d4a3153f5528c2934b7adca51ecc8a29470722f251f2c8ac94748a2d2518a6fa494618fee251e648a89462ecac2518f18a0946422afc519eb4af14613f2dc51b543903db38a308017628c5d9558a34ef16628d873d18a37acf7a28fb44568a3c4116a28fd84528a315e57228f78444869a451fc28b114610ae845185cfa5643f0a31d895c28c5d95b0a3cc914c28e6a45d0a3ff915428c572590a30ae74428df73de0a309395828f0145a0a34ef14828d873dc0a37acf5028fb445fc21c051d9c8a0147a7220a96ffc8c76257f2317656fc8c7f4d3f23e79177c8c74955f23172567c8f1e451f23b3917bc8c327d6f230a4d6bc8c972d2f2309e52f1b79e471322a791f5c8b1e469de28791b0e7bee46f59ebb91f688b6e4788229b91908abd843d723b39155c8c7bdd97230a4d45c8de83de723d391049c6ce47a0221764e9c8c293527237a0f71c8d6385472355f361c8f6a446b318391f6c887623fb231d895ec8c2185bb23d9914ec8f3645db231ec956c8c2725a321cd91f2c8a36478b22f591842bad646173ed591863fa564713220bf6f2c8c545d4b231e9f7cc87164799228591cd48bb243f3230a255cc8e264429edd99184f3a664615aee9918647aa646109ec9918abba2646fb9ef1919accac6475d220938e8c8c235d232329ad70c8df73d4323173b60c8c2aed032335997f48c24e57d23175b6f48c276d3d2317c77748c319db521ae918600b3a46c79e8e91ed48bda46174eb6918633b5a462eb6969184edb9a4616b6a6918b5db1a46157686919928bea461312ba91e4f087a23b523668d041e66a463e2eea918a9baaa462e3eca918a6fa2a468d2e0af6f948fd24565231f6d6948f8a45252338a1514878a4639c21de6d148e0a4585231ce10ae760a477922fc918e70858bb7923cc916e48fb24539231ce10b077b2469c060800d648dba941001cc918fc5a3246fd125d2afa48c7db56923f8916a48c565d2923084f7248c7a7d492314df6248c31fd0923901105177e2463fbab8918be9b6247802298918f18ba247fe22a891865eb22462f8688918fe1bc2461846b0918459b42462f2e9091842bb82463b6ea09185cfb024612668091aadd82fdbfe23af115f88c2895be2309174f88c323dde23) (ReplayFast.packedGroup 6 0xee098feeab8262fa6ce098598a38263a96f6098ba5ad8263e96d609a888a58263b16e6098425a98261896c609852aa18261756fa09860dae8263a36da0984b5a68262a36ea098f5eaa8262f6aca0985eea28268622f2098f81ac8263a06d2099a6682373241309d17104d2cad44130b316104c5d2d041351117e04c212d78130a556e04c25ace6119c098400bb0262b12ac09dc04b302611028c098640bd0261622b4098b88b5026112294098aa4b90262f2ea4098ef3b10263eda84098bb2be0262bf2c1f0dc04c5f4db013d0094c04c7ccdd013162f5404c7db5901317654404c57e5e0130c4d5804c7384a1add00992e5b802320130c4d7d58780275fe2a00985e7b0026185e80098b07bffc63edabff18626b7fc799229ff1ffd8bbfc7d9226d8ad7f8c7db59fe397f147f8c7e3defe308df49f86dfc6189ad7f1a2bf958eb2fe3080173f8c7f754fe3d3f163f8e4fc50fe309e97df8c57a577e31ce16df8c576537e31f2b75f8c22ad57e31d8b65f8c212d17e30c5b79f8c90d567e30c4d3d2774fc639c24b4ec9f8c7385c201e3f18fb2a8fc7b9e2c3f18b7ca0fc63a2afdf18bf2af7c6182addf18f0aa77c63ff2edf185fcab7c62b12cdf18fb6a37c74be2f5f1c2f8ad7c61492d5f18f6ba57c6189ae5f18e709e4e34be315cf62f8c7384e29d85f1ccf8be7c63caeb9f18a97b67c6189aeaf0ccf8c2005d3e3158954f8e7bc593e3088144f8c3205e3e30b1158f8c5c45a3e3089148f8c5525c3e3179750f8c779d83e30c4d40f8c7385fde31d315f78ed1c5bde3211523ba67bc79de2eef18fdfabbc6189aaa70e778c7f751de3a6f17b78c22f56de30cbd6b78c58bd2de30c4d7378c73849c9da6f18626b1bc7992286f1ffd8bebc735e2baf1d578b6bc67142c070cd78c583dd5e31ce122ac6abc715e2caf1f648988eb15e3d7713ef57cbc62c3ab2f18acbb4bc6156e92f18427b8bc63d3ea2f18a6fb0bc618fe82f18ebfbf3c6145ebcf18e70beb83b9e3a3314e78c2db5d9e384f15678c587599e31d7f4678c5fb5e9e31df75a78c313553a1d4f1841ea53c616f6e4f1a02787deb49e340b90600713c6d7f20c00c278c3135f1e3a0f15c78c2895b1e309174c78c30ddd1e30c8f5478c5c7d91e3099f4478c2e7de1e3165f5878f3245a1e3ec914878ef785c1e317ed0e7b683c72ee2c0f18558a03c611ceff71856bafdc6146edf718a9ba7dc62d6eef718edbabdc614eecf71e648a3dc7d922f771def0addc62fda08d6ebb8d1dcc10019771f9b8b9dc63a22a7718a73b1dc613ce87718a8bbedc63e2ebb718ecbb6dc610ae9b718aabbadc79922ab71f648b2dc77bc28b718bf682b9be6e317d359b8f71c5a6e3dd7149b8f95c5c6e308b351b8c26dd86e3162f41b8c7385fae317655eb8c57e48ab1dd718400a75c62b12ed718fb2ab5c63e02cd718aa4a35c63caef571f148ad5c6e8e6d5718612a55c744621ce6f2b8ea9c54ae3e97162b8c78dd0ae31d1f7cb8c5f7d72e30bcf6cb8ffec532e31ce160387a5c62b12a971c4b8b25c62c92bcd0c4b8fb9c5e2e3867158b8e69c5a2e3a17148b8c7385c2e3467f4808685c63f9ec1718ae7a05c79922fe71f648af9c77bc2de7185bba79c63c62c310f738c7e555ce386716738e69c51ce396717b38c573d6ce3cc916b38fb245796196718e70b99c68cfea671ffd8b19c6c3124b90c338c223df4e3160f5d38c7385b4e337db22ac669c62fa6ea718b99ae8c354e30cb76538c7e3d14e308df7938c25fd64e371096938c30bd24e3161b7138c246d44e31d8b6138c212d04e3158b7e38c746d78e3096b5098771c63eca9c71856cbb1c6104aac71a34bb3ac398e31d8b4638c562dd921f471f648876d368e30a9d6a38c7e5528e314f57238c7dad48e308eb6238c762d08e3178b7c38c316d70e31e1b6c38c90d4fc419871921a98aabd0e31fdd5438c7ffd90e31f954438ef2c5e0e31fb55838c24f5a0e3173d4838c250dc0e30c9b5038d9ccc1535c0718400a01c7dd621fdcffd8c59ad7f63312b1eb477ec62eca9fb184fcbbec6422aafb19eb4b3ec6d50e7976c7d8c3005ef63083d5bd8c7f4daf630a4d4bd8de83dcf6355f353d8d9b858f63edb143d8c229df7630ca75dd8c7f85b763175b4dd8c236dd763359955d8c24e5976317c745d8c299de7631e4759d8c569da763089949d8c3085c76317c151d8c2a658763097d41d8d35fdfb630b835ed8d3ae5bb6324db4ed8c23ccbe31edb18600ab6c63b12cdb18526a36c6f41ef5b1aaf9ad6c69b4ad5b1b370a56c6901ae5b1ac92a96c68f22c5b18453a16c6194ef9b19be3ae6c63a82d9b18bada66c611b6e9b19accaa6c61272c9b18ed0a26c62f8ef1b18533ac6c61876d1b1859da46c63b0ee1b18f23a86c62b4ec1b1a650a06c6ef92feb1a55cafac69afedeb18f78a7ac6938a6dc0f758c32555d630a950eda73ac7a6628eb1dd58bdac7e562b6b1b299b5ac68a6696b18a70b9ac615eea6b18abbb1ac617ee86b18a7bbeac79922ec90dd58c7f75b56317d34d58c2af5d56317335558c795d956308774558f68c4101df2b1fa58acac615eed2b18abba4ac639cee2b18faba8ac617eec2b18a7ba0ac79922fcb1ee58af2c738a2b390ee58c5d9539631ef77658d4bd5596309f96658c845519633d69298b7d2c61002b4b18ac4b52c63fba94b18be9b92c63fa6a4b1d998b12c62d0284b18b58be2c63d62b8b184d8b62c6149298b18b24ba2c6136ea8b18580b22c62e1288b1e368bc2c61396b0b18ee5b42c6179690b1859bb82c63b16a0b18425b02c6189680b184a5bfcc618d6bf31862db7cc62e969f31848dbbcc62ad6af31921ab3cc69eea8f318beebdcc617bab731a520b5cc6193a97318b4eb9cc61322a7318526b1cc6cdc287318559becc6114ebb318f79b6cc62aba9b318badbacc614ceab318639b2cc619468b31bef3bccc62f2a740cd998dd1ccfb55d33184cba4cc6196ee33184bfa44c3466315896198c7d95066317d37e98e04c57a63161d6e98c78753a63091d7698c265d5a63))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32517914ffd25645308c50537748a7f85292298acbb88a6156ea2298427b08a629be82298ebfbed23f85308015e14c7f75b85384294e14c27a5d85315e95614c5b9d985314d74614c7e3de8531ce15a14c5d95a8530c4d4a14c57e5c8539af15214c210d885309e5346d610a6189af829d414ae0a6122ed829861ba60a62e3ee8298b2fbed235053e7494414720a7769240d4c414c5625e05317655814c7d95a053c1c94814c5be5c0531d155014c305580531e154014c5fe5ff930bf95fe4c7385bf93ebc94fe4c2925df9314e757e4c31dd9f931f3747e4cd655ef934e395be4c7d5daf931f434be4d84f5cf930c1d53e4c5f1d8f93307943e4c5d6df793167b5de4c301db793760b4de4fe905d991ebc9e5e4aaf26162eb6c8e5e4c5d95179395c979e4c2f8d67931e5769e4c555d27931dbf71e4d38e547931f4361e4d84f5079335957ee4c5f1d7b9308c56ee4c203d3b93175b76e4c73bd5b930c1d66e4cc1e51b93167b7ae4c301d6b931e936ae4c53c5ba0195c98400b97262b12a5c98bb2b1727f69285c98588be7262e22b9c98f88b67262fce99c98a98ba7263a96a9c985a5b27263b1689c98bc5bc7261756b1c984d5b472629ca91c98e72b87262cf2a1c98b6c832e38393176540e4c57e5fd931ce15f64e7d25bd938ec94f64f5b25dd930be35764c255d9d930c777da463b26162ef6c98f1badb2611be5b4eeb64c56252d9317657364c7d954d93ccc96364c29250d931f377d64d38e5759335956d64d84f535931f577564c5f1d559308276564c309d15930c257964c30756593175b6964c736d259316db7164c5ced45930c076164c2a1d05930ba77e64c26ed799308076e64cc9453993ff497664c23143badacc9a92e96773999317654664c7d95e993bf495a64c795da9931dbf4a64d4265c993613d5264c5f1d899308274264c309df193175b5c64c736db19316db4c64c5cedd1930c075464c2a1d91930ba74464c26ede19308075864cd655a193080f4864c3095c1930c1d5064cc9458193ff494064c231439ddff49ce8087d937e93fb496fa4c5514e8e59f498e88bbd2629ceaf498f8bb3d262aaefb48c7a4c5d95ee935ea55ba4d8625ae9315e54ba4db644d99de7498558a9d2611cec7498a9ba1d2614eefb498e70a404376933d65309e76d26183a9b499069bad2660f2613cd5a4c20f596931fd345a4c2335e693b14959a4c2f8da6930c1349a4c284dc693095751a4c31dd86931f4f41a4c297dfa931fdf5ea4c55fdba931cff4ea4c7db5da93900956a4c7d959a93901146a4c74bdea931ec35aa4c2095aa931ff94aa4c274dca930c4d52a4c7e9d8a93cc9142a4c736df2930aa75ca4ef2c5b29308bf4ca4c2935d29315e354a4c558d92931faf44a4c972de293211563706c5262ecad1498fb2a4527c7e2e1498421a85263d86c1498aa1a05263e86fe49b09eaf9262f8ede498fe3a7926104eee498613ab926144ece498bada392611b6f6498e6dad9262db6d64984eda59262e76e6498ac3a99262c8ec6498aa3a1926138efa4984ddae9263e8eda498f6da69277092ea498512aa9263c2eca498a8ba2926106ef249851bac9263d3ed249862fa49262b9ee2498fb6a892639c2c2498626a09277bc2fc49b39daf12629eedc498612a712664a2ec49ea24ab1263f2acc498fdaa312613caf44984b5ad1266e527e20ea24c5d952893089f7224c231548930b456224c29bd08931eef7c24c29358281b8498feeb61262fa69849fdc4ba126157aa8498b5eb2126166688498f2bbc12610eeb049853bb41263afe90498a97b81263e9aa0498fb6b012639c280498626bfe262ecabf898afcb7e26422a9f89a490bbe268982af898fa5b3e26101e8f898625bde262a36b7898bf6b5e26168a978985eeb9e263c3ea7898f2eb1e262ea687898b04879b3f713e3895dc4c5875b71315974dc4c2addd713084f55c4c537d97130c7f45c4c28bde7131f6d59c4e4045a713ac9149c4c31359921e3898400a8e262b12c389ce04a0e261502fd898b40af6261562dd898b58a76261362ed898524ab6263c92cd898a73a3626186ef58984dbad6261602d5898fc4a56263daee5898fa6a96263edac589e368a1626166ef989db84ae62639c2d9898626a66262ecae9898fb2aa6262bf2c989908aa26266b2af1898fabac626184ad1899928a4627dd12e189a595a8626beeac1898b35a062612d6fe898ec5afa261096de89862da7a2612364f74f744c7f755d130a4d6744eca251d130b317b44fb8256d131d4b6b44c7d2d2d1351117344c575d4d131d8b6344c312d0d130a557d44c558d75131d1b6d44c316d3513151b7544d72e555131ebd6544c5f7515131ef37944c5a744ca9b2898468b4a27691292898600b8a263f6aa289d184b0a263cd6828984b5bf2262f16bc898425b722698069c898ef5bb2261236ac898ae6b322617ba8c89864ebd2271212a088da44c3005a91317954a44c2955c913de095244c5f7589130bdd4244c3275f113169d5c44c7975b113f7094c44d300dd11317ed5444e8225911317b54444c2755e113158d5844c59b5a1131d634844c2825c1132aab126d682262cd6c08984b5a02263b16ff098425afc261836df098ba5a7c26c94aef098b98abc263de6cf0984c8a3c26b372080cfb84e4c242fa5b7098fb2b5c262df297098e8ab9c263c2aa70985fcb1c2639c687098a71bec263ec6bb098aebb6c26189a9b098e70bac266b2aab09908ab2c263eae8b09c904bcc27dc12b3098468b4c272a124c02c984df365c613155d1d5468c262fa6c3098fdaa0c262cd6fd098f35af42612d6dd098ec5a74262f16ed098425ab42618b6cd098ef5a34261236f5098ae6ad42617bad5098b4e88b832a130c017284fc4254a131fb56284d44450a131e6b7c84c5cc57213178b6c84c264532131deb7484c573552130c9d6484c936d12131dc10f6a7c4261802b1098bcab442614aa9109ef04b84262fbaa10985eeb0426193a81098f2ebf82649b6be099d5585633bc1317654f04c5394b1b1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8819640cc7385a03188198a8bbdfa3e0330be77bf46c0663a22f7e8e80ce006520331fdd700cc22f540330cbd600cc3134bc9d8019fbf4bffa613cebfe98f8bbeb83bfd309574ff4c7d3ddfd30a5f57f4c7f7d9fd31cff47f4ef3c43a5df7e9b09eadfa62f8ed7e98fe3a5fa6184ee7e98bada9fa611b6c7e98b6da1fa617b6fbe98b9daefa62cf6dbe98603a6fa6174eebe98a83aafa6100ecbe9c9f4a2fa6122ef3e98b4bacfa63bced3e9e6f48739b27d3bde971f4c289547d30c8f61f4c5c7d07d30b9f7ef4ef3c43b9dbde9e8f4b77a753d29de9faf4bb7a6153eade98ae7b37a6883e8de9a5f794673ebd3a5e95af4c20bdabd3175f4af4c2e3dcbd31ebf7cb0697a62ecac5e9983ca17a6ec16f9e9fd20ae7a6180ad9e9a7cea67a63d9ee9e9b73e96e7353d30af764f4c2fdd13d3157778f4c2ddd63d314f76a70747a610c291e98e70b87a6105ea1e99eb282ddb83d31f6540f4e14a5fdd3d6695f74c2185bdd3c6e94f74c7455ddd31e155774c7fe59dd31d2f4774c28bdedd31dcf5b74c2f9dadd309d74b74c20bdcdd314e15374f6d2416edc6e98fb2a1ba63fa6fae9c574aeba63b66dae985dfa6ba63a5eeae98f61aaba6104acae98a70a92a315d31f657974ef3a565d30ab16974c30dd25d30ab77174c7cdd45d31ed76174c7b0d05d308257e74d280c8a65bce98fb2b73a791d29ce9cbb4bb3a62c3aace98acbb33a6172e8ce98f5bbd3a6109eb4e98f4fb53a629be94e9863fb93a63afea4e98517b13a63d8684e98412be3a629c2b8e9f648b63a6e2fe98e98efbba3a62a7ea8e9852698f5b91d31f654474c2895e1d309175874c745da1d316374874c323dc1d3171f5074c267d81d30b9f4074c597dfed3169f5fb4c773dbed31ec34fb4c2095ded3cf6957b4c538439edcf69860ea3da6a3aaf769f648adda6e2fed76985268327b2ed3b36973b4c7b0d4ed3613d63b4cb40d0ed339037db4c2f9d76d308276db4c736d36d309bb75b4c538556d3d6e165b4c2ddd16d30c1d79b4cc94460f1b3698fb2b4da706d293698412b8da7fad2a3698473b0da62d6ecd68c1b4c30bd6ad1fd698fb2af5a6104add69c6b4a75a69406ed698b4bab5a6157ecd698626b45a31ad3b5697ab4c3135a661b5698626b55a63eca9569ecb4b95a63a22a5698473b15a62d2e85698ef3be5a6104ab969ad89994cbb2d3e9694cb4c5385adc1e969e8b4aa5a62b9ec96985f3a25a613aef1698417ac5a69406f668e8b4ef9a522d31d0970b4e05a542d34a0360b4c7a5c8d2d8169e294822dbfcd3165b4c386f9a6b466de69d734a79a79cd2ee698a708235b5cd314e10573739a7ecd28e698a70827dbecd314e15b34ddc4cf265d6698fb2a59a7c4d2e669858ba99a63e2ec6698f1ba19a62a6efa698b8fae9a629beda698befa69a63fbeea698bafaa9a6179eca698f61a29a6104af2698ffcac9a6b626d2698626a49a6abd60af6f134c200544d315896134c7d9504d3d0697e34c2ac578d316b16e34c7ac538d316497634c792558d314e76634c30dd18d30ab77a34c26dd68d308776a34c31dd28d31f377234c7b5d48d31ec36234c209508d31ff97c34d6c4d70d31f576c34c5c2530d309cb7434c762d50d30c5b6434c90d510d309ed7834d475560d30a4d2d79741a63eca90698be9b81a72f52a06985f1b01a6166680698b99bfea62aaebfa9853bb7ea62cbe9fa98ebfbbea63b7eafa98a97b3ea63d868fa98412bdea63ff2b7a98626b5ea6b6265712cbd4c7d95cf5393a953d4e76a58f530a2543d4c545df7530a375dd4c7a7db7530a5f4dd4c2a7dd75315cf55d4c7b0d9753082545d4c7fe5e7530c4d59d4d6c4da753bde10a7b64ea63ecae3a98473a8ea62b2ec3a984aba0ea63bcefda98412af6a63ff2dda98626b67433b531e3176d4c31355b53bde166d4d9ced1b53d6e17ad4f0ca56b53a9a96ad4c27dd2b53082f72d4c7afd4b530abf62d4c22dd0b531e977cd4c5a7d73530bbf6cd4cb40d33538fb174d4d178c3c7da9a98bb2b26a7195289a98e97bc6a62c5eb1a98ee7b46a617ce91a984ebb86a6185ea1a98b07b06a616ee81a9860ebfaa77952bea98aa1b7aa6c27a9ea98be3bbaa63f8eaea98413b3aa6184e8ea98513bdaa67acab6a98badb5aa611b696a98e6db9aa62db6a6a984edb1aa62e7686a985ddbeaa6180ebaa98543b6aa6174e9aa98ab3baaa63af6aaa985fdb2aa62ece8aa984ddbcaa62df6b2a98f33b4aa6100e92a98f6db8aa664a2a2a9b24eb0aa7fe9282a98f67bf2a759925b9cde54d4755b9530a4d4e54c7f3dd95379e35654f4ca599535ddd0b67632a63d86f4a9d254ad2a72152d4a98ecba52a62d6ee4a984cfa94a34953083d6254c7f4d09530c137c54c284d71530bb36c54c755d315316777454c303d515309d36454c307511530ba77854ceeb56153175b6854c2d6c6f8d90a98ec4b82a77e52a0a9d394b02a62b9280a98573bfca6183a73bcdf94c3005be531d894f94c56c5de5317b15794c7b259e531db74794c7d25ee5308d75b94c3075ae536da14b94d178dce530a4d0b9b69ca77652c729cd94a1ca6173efb29ad8982fdb76530c8f6d94dc39c2aed9b29e594baca72652ab29ad899378b965317654594c27e5e653d5295994c8454d50dd329da9485d93265345e3064f78ca6919ea329afbf890d38653161d4194c2e5dfa531eb75e94c31fdba530b7f4e94c28bdda531df75694c7b0d9a5363d74694c2935ea5345e30a9f6d4a63df273a4ea94c5d952a5309f97294c8454cd9da529ad89b4cc38a530c1d41c8614a62fa6f929856cae4a79252d9298f99a64a61166e9298bcbaa4a6136ec808e494f48a512530a257894c785d625315176894c20dd22530a377094c7a7d42530c5f6094c297d02530a9f7f14c73857c5317656f14c7d953c530c4d7714d19fd5c53bde16714d84f51c5314f77b14d9ced6c5317c76b14c209d2c530c277314c30954c530c1d6314c5d6d0c531cdb7d14c5b6d7453173b6d14c301d34530a877514c2e9d545309bb6514c201d1453) (ReplayFast.packedGroup 6 0x1d8953ecc7d958fb31fd343ecead25f7b3c1e95decc2db5b7b3fc994decf0665d7b3ded955ecc56c597b31db145ecc5ec5e7b31ec959ecc2725a7b3167749ecc7605c7b31f8151ecc7d2587b308b741ecc2bb5fbb308d75eecc3095bbb3466f4eecede65dbb329ad56ecc2a259bb31e3146ecc2855ebb3566f5aecc5445abb31ec34aecdb00dcbb32a3352ecdb6858bb30ba742ecc5e9df3b3175b5cecc236db3b31ec74cecc761dd3b30cc754ecc759d93b3a1d944ecd4bb5e3b30c7358ecc8aa5a3b316e348ecc27d5c3b315f50f1668766107ac1d995baa07662daafed99c54afb663bfa16e2ef6cc5515ddb19ed9857682bdbddb31d89576cc7f4d9db3bb59476cc2f25edb30a255b6cc5495adb31d254b6cc2c95cdb30917536cc745d8db30c8f436cc5c7df5b30b9f5d6cc597db5b31e5f4d6cc2325d5b315b3556cc5a7d95b30aed456cc73dde5b382d9596cc5d95a5b31ce1496cc773dc5b31ec3516cc97f585b3b6011e7960b678eb2fcd98ee7af3663d86dcd9ddf0a73665e66ecd99fe6ab3676c02ccd9a8eaa33666f8ef4d99679ad36761b2d4d9841ea53666112e4d9a0a1a9366d3cac4d98433a13662eb6f8d984deae3662db6d8d98abda636611f6e8d99accaa3661272c8d9a0c6a23661532f0d9d3ac8736361b30c01686cc20f521b317c7706cc7f1d41b3175b606cc236d01b3167b7facc2ded7eb30ba76facc75ed3eb3359977acc24e55eb333fb67acc560d1eb30a937bace5d656eb315996bacc260465c597599180b9d662e32a75985268f32b8eb3176543acc57e5f6b308c57ce06ed662ecadb59841ea6d663fa6eb59e2acaad6617c6cb598609a2d661426f3598f09acd663b66d3598eaba4d662afee35985dfa8d662ba6c3598576a0d66174efd598bd3af566181edd598bada756611b6ed599935ab56616b6cd598503a35666f8ef5598e97ad5662bf2d559eff4a55674ab2e559846282bbb4ab3be590fb2715663b1285598bb2be5663fa6b959d62cb6566163a99598b8eba5663e3aa95985cbb25662d7e89598576bc5663beeb159eb2cb4566145e9159cf2cb8566c27aa1598fe3b056611b6815984e3bf9678f12ae58df2cc5a95bcb314f10442679662ecaee59ffc0ab966168a081ee72cc30051cb309897b2cc7a256cb308f16700759663d869659ffc0b9966103ea6599799b19666f8e8659e12cbe9661802ba598be3b69663f8e9a598badba96611b6aa5985bdb2966118e8a5984e3bc9661272b2599accb496744b292598ea0b89662f42205ad12cde9941801c2598bb2a09666112fc598433af1662db6dc59847da7166a3c2ec598ea285dbb58b38059662cf816518b3b8597a2cc54bd68b31de76a2cc573d28b3162f722cc20bd48b30aed622cc2ddd08b3c8297c2cc21859b81b8598f61b616761a29859b0a1ba1671732a8599672b2166a3aa885985c6bc16615dab0598e73b416617ee90598a7b94d0bc0b31e97502cc2bb580b373bd05736016615b2ff99c7ccafe663a22df998a8ba7e6610aeef998aababe66189acf998e709a3f31f33f3997bcce2e65f731b7998533b5e663cce97998badb9e6639b6a79985d3b1e66104e8799b09e8c423f7330aed5dccc739db73315f74dccc2fddd73314f755ccc313597331ce13bae62e6615da080ef9ccc7d9567331d0969cce766527331dbf71ccc78c54733b19961ccd19bd073345ff7eccc73bd7b33e9016eccc7794ddf99d99d8ccbb66639c2ad99a337b366753328d99a21ebd6664b96b599caccb56677532a5f0caccc7f75cb3317d352cce66658b3308bd42ccc32f5f3331f335cccc5e5db3330c4d272766666189ae999ece897bfb5333169764ccc7afd13330a9f78ccc3135f7c1b1998fb2b46663fca9199850ab866674cea199b09e9fff383331f6540ccc2ac5fd3314e75f4cc30ddbd330ab74f4cc31dddd331f37574cc2bb59d331f57474cc3095ed33763d5b4cd19bdad331ed74b4ce9a65cd33443d7d4c69a663ecac6998ff2a1a66142a4cfcfd4cd10e57533613d6d4cc5f1d35330827754cc309d5533175b654cc736d153316db794cc301d65330a87694cc2e9d253309bb714cc799d45330807614ceb3250533ff4928ce7f2662ecabc998fb2b72662df29c998e8abb2662fcaac99860ab32663c2a8c998bfcbd2663ff2b49985fcb5266100a9499c44cb92661562a4998a73b1266186e8499855bbe26618eeb8998f9bb62663dae98998576ba2663eaea899a337b2267d202ecc8c44cc5d95e133ef19584cc2f8da1331557484cc29ddc133165f504cc75fd81331dbf404cc54bdfe330aed5f8cc203dbe33466f4f8cfa4050191ef198bb2abc675432cf19cd8ca3c662c3af7198ecbadc662d6ed71984cfa5c662afee719855fa9c66185ec7198576a1c662beefb19a337aec67d202db19846282dbb36330801758cc562556331765658cc2bb51633f2f1798ce97c56633fa19698cf7fa52633c519718cc744546330b11618cc5c4506331f117e8cc245d7a3316976e8cc779d3a331ce7768cc73855a33466f668cc24c51a33e9017a8cc2d2d6a3308176a8cc5e2d2a3308a5728cc28654a3309ab065c714662eca8519d08cbe4663b9eb91985f3b6466105e991985bbba4666212a919a337b2466174e8919f480bc4662eb6b1198f67b44662ff691198602b84676c025b9cd08cc5d9582331ce1408ce4065fc33a6195f0cea7a5bc33f6194f0cfe585dc3309e7570cc2e3d9c33466f470cfa4048f59f6198400ad8663fbad619864aa58662d2ae6198f8b9fdfb4c330c8f630cc5c7d0c33f9610e7b7e86611ceba19856bb68662a6e9a198edbba86779e209d6d50cc550d94331f43450ce0865e43308e7590cc2b5da4330a37490cc54ddc43316b7510cc76dd8433bcf11c816086615dafc19f978af067b032dc198ecba7066133eec198abfab066157ecc198617a30662beef419b09ead0668cded4198be3a5066184ee4198bada90662db6c41985eda1066180ef81985d3ae066100ecde8ec0cf7fa53033b019740cfc0655033))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95f98e84b97e6184aa5f9d57cb17e723f285f98ff2be7e6142ab9f99928b67e6b00699f99d33ba7e63b76a9f984edb27e612ce89f9b214bc7e6107ab1f98fffb47e63edabaf8c8fcc7db543f1e1f9fea8820f343f31fff60fce9be503f3bef97f7cfed24125dbef9841eb7be66f8e9ef985adbbbe629b6aef98f6db3be62eb68ef98e6dbdbe613b6b6f985d3b5be63cce96f98513b9be735f22328d37cc20f58df31fff437cd586df5f3bcf95d7cfed25b5f3092f4d7cc5d0dd5f30ac304be6abe63ecacaf98b7ca2be63a2a92f8f97cc2d6d65f316bb287f74be7d922b7f0c97cc3135c5f3c2f9517cc7db48335c2f98430a0be6ac36fcf98421bffc379f317c76e7ccb4b450519cf98600bb3e63ecaacf9841eb33e63d168cf9ef9cbd3e6112ab4f984cab53e62b2a94f98ecab93e6172aa4f98b8bb13e6112e84f9849bbe3e63a6eb8f98f47b63e6163e98f98f8fba3e639bea8f9856fb23e613be88f98aefbc3e6107eb0f9861fb43e6170290f98420b83e63b7aa0f98fdeb03e6189a80f9f7bcbfde62df2bf798ffcb7de62f9e9f798e70b3f63def3ea7957bcfdde59ef31ec347bce62e42f9df779a9e7adde616ead7798606a5de62c9ae779cf3ca9de7ccf2c7798fb2a1de6184afb79d9bcaede610c2db79f648a6de6dc66eb798fb6aade63ebecb79d33ca2de706f2f379916899dab66f3a37969bcc7d7d26f31f6d71bcf32456721a379d33cb0de7e2f283798fe9bf5e6174ebd798bd3b75e63f4e9d798633bb5e62eb6ad79846db35e639b68d7984edbd5e62d76b5798f63b55e614ce95798663b95e6178ea5798f43b15e615768579cb3cbe5e782f2b9798f16b65e6540a9979842eba5e66056a9798639b25e61216897984a9829b3e2f3176558bcc774da2f3797f48bcc5d4dc2f3096f50bcc75143bddc1798ec4a05e62ee2fe798f84af9e62f92de798e6e859b33cf30b6d773cee2e55cf3d679673cfed251cf3ec917b3cc30756cf3bcb10faf759e7f17216f6cb3ccb26c3b11e679f71c85bdb4cf31f65633cc7f950cf30a157d3ccc94574f358036d3cc76ed34f3395b33b57a9e63ecaaa79cc5cb29e62f9e8a798f61bc9e6104ab279ea5cb49e62fda9279e95cb89e63c62a279cf5cb09e7137282798fb6bf1e63ebebc799398b71e6f74a9c798ef1bb1e61246ac79ccdcb31e780f28c798b51bd1e61546b479a779b51e62eb6947985bdb91e6150ea4798593b11e6174e84798ee9be1e6ced6b87984a9b61e62ea698798b33ba1e611b6a8798ebdb21e6190e88798aa3bc1e63ecab0798ab1b41e723c290798e6cb81e63e2aa079ac05828e380f31765403cc27e5ff7321155fdce4ee5bf730b5f4fdcd4485df73085157dcd7dfd9f731d4b47dcc2d2def731d8b5bdcc5e2daf730bab4bdcc2dadcf731d1b53dcc23ad8f73abb943dcc55d5f77315635ddcc73d5b77316af4ddcc3155d773356d23666aee6fa2acbb9c2f0a2ee66ccef3b984b7acee63e4ad3b98f49b22e327731f6571dcd27cd47730ca361dcc7a4d07734ef37edcc5d6d7b73167b6edcc2ded3b73170776dcc2a1d5b7308c766dcc269d1b730ba77adcc56656b731dd36adcd9dad2b730a3972dcc5d4d4b73166762dcc236d0b731d7b7cdcc7365737317796cdcda7fc3e2999b98bb2ba6e613f2a9b9b2e4b26e62ac616aec4dcec6e5e373717f6f5c6c6e72372d1b9de58b7ae32373176570dcc7d7d43737ba560dcc558d037316af7f5cc7be57d73e3296f5cf2ca416bd9eb98430bbae7d922aeb9cd5cb3ae63eda8eb98fafbdae645a2b6b99398b5ae6f74a96b9b3b5b9ae63bc6a6b985d3b1ae62f4e86b98badbeae611b6bab9a779b6ae6198e203acd5cdc5fdd573cc91555cc2d7d95731f5f455cc8b45e5737ba5595cc798cdbe5d2b98fb2a4ae63fa6e2b98ff2a8ae6142ac2b99928a0ae6b006fcb98b5daf2e63b76dcb98ee9a72e617a6ecb98badab2e613b6ccb98453a32e612cef4b98ef1ad2e6fcc215e2ea5cc5bdd2973a4b9725ce0785dc71a4b985b6b12e7717284b9e8f0be2e7aee2672adc5cf3245b17309ed0faf662e77a721764f45cdb8cd5173ac9147a4722e629e288b98a96bc2e6118eb0b98663b42e62d8e90b98badb82e611b6a0b984edb02e62ff680b98b43bfce62f4ebf398f0393273be731f654f9cc20f5de731fd3579cfff659e73087d479cc2f0dee730a235b9cc588dae731e234b9cc5ecdce731fb3539cc7e5d8e730c57439cc56ddf6730bb75d9cc793db6731d9f4d9cc7b7dd673087f559cc2bfd96731eb3459ce8ce5e6730825599cc3095a6731e2f499cc5fddc673d2390bb268ce62ecac339ee9ca0ce63d86fd398f17af4e639c2bfd8ee9ceb8e53a730b6d769cf78e55a7317f7669cc28751a730c1d7a9cc26fd6a730c4d6a9cf32452a73ffb1729cfed254a73ec91629cc78bd0a73e8717c9cd9ced72730b3f6c9cc5b8d32730a4d749cc229d52730ca7649cc2a9d1273175b789cc236d62731cdb689cc2d6d22731d87709cc791d42730bc7609cc7ded027337c77f1cddf057c73c4f1049c778e6189a9e398ef6bb8e629c2bde0d71cc7d959c738239471cc5fddec73e6395b1cc5be5ac731ff94b1cf7f643c5de6398b71a98e6114ec6398553a18e62eb6fa398e6dae8e616b6da398fc3a68e72472ea398430aa8e6189aca39def0a28e62ecaf239926aac8e63c5ed2398afcb7f632473368d711cc2bb5447314e1611cc3134c83582398e84bf0e7f072bc3999e9b70e6137e9c39f21cbb0e62dc6ac398453b30e6154e8c398badbd0e639b6b43985adb50e62d769439845d88dabc8731f65521cc5be588731ff9421ce4fc43c5df8398fb2ae0e610c2d839e41ca60e62df2e8398ffcaa0e79fb21e2ee41cc5b8d107308a7781cc5d6d60730b5b681cca3d520733bc7701ccdf1d40731e2f601cfed2500731f6d31cf7ff66196a97d8dfecc57e59fb1dfd98470b3f633fb379e377ecdb8cc92fdafd98ff889ca39fb317397d7063f6616f6f7d99e5597fcb6fb3084d0ac775f66535a08d6cbecc3005cfb3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9050fbf78b162ecaa2c585b4bb313858b0a4f4162c79fdf98b9cf90fbf6f3163ecadcc5ce7ca73163ff20b2ef662c2bb56989acc5ce7cb3316109a8cc59793a7f63e98bfd010f636d316109a9fd8ea62c2a15298b1d593f6079316118ea4c5fb028331b898b1f8d4262eed15e489f8c58af6a59e3718b15ed746276316a6d2083ccc62c2b65b709e8c5e7a2aa3167066c8c5af628880b118b2b15147a7c3163ecab0c5e062b43162e2a90c5b9d0b8316af42a0c59e5589dd3818b2b034062c9cb5fe8b0b875fa2c211dbe8b175b4fa2c5b6dde8b0b5b57a2c32ed9cb1cf458fb2a3d163b8a2252fba2c30056e8b17c76ba2c289d2e8b175b73a2c276d4e8b0b7b63a2c7b6d0e8b1e397da2f77841271bb459d53b6d16dc669b45b5e2af513d68b14f155a2fcd15968b5ec545a2c57b53289f3458ec4acd163ecad3458fe9a4d162f8ee3458413a8d175c8ac3458bada0d1639b6fd458ac98f03b7a8b08016ea2c7e553a8b7e2176a2ffec55a8b15b566a2c586d1a8b09217aa2c762d6a8b1e816aa2c27ad2a8b174172a2cd6d58da1a5458600b15163c728545849cbe517a28ab9458eacb651611322800cca2deffdd28bd14554a2c2ded928b08fb44a2c5d6de28b16db58a2c32ede5f1d145c4f0820f3228b37f770a2f4915428b0b7b60a2c7ded028b175b7f22c736d7c8b0b5b6f22c299d3c8b0aa77722d85fc4fc9ae458600b39163b128e458be3bd916104eb6458513b59162eb696458e6db991613b6a6458b9db1916180e864584ddbe9163db6ba458444b69163fe29a458604ba9162f92aa458ea0b291611323e0ec522c73b56489f2458fc6a8913648b1f8d4a2274916107a92459accb891763c20938d122ef115848b3c694122db33df88b3aa735e26f1163fbadc458be5a71161056ec458ec5ab1161096cc458b35a31163f16f4458b8dad1165aced445b5e292ccb288b17657222c5da5488b717f6222fb24465ed84458413be1166acabcf8dc22cfe6db08b08f12b176611629e26dbef422c299d508b2d2d1694721162eca8845e822bc1163d9eb045856282cbba08b17654822c7b15c08b08c50b77681163ecac0458a8a8bfb3008b1f657fc2c7ffd7f0b1dff6fc2c30953f0b3e836a027be1739f21efed7c2e73e42eadcf858600a3e163ccef7859ad3ade1639b6d78584e0880532f0b1ced7da479e17a80aaff8d3c2e73e42ffdc7858567a1e171602fb85f602a2a13770b15ed116876e162eca9b85e6c2bae163a16ab858f85b2e17e70a8b858fc6ba613e70b080159c2c5625a70b1fff49c2e9615c70b1f8d51c2fa2e5870b16b141c2c26c5fb0b09375ec2c2addbb0b15b74ec2c5edddb0b1e7756c2f1b450851cd858426a36172b0af585e4c2ad617d30ad585d2c2ba2e32b0b1fff72c2e16142f6da5858fffb1617630a0a56c2c2fa615f30bc9855cc2e73e5b30bb1854cc2c79ddd171e9858f73aa61639aee8b8e4c2c738465ed89858af6bc616465a9678d8c2e73e416add185a6d28c943230b0ad370c2e9215430bb28560c2ee415030b0c017f42c5d957d0b083d6f42e64153d0b1ee97742c2fa55d0b17e96742c7b9d1d0b1cd77b42c2a3d6d0b098f6b42c313d2d0b094f7342c233d4d0b178f6342c5da50d0b0c4d7d42fed25750bcc916d42c783d350bec917542ef2c5550b0a396542de83c3b1d8a858fb6bca17d20a178ed942c3005a50b17654942c20f5c50b17695142e73e5850b1ee94142c2fa5f90b17e95e42c2065b90b1ee74e42c579dd90b1cd75642c5b5d990b0a8f4642c263de90b0c4f5a42c253da90b08cf4a42c7db5c90bae050bc7692162ecac48585c6a12177e0af885e442ae2162ed2d885ce7ca62163aeee8858a76aa217720a178ee442c5d95110b17697842e73e5610b1ee76842c735d210b08cf7042c75dd410b164d6042c538480358085fda4bfc163dca1764df82c3005be0b083d4f82ee415de0ba5055782e64159e0b15414782c2fa5ee0b17e95b82c2065ae0b15e74b82c2ef5ce0bcd055382c7d958e0b1fd34382c783df60b0a395d82c2dedb60b177b4d82c7dedd60b08fb5582c5d6d960b08db4582c736de60b16db5982c5aeda60b08874982c2d1dc60b1ec75182c299d860b15a74182c7a1dfa0b0aa75e82c219dba0b32514e82c7d35da0b0bd35682d97b43ba5cd058bb2a3416118af50585a2ad4175cc20b0eea82c2e352a0b1f8d7282d22943b1da5058600b14162eca85058f20be4162ed29cf8dc82c27b5b20be9054c82cb91539f1e9058600aa4162ecac905841ea24163dd2f10585f4ac4162fd2d105840ca44163dcee1058af3a841639aec1058b6ba0416151efe0584c7af816189ede0584a7a7816119eee058bb4ab817cc0ace058f61a381731721e0efb02c5d6d6c0b08db6b02c5aed2c0b1f3b4b3c798162ecaa6058fb2b1816fed68605f502be8162fcaba058ffcb6817940a9a0585a28783bd40b0a395502fc8143c1dca0599fea2816bafe1f0ef902e0015640b08616902d3a95240ba6797102c8b45440b676b6102c2e9d040b0c677e02c5d6d780b09db6e02c5aed380b0abb4b3c7b0163ecaac058412b3016184a8c058f07bd0163aeeb4058576bed23a80b1fff4a02e73e5c80b0a575202c5edd880b1d4f4202c777df00b0bdf5c02ec015b00b98b94c02c7d95d00b1fff5402c24bd900b08254402fffe5e00b0aed0ffb6c0163ecad0058fffa4017dff2e0058ffba8016184ac005fffcbfbe3000bbfd90bb27ffe6a086bff9cffcb7fe6fc362382cffce6be41079eff98a70bd7e35ff31f6567fcc7ffd1ff315bf7bfcf57e56ff31ff76bfcc53b52ff3ebf973fcc5be54ff31d1563fcc5f950ff30c157dfcc785577f30c4d6dfcf324537f30cb5697c7afe63ecaabf98fffb2fe767f28bf98412bcfe66b2a092ed9fcc7ffda7f3cdf949fcf8ce5c7f3092f51fcff7e587f3084341fcc53851bf1fdf98fffaf7e7dbf2ddf98a77a77e66ef6ede0f6fcc33142ec9adf9ebb8af7839bf308617afc637e6189a61aafafcc32d56bf30c4d5ef0757e63eca) (ReplayFast.packedGroup 6 0x1fff5872c27fda1cb0a574872c753dc1cb1f9f5072c777d1489c0e58fffb569301cbc66505c77fd962c22bf6584e1a4513becb17654fb2fa995decbb76557b2c7b159ecb9b6547b2c223deecb1d1f42326dd963ffed765c3b2a5d9708cae76584c7a9d963bbec765ce7c828fb0ecb1fff7db2c7ba576cb1d4f6db2e73e4399d9b658bb2bad963ecaab658fffb2d9615a68b658562bcd963e8ab365997bb4d9610c29365df32b8d97cacaa365c232b0d963dd2836584f3bf59615aebd658647b75963d1e9d658427bb5963c9ead658ea7b35963e9e8d658abbbd5962c1eb56585c7b55963a1e9565f0b285c3bcacb1f6552b2c7ffd8acb089542b2c7c5df2cb15375cb2c263db2cb171f4cb2c537dd2cb1edf54b2c777d92cb1fdf44b2c2bdde2cb175f58b2c2f3da2cb15ef48b2c79bdc2cb1ff950b2fad1582cb15ed40b2eac05fccb0a154c226f9961002de658feea7996fc42ee658fcaab9961236ce658425a399612d6f665e332ad99708cad665854aa59963d2ae6658adaa99962da64b68e332c20050ccb1fdd7d32c27a574cb1de96d32c240534cb0b2d45327a9963fbaaa65855eb29962d7a8464c532c5d95e4cb0a9d5932c5f75a4cb161b4932c786dc4cb1d8b5132c5e2d84cb09eb4132c332df8cb09ab5e32cd6d5b8cb16e54e32c7395d8cb09c55632c2b1598cbc6d14632c25c5e8cb1f91065c6d1962e76d465865da51962eb6e4658b6da91962f8ec465847db491308cb08017c32c562570cb1f656c32c7ffd30cb0cb57432f2e9550cb1d116432c2c4510cb08917832c252560cb15496832c239d20cb1ee77032c245d40cb17176032c565d00cb1f977fd2c295d7f4b1e576fd2c255d3f4bb47177d2e96155f4b98c567d2c5a5d1f4b1de77bd2c7fe56f4b32f76bd2c21852f4b653373d2c5d954f4b1f6563d2c7f150f4b15ed7dd2ca26d774b271b6dd2cf595374b5ec575d2d4785574b0ac5040b72e962eca8ba5c6d2bce97274ab3a58f62b4e973b4ac3a4c9d2c2a3dc74b0c4f51d2c233dd309c3a58fffa0e9613fefda58bdbaf6963f3edda58b3fad6133b4be22576d2f70955b4b9cf966d2c257d31898da58fffbd697dd4ab5a5dcd2b5696151e95a58fcfb969739f2095ed2d2c30058b4b1fff42d2c2905f34baf850b2b6e697534ad9a58e6ba6696189ee9a58467aaf13534b1fff64d2ffa95134b09ff78d2c5edd634b167f55e2746963ffe91a58adfb8696183aa1a5f3c2b0697008a81a5ad0192fe3fd4be2255f52e73e5bd4bdc254f52c79dd3589eea58400aba962b12cea58fb2a3a963ffef6a58569ada97694ad6a58558a5a962d62e6a584d8a9a962c92c6a58f24a1a9629cefaa58e6baea96186edaa5849ba6a96156eeaa58adbaaa962f6ecaa5843ba2a9618eef2a58f6baca969072d2a58ffca4a963e6ee2a58596a8a97054ac2a5a2999df4b054b17657e52c7d95794b1fc56e52c57b5394b77d37652d410d594b08616652d7b15194b502f7a52c2b143badb4a5d252b5296151e94a58627b9296119e8a44d252c7ffd894bd8a54252c27fdf14b1f9f5c52c59fd2889d8a58596ba293314b70c72eb37a2963ecaa8a58be9b2297a64a88a585f1bc2961666b0a58b99b42962aae90a5853bb82962cbea0a5841fb02963afe80a5857fbfc962a5ebf25d112b7c963ff29f258f18bbc962ecaaf258fb2b3c97e64a8f258fe2bdc962bdab725a821b5c96bd8a9725cd92b9c9610c2a7259be3b1c9629b687258e6dbec963ccebb259f00b6c9613f25d66cd92ca26dd64b271b5592c78e5964b09394592d40bcf62df3258407acc96f2667a40e992e8c95264b1d9f7192c21fd1489a3258ac4b0c963eca83258be9bf497644abd25e512b7497184a9d258512bb4962c4aad258492b34962a2e8d25851bbd4963d3eb525852fb5496189295258a99b94962b9ea5258ffcb1497744a8525bf10be49617bab925854fb6497524a99258a7bba496b466672ad492c5d95924b1f654492c7f15e24b15ed5892d410da24b5ec54892c27e5c24b08515092f3895824b08614092fb245fc4b271b5f12c24e5bc4b158b4f12c3065dc4b1d8b5712c7aac1971ce25a890a38963a96f6258ba5ad8963b16d6258425a58962b16e625860da98963a36c62584b5a189611bafa25b5e293b3b744b161b6d12c762d344b158b7512c746d544bec911f4b72896e2128a25ac19bc89798e2161ad912c2c7da44b1cdf452264896183a8044f112e73e42efda2258feeb08962fa682258bf1bf0961026bc25a5b4876fbb84b9cf905ff6709616daec258af6ab096ba421ebee612e73e42dfd8c258bb2bd0963e168a44da12c5d95a84b17694c5c650962ecae4258fffa90962bfec4258b2ba109617bef8259acaae0963feed8258bf6a60962ed2e8258600aa0963ecac8258fffa2097cf0af025840aac0962c2ad0258b8aa409697f2e0258533a80963ccec025f422a00962eb6ffc58e6daff162e76dfc58603a7f162b0eefc58a6dabf163ff6cfc5947aa3f17318af7c58fb6adf162b7ed7c5ede2a5f17f482e7c58f49a9f16e3fac7c58a78a1f17b18afbc58ea0aef163d426a7eede2c5d95378b1fff75e2c231429ddabc58fffb2f17678a8bc58fdbbcf174a0a0976d9e2c7d95a78b1fff49e2f8b15c78bd5c551e2c5a3d878b0a4f41e2c553dfb8b0b4f5ee2c533dbb8b0acf4ee2e2c05db8b1e0f56e2c75dd9b8b1ec346e2c7fe5eb8bd6e15ae2c5fb52309d5c58bb2a57163ffee5c5c0e2a97162bfec5c58b2ba171610bef9c585efae7163cfed9c58a7fa67163bfee9c58497aa7163feec9c5eb70a27162fdaf1c5e8e2ac7162ed2e784e8e2c7d95238b171570e2d2fe5438b1e6760e2df10dd08981c58fb2bfb17a58abec59722b7b1739f29ec5d3c2bbb175f0aaec5de62b3b163dfe8ec58b1fbdb162abeb6c58597b5b16141e96c59346b9b163f8aa6c5e562b1b17358a86c58fb6beb16cc86bac58bdfb6b16a0865ec4cd62db8cdd58bec915562c972dc651cac585b6a2b162bdaf2c5b719acb17ace217bee962c5d95258b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87654daadc8ddd6ab086155aafd55596ab5ec545aac5f1de6ab1fc759aac209da6ab0a2749aac5d6dc6ab08db51aac736d86ab09db41aac5cedfaab0b7b5eaac541dbaab09bb4eaac7b6ddaab0ac556aac7d159aab1d0f46aaede542e1df5558526ad557e0aad555a3c8a55571fb2e555b370a95561272c5558f1ca1556114ef9558badae5562f8ed955bb70b165332aba15574aae73e552ab915564aafae5512abcb2978aafb24562abcc9168aafa1542f7d91559be3b8556149a51c4d0aac2b4d02a9c1559bfba615302ab1d897f2ac5d957cab1f656f2ad759d3cab0861772afb2455cabcc91672ac2b151cab1f457b2ae91556cab5ec56b2ac330d2cab0b43732ac5f1d4cab1fc7632ac209d0cab0c277d2ac289d74ab175b6d2ac236d34ab1cdb752ac5b6d54ab09db652ac5ced14ab0bbb792ac301d64ab09a7692ac551d24ab1767712ac26ed44ab0807612ac7b6d04ab32517e2ae515578abf8c56e2ac5fbd38ab0a4d762ae415558ab1609662adaae518ab4ab97a2ac269568ab0b716a2ad4b0474cd94558eb7b9157718a0c6ed22afc15588ab1d6f422ac31bdf0ab15ed5c2afa315b0ab0a4d68c2661562bda502ef42ac293550ab5925642ad369510abb1817c627c156149ab055b370b4156f0ae55e0c82ac7f4dc0ab59b9502ac758d80ab14dd402aefe55ff2b0a0b39126fe563b12df958fb2a7e56f14aef95b2bcabe563acacf958f32a3e562f92f7958502978936f2b16096bcad2ae52f2b1f7173cac2dc54f2b1d4163cac5f250f2b1d597dcac5995772bee016dcac30e5372b09051d337ae561086ab95af62b2e577fe28b95b20385efbe72b410b21016ce5616dad3958e76a4e5739f286c4f1cac7d95472b1e8b61cacf805072b0a677ecac799d7b2b175b6ecac736d3b2b0b7b76cac536d5b2b082766cacdf1d1b2b5ec57acad47856b2b1e396acac24e52b2b76e172cac5d954b2b7e8762cac5d950b2b0ac57ccac7d1418ddb9958bb2b66563eca99958feeba6562fa6a995865eb26562f8689958fe1bc6561846b1958a9eb465614669195e612b86563e16a1958e76b0657901281958b17bfa563ff2be9584fca7a53bd2b14e1320d67a563ecaee95a86baba5610c2ce95f648a3a5629c2f6958b30ada562b16d69585c5a5a563f16e69585fba9a563b16c6958bc5a1a561096fa958fe2aea563a96da958f55a6a562cd6ea958ff5aaa562c36ca958fcda2a562f56f2958535aca563dd6d2958415a4a5617bae2958beea8a56193ac295fb8aa0a567c02fc95ee4aaf256149aa094ee4ac5625392b1f65764ac210d592b5ec5664ac2d0d192b1fc77a4ac236d692b17676a4adc3ed292b0b49724ac2e75492b1d5d624acf6ed092b09a97c4ac56a5712b0a356c4ac74c5312b1579744ac56d5512b0991644ac76bd112b1795784ac2b35612b63e7684ac7b4d212b1565704ac7e4cf149a095c7ecb02563c728095849cbfc563b32bf15860cb7c56e1f69f159d93bbc56d442af158fb7b3c563b5e8f15fba292093ee2b0a675b8ac799dae2b175b4b8ac736dce2b0b7b538ac536d8e2b0827438ad7b15f62b721b5d8ac24e5b62b1f6f4d8ac3064764deb158bb2aac563ecacb15fe8aa2c563c2af3158bb4acc56196ad3158fb2a4c5639dae315e404a8c562c5ec3158fe2a0c570c2a0bf6fe8ac5d957a2b17696e8ac73b56a299d1584e1bb4562c22ad15942db3456a0868d15f862bd4564e36b844da8ac5625aa2b1f654a8aed855ca2b9115528ac5be58a2b0bf9428ac76bdf22b084d5c8ac9535b22b73bb4c8ac5b45d22b2ceb548ac562d922b1f8b448ac762de22b084b588ac7aada22b082b31db644579012e115e70aa84567902c1158513a045613b6fe158f6daf8573c2ade15947abb8533c2bae15770ad45fc17edae15ce12a11139c2b517f470ac2fddec2b88c52b2b6d8563ecad6158b17a58563ff2e615dd0aa98563a12c615865aa18563f1afa158a7099cab742b0bf76d0ae7095342b084d750aff055542b25cb650acdfad142b50d7790ac2185642bec91690ad8505242b158b710ac3065442b1d8b610ac2145042b1eab0b5c7f056bd8abc15a821b7056da421ebece0ac5d95d82b1fff560afcf95982b09c5460ac5d15e82b0cc55a0ac5b15a82b87654a0af0395c82b8415520ac313d882be2250b3f61057d02af8158f3bae05617fed81585aba6056147eecc4f40ac7ffd502bd015640ac27fd102b0a57780ac5edd602b1ddf766274056180290158fb2b8056107aa0158fe9b005739f2801585f4bff962fd2bfe5840cb7f962d1e9fe58527bbf962a9eafe58a67b3f963e1e8fe58587bdf963c1eb7e58ffcb5f963d8697e5851cb9f9616f6a7e58bbdb1f962eb687e5846dbef96120ebbe58533b6f96140e9be5e5f2baf9618e6abe58f329e00b97cb1f6545f2c2694a7f1f3e58fffacf9755cad3e585b6a4f976bcae3e58f74a8f963dcec3e58e6ba0f96151efde58b47af796131edde58627a7796149eede58aa7ab796169ecde58467a3796299ef5e5c522b1e136bcb1fff6af2ea7952bcb0a2572f2c245d4bcb0c3762f2c323d0bcb171f7cf2c267d73cb085f6cf2c597d33cb8a4574f2e73e42abda9e58fffb2797ddca89e584ffbc79614aeb1e58bdbb47963f6e91e58ea7b87963f3ea1e58eefb07962cfe81e58f3fbfb9629febee5f872b7b963bfe9ee5ca12acf13ddcb1ced4b726bb9663d6cee59cf5a3b964276f6e5ab3fadb9629eed6e58407a30932dcbe2257372e1d954dcbc0e56372e96150dcbdc257d72e73e575cb1e776d72c28fd35cb09777572ed0956789aae58400b2b9725ca8ae58540bcb962d02d2e4d972e73e43cedd2e58426a119325cb17657172c7d9545cb1fff6172e239505cb161d7e72c265d79cb1d976e72c5add39cb1f8f7672c313d59cb099f6672c237d19cb1cdf7a72c21fd69cb167f6a72c55fd29cbe2257272c57dd49cb0ad36272c7b1509cb0ac57c72c7d1571cb0c2f6c72c2dbd31cb1fef7472c7fe551cbff656472c7e35b14988e58426b7d93e1cb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5758a6ab15d63a8285758604be5d62bda1688dcbac3005b2eb17654cbac77d5d2eb0bf554bac5a8d92eb1d6344bac74e5e2eb1f4558bac207da2eb4f4348bae05d5c2eb1d5150bac260582eb163104c6605d7296a1f64ff3ac5d957ceb09f96f3afb244ce9d9e758bb2bb9d6138aae758fb2b39d63bee8e758fe2bd9d6196ab675e43ab59d6149a9675f43ab99d610c2a6759be3b19d613c286758ff0be9d61422ba7585adb69d63eb69a758a6dba9d63db6aa758badb29d611b68a758e6dbc9d613b6b2758b3db49d616f692758b23b89d6114ea2758b1db09d617f682758aa3bf1d62df6bc758513b71d730ea9c758b5fbb1d798eaac758f919250398eb1f65463ac20f5e8eb097d5a3af5ed5a8eb68c14a3ac298dc8eb660f523ac5a8d88eb15e3423ac2635f0eb15995c3ac2055b0eb2e3b0b18661d6ba56dfb0f43af46d550eb88750b5f721d71b4a153ec43ac20f5e0eba7b5583ac2d6da0eb1f5b483ac7b6dc0eb175b503ac236d80eb09db403ac2dedff6b16475fdac551dbf6b0a274fdac24e5df6b1e3957dae3ed59f6bd7b504be63ed6107af7b58f91aded610061df4ebdac20f52f6b0a6373dac5e0c2d19a7b58600b1ed63eca87b5841ebeed7536abbb585bdb6ed62ef69bb58fbdbaed62eb6abb5846db2ed639b68bb5851dbced6128eb3b58be3b4ed6187693b58f23b8ed61276a3b5ea78b0ed6102a83b58b8abf6d749e2bdb5fadab76d629aa9db5846abb6d63a82adb584beb36d6116a8db5853185a33eb6b0c015adac20f5ab6b1df54adac2fd5cb6b16a352dac7c8d8b6b0b6342dac7545f36b097d5cdac2635b36b09814cdac5f05d36b700b0b186a6d61272c9b58f1ca26d62ecaf1b5df5aac6d6158a176ee8dac2335236b5d2b70dadab5d436b3d6960daffcd5036bc4c57f5aedad42a7dbeb58600b7ad6e4369eb5844cbbad6fac2aeb58fe3b3ad63a828eb5846dbdad62b4282e0db5ac5d95ad6b16e54b5ac2b15cd6b1f45535ac5dbd8d6b081f435ae9515f56b37f75d5ac5825b56b0b7b4d5ac5dedd56b1f7b555ac5d6d956b08db455ac736de56b0b5b595ac776da56b1ec7495ac281dc56b1d87515ac791d856b0aa7415af72d5f96b154d5e5afb2459f61dcb58400a72d7c96aecb584eaab2d7e8e2ccb58bcaa32d62caaf4b585faad2d63d02d4b584c889a6b296b0ae95278792d61802a4b58fb2b12d6107a84b58eb6be2d629a6b8b584beb62d63e4698b5864cba2d63bc6a8b58efab22d63fea88b58b0abc2d639aab0b5f0fcb42d6132290b58f82b82d63a82a0b58ec2b02d63f4280b58468874c3fe6bfe695f9ac212dbe6b171b4f9adaf15de6bec9133856bcd61002cf358feea3cd75c6af735864aadcd6152ad7358b4aa5cd63d2ae7358b6fa9cd62fbec7358a80a1cd63c7afb35859eaecd78ecadb35865aa6cd63ecaeb35cf1aaacd63a12cb358fe2a2cd62ecaf3358f85accd639dad335d69aa4cd77a6ae3358421a8cd6bd8ac3358adaa0cd7ff62fd35b20385d7b7a6b99356e9ac757d3a6bcd35769aef8d42ebdad358430889539a6b1765469acf5a5ea6bc0715a9ac2185aa6b0ac54a9ac7d15ca6b1e6f529ac57bd8a6ba545429ac2dedf26b175b5c9ac2d6db26b617f782a664d62b12e935e09aaa4d6fc42c935a5b4a24d78da2f135da38ac4d62a26d1358f0da44d61052e13584b8a84d62f160ccae09ac5d7d026b32f77f1ac21857c6b15ed6f1acbfb466c99e35cf6cbb8d7bd2a0af6d71af20d59c6b0b6d471afa8d5ec6ba6355b1af98d5ac6bacd54b1ac2b4c5e4de635fc1a87d934c6b09c3631af88d50c6b87657d1ac2b4d746b08ed6d1ace7ad346bd83505c77a8d63fbaaa358f9eb28d7984a8a35f5eabc8d62ddab2358476b48d617ee9235ec1a87afbc46b1ced511ae73e5846b0bff411afd0d5f86b1f655e1ac32d5b86bacd54e1ac2bb5d86b1f6d561ac7f15986b17bf461ada90cf205f435e21aad0d649aad4358b08a50d7506ae4358507a90d7598a313ae21ac7d95086bacd57c1ac7f15a729b8358aa2a7053b06b1f654c1ac7f153a29e835926aaa0d649f68e00e41ac32d5106b7af5781ac5d95606b1f65681ae4755206bebd5701aeef55406bacd5601ac2b4d006b1f0b7feafef557fabced56feac54553fab3e0177eac799d5fab1cdb67eac536d1fab08277bead7b156fab17656beac27e52fab176573eae62954fab086163ead85fd0fab0ac517537ef56f2665fd2ddeac7d95b7ab1d094deac7f157ba9ebd58bb2aaf563fbacbd58be9a2f56197af3d58be1acf563f86d3d58411a4f561846e3d5e612a8f5615a6c3d58f85a0f57d62afdd5dcca874fb7bab17656eeaed3553bab09e576eafd7555bab876566eae73e51babfea5065f7d75615a6b5d5caeab575736ca158ecaeae1195cbabc39552eac5d958babdb2542eac5d95f3ab1f655ceac2185b3abec914ceaf3245d3ab1e3f54eac2b1593ab1f4544eac55bde3ab0bef58eafad15a3ab15ed7f32647562ecae1d58feea87562fa6c1d58b5ea07563a66fed5ee12afb563e16ded5d76aa7b5769aaeed5f75287cfb5dab7141040773b562a8a8ed592e5bdb57d9aab6d58bb2b5b563eca96d58fe9b9b5739aaa6d5e648b1b56138a86d58562beb563e8abad59753b6b5613ee9ad5847bbab57314aaad58526b2b5610c28ad5a412bcb562f8eb2d58fe3b4b56104e92d58badb8b5611b6a2d58e6db0b562ace82d58bb3bf3563ccebcd5ba92b7356ec5e0c72ce6afb2453149ecd5b8a0855db59ab9cf9666ac2ffd19ab2f277a6af7a54141db4d58bb2b53563eca94d58e84b93563f8aa4d5f1cab1357e72a84d5908abe35613f2b8d58bb2b63563fba98d58be9ba357672aa8d5d3aab23562d7a88d58bf1bc3563fc6b0d58409b4357b84a90d5aeb3b835610c2a0d585b0b0357d92280d58ac5bfd563b16bf558465b7d562bd69f558fcdbbd563da6af558562b3d563e8a8f558421bdd56136ab7558e77b5d563c3e9755b310b9d5782aa1dbed3aac30058eab1d8943aac5d95f6ab1f655daae6555b6ab) (ReplayFast.packedGroup 6 0xf64dac92ad937c09ad64d8661a59361686e64daf62a99362f8ec64d8fe3a1936104efa4d8613ae936144eda4d8bada693611b6ea4d8e6daa9362db6ca4d84eda29361776f24d8603ac936134ed24d8aa3a49362ecee24d84dda89363ccec24d8403a09363db6fc4d9928af1367c02ec54ee26c2005389b15897626c5d95589be6f56626c2c45189b17117a26c7c45689b16e56a26c5395289b1ce57226c2b15489b1f456226c74c5089b08177c26c285d709b1d4b6c26c2d2d309b1d8b7426c5e2d509b0bab6426c26ad109b0a4d7826d96e5609b42a16826c9d3d209b5ec57026e46354a89a04d8430a5a33809b1fff4026c2ac5ff1b0c375fc6c2addbf1b15b74fc6c5edddf1b0c7743c66be362c12cf8da55ca3e363ee2f78d85b8ade363a82d78d8be4a5e363ab2e78d8b32a9e361872c78d858287c530f1b17657dc6f6e35771b09c50fab76e363eca9b8d8fe2bae37a31aab8d85a1b2e36bd8a8b8d8be3bce363f8eb38d8413b4e36184e938d8513b8e362eb6a38d846db0e3639b6838d8b6dbf63613b6bd8d8b9db763617769d8d8603bb636114ead8d84d3b36362a8e8d8d8bb3bd6361376b58d8f33b5636100e958d8f6db963664a2a58d9f00b16366f8e858d8526be6363b12b98d8bb2b66363eca998d8562ba6363e8aa98d8eebb26362fae898dc82abc6362c12b18dc62a8983ba31be5f54f466463616f6e18d9a559e83b431b0b7b60c6c7ded031b175b7f46c736d7d1b0a676f46c2a9ddd199e8dd2fab3a33dd1b3e015746c29349149ce8d8bb2a3a376d1af68db0bfbd2936d1b17656b46fc155e949968d8fb2b9a362fa6a68d8fffb1a37e51a868d85f1bea361666ba8d8b99b6a363cae9a8d8aabbaa3614eeaa8d857fb2a3613fe8a8d8ffcb9bd3e51b1fff5946f7435a51b08394946c5f65c51b1ced5146f5235851b1e174146c545df91b0a375e46c767db91b1f9f4e46c297dd91b09c35646d7b15991b0a274646ef785e91b09db5a46dfe0c29edd48d8fffa5236a2c6e48dc246a923614aec48d8ea7bcfd3091b09c37c46e7c35711b0c016c46c7625311b17657446c7445511b0a916446c5a45111b09e77846c765d611b08576846c315d211b1d577046d7b15411b1fc76046c236d011b674f7f86c2fed7e1b1ef96f86dcf043fcd9f0d8bb2bbc378e1aaf0d8473b3c363f2e8f0d84abbdc36bd8ab70d8513b5c3613b6970d8f6db9c366f8ea70d84e28739b8e1b17654386e6c35f61b0ad75d86c5addb61b1db7457a66c362ecaeb0df986aac363e9ecb0d8abfa2c3639fe8af4f986e8c35661b087f6986d7b15261bd3317186d010c144da30df37ab0c361786830d8f27b2bd3fa1b08015e86c2205d419dd0d8fb2a74363ffeed0df806ab437701acd0dff06a3437ca1af50d851bad4363f3ed50d852fa54363ff2ce0cf286e64354a1b08e76286c2b5d0a1b15377c86c5add721b1db76c86e29142e6d990d8fb2ba43639daa90da519b2436d466890da8b1bc437981ab10d8ffcb44379c1a910d8e7fb843612aea10d8fa7b04362afe810df922822fbfc1b0a255f06c245dbc1b0c8f4f06c5c7ddc1b099f5706c2e7de5e9ce0dc906a3837cc1af60d8b76ad8367dd6d60d989da583617eeaee4f306e18354c1b159f6306ee0d4113d860d8400be836a2c6ba0dd506b683611029a0d8bcbba83708ca0c96d506c32d5941b1fff4506da8cde41b96f55906ea3d5a41bbde10ffb648362c22e20d8e76a8837a81ac20da8b1a08369466fc0db519af037981adc0dc206a70361786ec0d8f27ab037148a0b3ee606c7ffd181b1d4f7a06c23fd681b8a450b9f750363c2e940d8447b90363a3ea40d8acfb1037dd4a089ec206d28cdf01b6a33547a6e0363a22d80d84f3a60362a2ee80d8f8baa0363b2ec80d842ba2037148a0a96f806f4035601b1ced67fa740363eca900d8fffb8036144aa00d848bb0036191e800d8b8fbffd6133ebff585cfb7fd62f3e9ff5842fbbfd63cbeaff58ffcbabd39feb176547fac7d95efeb1fff5bfae6fd5afeb1d114bfac239dcfeb159753fac7e5d8feb0a5743fac255df7eb1ff95dfac2715b7ebe5f50e7366fd63ffeebf5e9faaafd63a9ecbf58fcfa2fd63bbef3f58b3facfd611feccf4e9fac7d9527eb1ff971faf7bd547ebadf561fae27d507eb161d7efac765d7beb16b76efac55fd3bebe83576faf97d5a661adf58a8bb37d6146e8df58f4fbd7d614beb5f5f41ab57d77bc295f58a7bb97d66f8ea5f585adb17d629b685f58f6dbe7d62eb6b9f58e6db67d613b699f58453ba7d63ccea9f58513b27d67c023022c4fad458de3ebe1f558fac215da3eb1db748fac73fdcde9e1f58bb2a87d703eac1f584f3a2bd303ebccf57f7ac2b5d7deb1f4f737a77bd618ae9ef585dbbbbd76deaaef585adb3bd62eb68ef58453bdbd6149a33f6db7ac9355adeb37c74b7aef7842fede6f58bb2a9bd751eac6f58647a1bd62e3efaf585cfaebd62cbedaf5f4f2a6bd63e16eaf5d97aaabd610c2caf58e76b33d315eb09f933a77cbd7148a0c9ed97ac73b5a5eb1765497ac7d95c5eb6cab517ac73dd85eb1fc5417ae33d5f9ebfe755e7af93d5b9eb0ac54e7ac7d15d9eb166f567aed19413ddccf592e599d3b19eb5ec57a7ac5f1d69eb175b6a7ac5ced29ebfe75727ac5d9549ebcc91627ac5a7d09eb0ac57c7ac7d1571eb166f6c7ac27bd31eb14f1747ac57b468b5a8f58ec4b23d62eca88f58fb2bc3d63fa6b0f5d79ab43d6163a90f58b8eb83d63e3aa0f5844eb03d6109e80f58a6fbfdd618febf758ebfb7dd619929f758b64bbdd7f98aaf758f85b3dd639da8f75cf3abddd61086b77584e1b5dd6bd8a9775e43ab9dd62f8ea7758fe3b1dd6104e87758513bedd62eb6bb75846db6dd639b69b7584edbadd61076ab758f1db2dd62e768b758b23bcdd62c76b37585fdb4dd62a8e93758b7db8dd63db6a375b655b0dd63bee83758fe2bf5d66f8ebd758526b75d772ea9d758600bb5d62ecaad758b72b35d6158a8d758fa2bd5d77fe2b5758bb7b55d6103e95758b5fb95d629e2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec57c36ea1b570db14e76c36c24dd30dbecad059b7a1b616eab834d436e41b590db09174436c323de0db171f5836c597da0dbc02d74f2641b79f5ae06d85ffa81b74b4ac06dc3b2a01b7695affad8f7fafeb6147edfad8b1fa7eb612eeefadc9f8abeb7b15a0b2ee7d6c5d951f5b1f657bd6c7f756f5b09c56bd6c7b152f5b9bad73d6c2af54f5b1e5763d6c555d0f5b0a777dd6c20fd775b0aff6dd6fa2b42a5d9bad8400baeb63ecaabadded6b2eb619028bad8e88bceb611ceb3ad8b8bb4eb63f2e93ad8e73b8eb63bcea3ad8ffcb0eb6189a83add026bf6b72a9afd0cded6fb6b5bb5b1e4f4ed6c7b7d8059edad8fb2ab6b7335acdad85c6a36b72b5af5ad8ffcad6b6179ed5ad8b07b00b32b5bf9ad72d6c22554b5b1f1762d6c54dd0b5bb54d05e77e6b7ba9ab9ad8526b66b62b1ec02cccd6c7d95d35ba1ad54d6f00b5935b09e744d6c2b5de35b1e8f58d6c583da35b1ff948d6ebcd5c35bf62d5bec686b63ecac1ad844aa06b63e2efead8a9bafab6179edead8ffca7ab7215aaf34f756c7ba55d5b1ee76756c735d1d5b098f7b56c253d6d5b08cf6b56f00b4159d96ad8600b9ab6107aa6ad8569b1ab70eca86adda56beab739f2baad85f4b6ab62fd29aad8e6bbaab62d1eaaad84c7b2ab6129e8aad8aa7bcab6119ed2acd956e70543b1dd2ad8fb2a4ab6196ae2addff8a8ab7f692c2ad8626a0ab61086fcad8f07af2b7a95adcad8ffca72b7431a0a38f656c7d95595b1ed76656c7fe580998cad8bf6bd2b7a38aaff8da56c7b9d4b09d4ade256a52b6131ee4ad84a7a92b7974a1d8ee256f3095095b9cf97c56f1d95715bcba5065f762b63eca98ad8ffcb7f33d15b1ff95456c31355c69c8ad8626baf53115b1f657856c779d615b1ff96856e81352a9990ad8426b82b7ec5a1d5ed056c7c7d815b0b5f4056c2935ec59ff2d8bb2afcb62a8adf2d8b72a7cb6138aef2d8f62abcb6158acf2d8fa2a3cb6181ef72d8e97adcb615ded72d848fa5cb7c79ae72dd196a9cb61086c72ddff8a1cb6189afb2d85dfaecb7bceadb2d8a78a6cb62b16eb2d8ec5aacb62c36cb2d85eea2cb62fbaf32d8f2eaccb6193ad32d8b04a4cb62bdae32dfa62879b3465b1f656196e54b5065bfe2d7e96f14b57a5b0b5b6e96c7d6d3a5b08157696c58555a5b175b6696c236d1a5b0c077a96c541d6a5b08856a96ebf641489952d8eacb94b61812a52dd3708d6638a5b1f654296ff8b5f25b0b5b5c96c7d6db25b14db4c96c5d6dd25b08db5496c736d925b173b4496c301de25b0a875896c541da25b09bb4896cc945c25b6fc55096c7795825b16654096c9ca4a549fe2d8600af8b665aade2d8ea0a78b62ef6ee2d8fb8ab8b61132ce2d846da38b6140e0c84fb16c5d956c5bfa2d6b16c279d2c5b0ad77316c7a3d4c5b1ec56316c583d0c5b0c4d547a7e8b7545aba2d844ab68b63e2e9a2d8a9bba8b7bf9a6420d516f10b5945b08974516c74dde45b0adf5916e48b5a45bfb490be7648b62ecae22dc116a88b610c2c22d8626a2bd3045b17657e16f70b5785b09c50b7b770b63eca9c2d8fe2bb0b6189aac2d8bb2b30b62dca8c2d8562bd0b63e8ab42def3ab50b612de942d8ef7b90b6ba56a42dcba687d7b885b17654216c5515f05b16e55c16c7b15b05b1f454c16fc0b5d05b9fcd5416c2e5d905b1eb74416c3135cde9f02d85f3ac0b613aed02dbee0a40b6145ee02d8626a80b7ff9a674ee016c3135005bcc916f3a7ff3610c2d0ccdfe6fed24145ddfcd8626bf5333f9b0c4d49e67bf36189aafcdd79aa8f339f9b0a3747e6c223def9b0a8f5be6c2c7daf9b1d9f4be6c297dcf9bc0e553e6c2b4d8f9bfbcd43e6f4b94113dfbcd8bb2aef362a8adbcd84e2a6f363d8aebcd8a7baaf378a9a15cee5e6e73e412ed8bcd841ebcf362cfaa784d9e6c2dd5a5c9d3cdcca6b0553279ba04d6ee678f36189aa04cd1e6c2b4d879b34a941e6c74bdfb9b9ccd5ee6e11943f9dddcd8fb2a7737d39aedcd862bab7371b9acdcd8ffca67331b9b6cab7ae6c2b9d6b9b99cd6ae6c5d952b9b592572e6ff9d54b9bcc9162e6c7a5d0b9b0ac57ce6c7d15739b0c176ce6e63d42c2d99cd9a5482f9bd39b083d54e6c7f4d939b9ccd44e6c288de39b162358e6c788da39b0bb748e6ff335c39bc1cd50e6db2ac2fedc1cdd166a0737259afecd84dfafb37e59adecdff3aa7b362ecaeecd8ac5abb363b16cecd8b72a3b363a96f6cd8b0dadb3617bad6cd8beea5b363cbae6cd864ea9b37130ac6cd8b9da1b363e76facd8badaeb3611b6dacd84a3a6b363c8eeacd84c6aab363feacacd8468a2b3613221d30f966c7d95659b17156966df8bc64a192cd8fb2b8b363f8adcccd166d74ad859b17654166c5b95bce9fccd8fb2af3363ff2dccd9a54878bb399b17657666c7d95599b15456666c5b95199b09c57a66c7b15699b0ac56a66c7d15299bd34d7266f4335499b09d76266c2f5d099b1fd77c66c7fe5719bc8cd6c66f5f65319bde757466f3245519b15ed045b723362e7688cdda32bc3362eb6b0cd8be397b13a19b1f654866fbd35c19b1ff95066c2fe5819bc8454066c273dfe9b16cf5fa6f5d35be9b5d2b4fa6fb2458dc1ef4dfea6abd37908acf4d84e7a3d37769af74d8421add377fe2d74d8417a5d3629e2e74d8af6a9d362c12c74dd022a1d3668b6fb4d9ad3926bb769b674f6da6fb245369bcc9175a6d3695569b082f65a6cc945169bbb8579a6e2615669b3e0124d774d363eca934d846bb8d364e1ea34d8ffcaa3d3869bfb490f0760d3708ca1736fea6c2b6551e9bd4d856cbb533ba9b0b754ea6e039508c9ed4d8400ab5375e6acd4d8540a3537809af54dc23282cdb6a9b1e376aa6c237d51e9954d8fb2b95363f8aa54dee26b15362eca854d8562be5363e8ab94d8537b65375c9a1eeecca6c3005d29b1d8954a6c7d95929b5ec544a6c5f1de29b082758a6c289da29b175b48a6c736dc29b09db50a6c5ced829b0b7b40a6c2a1dfc9b09bb5f26c799dbc9b1edb4f26cc945dc9b3e0157c66b9363b12ce4d8fb2a3936149a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b1d77cec7c2d5f3bbb9d67ceeb0351f3b9b1d7bcec73b56f3ba29d6bcec78bd2f3b0a4d73cec5d954f3b9b1d63cec2b4d0f3b1f0b7dcef5a753f99bb9d8bb2b6e763eca9b9dcd8ebae763e16ab9df6ceb2e77453a8b9dd9cebce763ff2ec9cd9cec5d95a73b9b1d49cec2b4dc73b1f0b51cef5a75873b1ced41cef4b95fb3b1fcf5eceff535bb3be3cd4ecec2e35df99ed9d8bb2ab6763ecacd9dcd8ea367615a6f59d8f85ad677ad3ad59dd4cea56762df2e59d8ffca9677333ac59d8626a1676e47ef99d8e76ae67610c2d99d8526a0f33333b176574cec7b153639a99d8bb2b2677363a899d8569bc6763e16b19d8e76a02b3a33b176548cec7d95c33b9b1d50cec2b4d833b1f0b40cec2eddfd3b16775f4ee8a75bd3b09d74f4ec7fe5dd3b1ced574ec31359d3b80ad474ec5d95ed3b9b1d5b4ec7c2d0699d69d841ea5a763ffee69d844aa9a763cfac69d8b8ba1a76126efa9d8f47aea76163eda9d8e6fa6a7613beea9d8aefaaa7617beca9d841fa2a76187ef29d9722aca763ecad29de14ea4a763ff2e29d8be7a8a772f0a9b1ce14ec5d95053b9b1d7e4ec2b4d793b1f0b6e4ec73b5393bb3cd50567b277148a1fced64ec2dd50939cc9d8fb2a3277363af49d8ffcad27639dad49d8bb2a5277363ae49d8569a92763e16c49d8626af533093b17657c4ee6c75713b1f0b6972762762eca989d8fe9ba2762c3aa89d8439b22762b2e889d85cbbc276156eb09d8f5bb4276109e909d8527b82763d3ea09d8a6fb027615be809d863fbfc7614febf1d8ebfb7c7616fe9f1d8bb4bbc763ecaaf1dcd8eb3c776e3a8f1d8ffcbdc772f0a0a2edb8ec5d95ae3b9b1d4b8ec2b4dce3b1f0b538ec73b58e3bbfcd438eff535f63b0b8d5d8ec7e35b63bf62d0a9f66c762ecaeb1d8fffaac77e83acb1d85b4a2c7781caf31dd2d2acc770ecad31dda56a4c77858ae31d8bb2a8c763ffec31dfc8ea0c775a3afd1d84ffaf4762f6edd1d8eefa74762cfeed1d847fb48e35a3bd51d668ec735d1a3b098f7a8ec253d6a3b08cf5a02754762eca951dd972b9477c44aa51dee12b14778eca851de612b48e3f23b1fff5c8efa475b23bb21d4c8ef2f343f6de91d8600aa4763ecac91d841ea24763ffef11dc376ac47617d2d11d8bf4a447639aee11d8b47a8476131ec11d8627a0476129efe1d8aa7af876169ede1d8467a7876299eee1d8567ab8762f1ece1dc580a38763c1ef61d8f61ad8763ff2d61d8412a5877230ae61d851ca9877d10ac61d8ff6a187616f6fa1d8fbdae8762eb6da1d8e6da687614ceea1d8553aa877aa0aca1dd746a28775bf2f21db7198763b643b1fff690efabb5243bdc1d710ec5edd443b1ddf610ec59fd043b0aed7e0ec5385783b0c4d218a7707739f29c1dc5e6bb07765caac1df112b3077d3ca8c1d8b1fabeb3e83b17655a0eeebb5a83b0c014a0ec7625c83b1f65520ec7ffd883b86ed420eef7b5f03b09ff5c0ec57fdb03b16574c0ec5eddd03b1fb7540ec753d903b0b4f440ec7e7de03b085f580ec777da03b0bdf480ec59fdc03b1e7f500ec23fd803b14ff400ec56fdffdb1dff5ff6c7fddbfdb0c254ff6c3075dfdb2e4557f6f9e159fdb922547f6f4695efdb08155bf6c5855afdb17154bf6d2fe5cfdb092f53f6c299d8fdb166743f6c799df7db09675df6c5d6db7db08db4df6c736dd7db09db55f6c5ced97db0bbb45f6c31ede7db14db59f6c76eda7db83ed49f6d78bdc7db17c951f6c202587db4dc167c260fb63ffefdedf41285cfb7bdbd9ed6ef6c257d3bdb17ff76f6c5dfd5bdb0bff66f6c79dd1bdb16ff7af6c7bfd6bdb0a3f6af6c557d2bdb163f72f6c25dd4bdb0acf62f6c5d5d0bdb1ccf7cf6ed09573db2e4557d6767b62eca99ed8fb2ba7b70ddaa9ed8f45b27b74dda89edcc82bc7b63dd2b1ed8e6bb47b6151e91ed8b47b87b6131ea1ed8627b07b6129e81ed8aa7bfbb6119ebeed8a67b7bb62f1e9eed8ebbbbbb6184aaeed860eb3bb76dda8eed8ffcbdbb7a84a1e0edb76e2a15addb91854b76c7b0dcddb80850f0769bb62ecac6ed8527a4b130ddb08cd7d76c7db535d9baed8f73b6bb62ed2a584cd76c845595d9eaed8fffaabb7df0a14fee576c5d9515db1fff7976ea3b565db0a256976c545d25db08377176c28dd45db0a8f6176c2c7d05db1e9f7e76c567d79db1d9f6e76c7e7d39db0a5f7676e63b559db0ad36676c5da519db0c4d7a76c5d9569db1f656a76c551529dbe86d7276c271549db1ec56276c227d09db14f77c76c573d71dba04d6c76c7fe58a9998ed8bb2ba3b62ed2c0e4d476c562591db17d34476c7ffde1dbfb6d5876c7875a1db091d4876c265dc1db0cb75076c7e3d81db0c4f4076c237dfedb1fbf5fb6c59fdbedb097f4fb6c5d95dedb176957b6f88959edb15dd47b6c586deedb091b5bb6c762daedb084b4bb6c562dcedb1d1b53b6c25ad8edb6bc543b6c3135de69fb6d8bb2aedb63ffedb6d8aa2a6db62dcaeb6d8f72aadb72adacb6d84ffa2db62bfef36d852bacdb62caed36d8bdba4db63f6ee36d8ea7a8db6169ec36d842fa0db63bbefd6d85efaf5b63cfedd6d847fa75b629feed6de016ab5b63bfecd6dff7ca35b63ffef56dc656ad5b63feed56d8a70915fb2adb176572b6c7d954adb083d62b6c7f4d0adbae6d7cb6c29f572db167d6cb6c2f8d32db0c1374b6c284d52db161364b6c784d12db1db378b6c2ecd62db095768b6c755d22db0c7770b6c59dd42db1f4f60b6c7f7d02db1cff7f36e9e157cdb0ad36f36c7b153cdb1d2f7736c7fe5fe59ae6d8bb2b39b63eca8e6d8fe9bd9b7c4dab66d8439b59b62b2e966d85cbb99b6156ea66d8f5bb19b6149e866d856fbe9b618feba6d853fb69b63afe9a6dfe62ba9b7d0daaa6d8569b29b63d8a8a6d8a9fbc9b6145eb26d8ffcb49b7cdea926d85c6bd8b3c4db17655136c7d9584db96ad4136fbab5f8db946d5e36c2f0db8db17974e36c215dd8db09b75636c76dd98db09df4636c5bfde8db1ec55a36c58bda8db1ff94416651b7d0dae46de236a91b63ceea86ce236c5d9508db) (ReplayFast.packedGroup 5 0xfbdd8b41aef761506156cedeec20f537bb08d575eec7bf43a59abdd8feeb2f762fa68bddec4ebcf771bbab3dd8f9eb4f76178693dd8f99b8f762f2ea3dd842bb0f76136e83dd8edbbf776129ebddd85cfb777639fe9ddd865abb7762ecaadddeb4eb37762ed2c8acc6eec5d95ebbb86ed5aeee6c75abbb9edd4aeec2f8dcbbb155752eec21dd8bbb0a7742eec233df3bb165f5ceec2bfdb3bb1dbf4ceeea775d3bb09c504076a7762ecac9dd8fb2a2777363af1dd8569ac7763e16d1ddeb4ea47762a8ae1dd8f72a87763d8ac1dd8fa2a0776158afedd8a97afb763c3ededdce6e873bb3dbb1589776ec5d955dbb1f65676ec5f4d1dbb86ed7b6ee6c756dbb0ad36b6ec7c2d2dbbd69d736ef13754dbb1e1d636ec24750dbb09977d6ec765d75bb0cb76d6ec5add35bb0c4f756ec267d55bb087f656ec55fd15bb0abf796ec32d565bbacdd696ec57dd25bb1545716ec7b9545bb1ec5616ec7d1505bb0ac57e6ec30bd79bb1fef6e6ec2dbd39bb1ff9766ef8f35a799acdd8bb2b3377363a8cdd8f85bd37616d2b4dd8aeeb53762c3694dd8ec5b93762b16a4dd8626ab7e389bbfb5d426ef9d75f1bbd0dd5c6ec73ddb1bb0c0f4c6ec5fddd1bb1ce7546ec7d5d91bb1d77446ecb915e1bbac9d586eee9757cb9d0dd8bb2a43763ecae0ddcd8ea8377ad3ac0ddfbaea0376122eff5d861bafd762c6edf5d8b47a7d762f3eef5d8f2fabd763dcacf5d8f62a3d77a8da1dcefbaef6d756ebb09576baec31dd2ebb2e45752e79d763b12a75d8ae4b1d763aae875dedae82b9bf6bb17655daec27153639db5d8600a6d762ecaeb5d8fb2aad77363acb5d8569a2d763e16f35d8aa2acd763dcad35d8f62a4d77d0dae35dd6aea8d761482c35d8e88a0d7629cefd5d862baf57617cedd5d854ba75763ff2ed5d8526aa8b35abb080166aec5d951abb9b1d7aaec2b4d6abb1f0b6aaef5a752abbc95d72aeee5754abb1f0162aec239d0abb1f977caeff974192db95deb4eb6577d4ba995d8558ba5762b6ea95de64e87b5b92bb176544aee1bb5e2bb9b1d58aec7c2da2bb1ee748aec735dc2bb16d750aec553d82bb178f40aee09756559fe5d8626a22b37cbba99d0f7b7797618029e5d841ebb977ad3aae5df32eb397612fa8e5d85acbd97629a6b65d8f22b59762c72965d8a848d353ccbb0c01532ef5a758cbb0c99432ec764df4bbd4c50b1c6e9763ecada5d8ffca69764e1e9b1cf52ec5d9554bb86ed652ee6c7514bb1f0b792ee117564bb16d7692ec553d24bb14cf712ec5e3d44bb825d612ee29143b1d825dcd8ebf17639dabc5d8bb2b71763eca9c5dcd8ebb1763e16ac5de1a6b31763f8a8c5d8626bd1764b96b45db3a7b51763e8a945d8562b917610c2a45d8f87b11772e9a0b0ec22ec7d95f0bb083d5c2ec7f4db0bbd19d4c2ef7e75d0bb0c13542ec284d90bb1613442ec784de0bb905d582ec7fe5a0bba29d0e9764177363ae05d8e76a81762ecac05dcd8ea017615a6ff9d8f85afe77ad3aff2cefcec5d953f3b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbb3dcd8eb6cf79a7a9b3d8512bacf62a2eab3d841bb2cf6151e8b3d8f4fbccf62b3eb33d8fcfb4cf63d8a933d8fb2b8cf62b9ea33d8ffcb0cf62eca833d8bb4bf4f62ecabd3dcd8eb74f615a69d3d8f85bb4f7ad3aad3df1e6b3f339a7b1765469ec7ffdea7b86ed5a9ee6c75aa7b1f0b4a9eeaf75ca7b09ff529ec57fd8a7b0a57429ec595df27b17b75c9ec7eddb27b0b4f4c9ec217dd27b167f549ec79fd927b08ff449ec53fde27b15bf589efed75a27b1ff7489ec5515c27b16e5509ec7b95827b1ec5409ec7d15fc7b0ac55f1ef3035bc7b092f4f1ec587ddc7b14ef571ec53c59c7b1765471ec7d95ec7b083d5b1ee6c75ac7b0ad34b1ec7c2dcc7bd69d531ec32d58c7bf83d431ec7455f47b0b155d1ec5f95b47b0c154d1ef4be5d47bb7f1551ec3135947b158b451ec2185e47b1d8b591ec586da47b17dd491ec3275c47b15ed511ec9c6d847b289b411ee1115f87b16095e1ef3965b87b232d4e1ef9315d87b42ef561ec5ced987b0cbb461ec5d6de87b16db5a1ec241da87b1d274a1ef7975c87b0bd9521ef6f75887b1e45421ec2a0c2b85f83d8bb2ae0f6107ad83dcd8ea60f615a6e83d8f85aa0f7ad3ac83d8626a20f7bceaf03dd026ac0f62b16d03d8ec5a40f62c36e03d85eea80f62fbac03d8f2ea00f6193affdd8af6aff764e36dfdd8b04a7f7668b6efddd2a2abf762e76cfdd8f9da3f761976f7dd8badadf7611b6d7dd8b6da5f763d8ee7dd8663a9f763a4ec7ddedeea1f762b86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdabdeb4ea6af7c97aeabd8f74aaaf613cecabd8a6ba2af615aef2bd8647acaf6109ed2bd8b27a4af63c9ee2bd8ea7a8af63e9ec2bd8aa2a0af63dcafcbd84e2af2f63d8adcbd8fa2a72f6158aecbdf436ab2f62aeeccbd8b07a32f62e1ef4bd8e87ad2f62b1ed4bd8ffca52f7c79aae4cf25ec2005497b1765625ec7d95097b1fdd7c5ec7ffd717b9b1d6c5ef5a75317b873d745ec3255517b0a95645ec5a55117b1e95785ec2c5d617b1f17685ec78dd217b1537705ec263d417b1d1f605ec5c7d017b08df7f9ec537d7e7b16df6f9ec7b7d3e7b1ddf779ec5f7d5e7b1fdf679ec54051e7b1e3d7b9ec2cf56e7b0cb56b9ee66752e7b0bcf739ec7fe54e7b0c4d639ec5da53669873d8bb2becf63ffe) (ReplayFast.packedGroup 0 0xd6bdcd8ea5af639dae6bd8bb2a9af63ecac6bd8fffa1af7363afabd8569aeaf63e16)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = true) (b28 : f 28 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 57, 73, 97, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 57 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h57 : (2 ^ 57 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h57, h73, h97, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 57/2=28 by decide, show 57%2=1 by decide] at ek; simp [b28] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b28 b36 b48 b103 b107

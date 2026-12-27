import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 13087318147) (leaf 13087334531)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114910844559497))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504530632850))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 18143619768329) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462601)) (.fork (leaf 101715094446217) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 15944730714125)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 22542605918217) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 103915460010125) (leaf 130303739076749)))))) (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810447) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403519221927) (.fork (leaf 105015105904783) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 130572843752768134553338000)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 65424633258007)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030286625992909299906)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107132035269))))) (.fork (.fork (.fork (leaf 128107132035209) (leaf 128107668906121)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 61028197556295)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 117112149942421) (leaf 134704470319253))))) (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 103367511432038939215151174)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)))) (.fork (.fork (leaf 135804653068499) (leaf 122609976631447)) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))))) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338361987240)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710749391465442033838) (leaf 1974385)))) (.fork (.fork (leaf 62129856946257) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8255332443) (leaf 8255266907))) (.fork (leaf 8255135803) (.fork (leaf 17114833147) (leaf 16846315739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4325665)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4342103) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4325721))))) (.fork (.fork (.fork (leaf 4342105) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4505997)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4489649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 4424145))) (.fork (leaf 4489681) (.fork (leaf 4506065) (leaf 4407763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4506093) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 9663807499) (.fork (leaf 1138707) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 13422911560) (leaf 745483))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (.fork (leaf 942091) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 9663832080) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 9664421904))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 9664618512) (.fork (leaf 136349106503696) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 1335315)) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1597459) (leaf 13422362643)))) (.fork (.fork (leaf 13691412556) (leaf 745491)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10939990040) (.fork (leaf 10201030680) (leaf 112160387203096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1597475) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13691543628) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 876579) (.fork (leaf 1990691) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 98967589650476)) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 11677491246) (.fork (leaf 112161863598126) (leaf 11677687854)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 11677884462)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (leaf 12214689846)) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13690830907) (leaf 14227767355)))) (.fork (.fork (leaf 14362001467) (leaf 1531995)) (.fork (leaf 876603) (.fork (leaf 942139) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 745539)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1597555))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (leaf 117661971955796)) (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 136353669906516)) (.fork (leaf 14362042454) (.fork (leaf 14362173526) (leaf 14362239062)))) (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 16643981419) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ebe049e44a3012790a828542433ca3ff91ffe05e102f102f18178e05e4033f03bbc0ef0079603d801f541f6e07dc03faa1fd81fdc07f803fc8128009440cf6033e14e440fc4d7c745a31649c0f44897605df964a41fec8d1f2c9591ef00a524542867334564220d8a982a121a4a0bf41509092258eb4623164390b9a124f2c8c03fd90d2432b56a5503a990de238487add054142a123ff919be0d1f0295017480fe4d8792c79452c82a0a15091ffcd8f107fb2347c0a54590542c4d8f382a0a15091ffcd8f54e5822ed80fe4d7da29cb81414b17a040042a0a3ff90a0a580b7247054247ff30ce512ef61d20a84869205df0cad58672d7071d4d054247ff3625d148e055402aa96338b1ac58e007fb22efac14415050a848ffe468f9635d39608bb603f935f6ac5fd60a07ff415051ffc85cd2a5c152cc1fec8d1f0314454287ff2217cb19285cd2a5c588082a0a15091ffcd8ac4e5822ef8176c0ff643f92347c0a0a06282c5c06e1019ce8f974328d8ad82a0a15090dd4bd7c434a81510151c06d019c315f081f2e8a560f8b0ffe619cb62a192044aa9eb7415090a580f974d13a1b650db88d27034d0353c0d32587903f935e64120e07ee59219526c787c1505b056885f2c49014a2c43c3ff90b9a588b07fb217480fe4d878b0e9054247ff21a48a95561d20a848ffe6c3f83fd90d240bbe2b848db9ec3a415051ffc8d1f2c3a81fc9176c407a42a1225dc385cdb9e16fd61ce0b4a3c3e0a828ffe4282818a07246d85c0787a25bc169c3d7c03f42339d193c585f03f7272c0179e0568219ca507888954e5cafbe92d56555054142a1225dc6dce8a0f1b0090ce50dda8dde437824038396086ee06ef81bc40e5a071e070b01c60b0728d27036c8caa90dd48dd75ebe21a540d300544054701b400d6233862be1160c8270415091abc0d9f037481381af841b8404cf01f151f2e853c0b0282abd374213fa1ffcd81b2c138dece18bc15091ffc8aae04bb8e1211e1e86f105a701bc01cde0ea61b8407e88200215051ffc85cd0e5822ef8176c0ff643f92347c0a5457da0282818a07246d397027b15fe865549b840673a33990db48c9f033001a548b3a06ae06d381381135c8906021285c08200215050a8486ea46ebaf5f10d2a069804b701510151c096f036801ac4670c0f0f6be1040991f2e8a0f0e4181f150a78100e0f9f214d08f6e1eea0800854144b78c90d6a5424beafa086d9436d21b711a4e0695034d0367c1b4e0699af831c9329cb8caa90dd286ea469381a541b4c06d0af830ffe6b70a3118af808bbe648106513bbb53a908010ffe5920215050a848ffe466f81a48af6c0f0f4283579282a1225dc16ac549b2a55105f80fdc87a24d13a1b650db88d27034d0353c1b2e06991929152880fe4d7991b062f0d035a605082027016390f7487e842af354f82a1214b80a5807c547cba11d4120ed2360a82854247ff35d6d148e0aa702aa015340a5c052c052f01f151f2e87a243120689d0874096f036ca1b690db88d27034a81a681a7c0d4f06af01b541b1c0d9e034c8231d08c8bfd0445795db516fd5bde08008fff02eb211d4124e84210d5f097900af407e8426f216a06eae099e04cf83dfd0a028c7b167d05416bab21520ad5484ddae9305416b95a2df8ac723feb088915cb00f44896f2ba4101380fd0843a210d9a2787ff8217c344e86d9436e2349c0d340d3e06a78367c0daa06990463a11917fa085d642003086c08b007e84203216a0a0528410020901bc416cc8c9e7d6f3456a051054142a121fc9ae0c896e04b781e896f528b1f0d13a1b650db48d27034a8365c0daa0d9e06d38d56021b807ba47bfa28386da2345622c30d5550de20e16072f01d201d3c365b67c03662837826a590de2e122344e86d9436e2349c0d340d3e06a781a6435f608c7423235be47fc0dea6addc111202003086c08b007e84203216a06f6684102a16092f870b21c310de206f407530fadd42c28ed71aa40c93c0fdc8f9745cfb61882a0a1509a78e124f2b5b90ce512dc0aae02aa025dc12ec11124787a1e891c2c870c437881bd01d4c0ed72b5d83fd97d6ea1615927832fc6a980f9743f921494120e05c146d32369d1a4e069506a781a51921c15051ffc8d1f029542d382a0b5aa1148e054802a491f590a8486922b5603c3d12eeee1aad54c36e842f0541429437a982a0a15091ffc8fff2a4aa1a381a3e0545054782a581fecd54749fe016a01e1e87e86ab8a2df8ac60885f02c402c3828161ac507bfa1ee9141c562302eb217610b5c04910200219e9ab2256390889159b10ea28ea6437701bc40e5a0e8e03a681d900ed43649433c233bd17be0c9e066b01a011f2e8cae03e2afce108ea0402ac75093e42a122fd90cf4d64a4378839780e900e9e03b501db88d8ab6495aaf2129814dc0bdf02fa01d91155e86804377014f01c0c0e7f03a2016b0ac980b9743348d5304a3a181a0802884f123d0bf65f5ba8585193c0cbf066b019a41f2e86064607019600f8acf8d5f9c211d4090404c64ffd0709470b21c310ddc06f1037a01d901d4c0ed76abd054247ff955d828161ac5210d954301efe87ba4507158750b5c05d6436aa36b91a4e0d2e069301a81ff041fb9ab2256114889238590e1886f1037a03a987d6ea161476bb54c82a1217e90cf4d5dc595aa16180ea28752475323a9d500e06ee06ef81bc41bcc07a2439683a380e9a076c03a281da88d8ab64943a0829b817be05f402d602abd0d00853c07cbb578c1a1c86342af3017f9158e55514a12813487e706a321ffc863e04d31aaf833a032b8172e87c54240811d47ada249e0bf48bf647ff340a0ab3a55ca4378839bc7d6ea161433481819181c0c2602ff216310c7c0ae6167d093e42a122fd90cf48e5e03a403a780ed4076e2362ad9256abc84a6053702f7c0be8076443b2a3b39155e868043770377c1bcc053c0703039fc0e880732039c016b0ab4c8af605c7818196e70947608028bf642c62a1780c0c8572433482038123c2e5e0ea28ea6437701bc40e5a0731039b03a380e9a076403b601daaac4c15090a5c052c03e2a3e5d70c038074d203fe082a1219e98d8ab649433c233bd14dc0bdf0b1082e3819ac0680534f016311f2e8cae02b921f150818fce21ffe043a0d7da176134fe349a0bf48fff03f93557508741afb469321a510d328d27034a81a681b2e06d506cf01b700bb2d55802ff22b1c867417e98436550c2aac155582ff43ff90c7cbdaaaa96d5514693811600af2d8ae0800d54b469383498080c8565284b05fa46af0365c844a13860a84d4aa0787b54d90aa8097608892e1210f44870c437881bd01d4c21615f5ba3b5c6a994fd608028bf660bf01e89a97054b3442f9538916fc47d44378839981cde074003a303a98656a54ee02d615465163e54674200a10a4a8c28817436ca10301a4f412e0bf48bf647ff21fa184365506457302bd80c0c8c0e02ff218f8167c86ce46cf2349c0d2a0d3e034a3fe08200a15090bf48bf642c5215780830081742b92213c181c0c260fb6817f97d6e8f9744d3014b809c087c546afafce10d2a06cc41a5054247ff816b86a6e85d64297014b01b5e87c547cba1a6070c102020fe4d42c05cf81fa10fdcb472437881cd41cde0ea6195a81001080285fa45fb3086ca98a058a42af0106015ac08174303210780c2805fe48672509424c0365e0802854245fb210a40afc881743100103042c2852e029601f157e703e5e0de09c2e037881fc968e54fcea95607f245cf81fb968e486f1073783a99a41d527e3ea4150912ee417e03d13526c0fdc8b9f03f9270b88fa8b6e70378839bc1d4c32b5703f3472437881bc01cde0ea61b73b48382a134f30a9080f0f44bb82d588b12b6e7422081bc1385c07a2437881fc90ed40b9f08073d088230950488b12840142a0a2fd9a7b0542e4e170d1580f44896f29eb90fb5163e37b44378839bc0e80074607531512ca8a607ee42d6017501fecb2b52a308162908300569040ba1819109e96fa080285fa45fb23ff915cc0af6021481819102e8c0e0206017f9a096863e427b0bcf02b4017e51ffca0705cb1a18d0111c5002127c854247ff21a4820148ff643b423b591dae85d40377037980de807ee473b839d80e180bcf02b4044d50be00b1e0254216650b348634022a0192178521eea0fe4c3ed4200a24f90a84b7121bda2d1580de207a2438101d001d0e05d205cf816b41fec87ee5b8ba1a480cb2145845e7815a0105c08fe42fca12a9cb1c1509155c055202aa025d8222487a24384a38591c2e870c437701bc41bcc06f4073b81d340ec8076c0753039d81dae53d829f903fd942c2b2b51f5bad5786a9007f245cf87ee833d217500ba407ee43f934f847caab59003dd30fb5179e056802faa2f7c0d008b1e063b059985fb218500c0cc3ed433d22f3c0bea8bdf2815068082d443ed820021b650db8b5ad469381a681a7c0d5e034c8231d2bc668620a84885f22c4a25dc12ed00960a828ffe42e6872c1177e0bbe05db01e891fec87f242950347ca72e05050200217e91ffcd3a4436ca1b691a4e069506cf81b880dd20da703242339d181e35ad69d301019103ed4a60800842027a705fa47ff2caa91bac8d2e06e38323d0c90d39902ff2182099ec17e90c2c55ea1a4c8699469381a680dd206dc6555054142a123ff915fc521303d1225d8a52c0f0f428302d3ca6f685cd02f0017700bbc0ff643f921fb91a3e0c4f02949b9582a1340940fdcd299452f01a4824b8433953aaa150510ee52da29ae21588a65c86d9436e2349c0d340d3e06af01a64a6c4854802a4d33582a0a138509c095e3204d22a59ad6c10010bf4d34b29a8817f90db486dc434a81a681b3c0699a66d0541699fb1ce51a4e0549054b504b82a0a17e91ffc8561299f14cfd1a4e0d5e03711412d09c28a96357f53380801054142a4015240800d3354693834980d9c35d5080d0ffe469f0363c0dc408c742c121678647c10010a8285fa4201010300ac4531a02ff2263ca62c8548029214bd128160d6646b3a349c0d2a0d5e035741d89464215d00d9c95b36dcd040042a0a17e91ffc85fe4af1a357d0d6086b2434a834b80d3406d003500371c1b2c0582697f21678191e8c8e454b0303c8e8c11920800854142fd23ff9118e8462454b010400c908c0f16cd054142a1217e90a90054902a301490149c0f9743e2a245c19ac140b239c83dfd138c05fe429e0d8440f74853405070f5cd155e89af25e1a85382a0a2af8a55652c946cba1b311a4e06950693034fc0d900dc602c12d73908900464454b40238200215050bf4d0531aac083480bfcd2b34693834986d2004065b732269c0d908d964d5321a540d340a4e035601ac9b53415050bf48ffe46c781b880b0486160920be6c8200215050db286dc469381a681a7c0d5e06c78365c0d320582506901019108c04250463a15210a643ff91feca85997630542423094a34a510869208053333d0ed4b60e87310ffe42e68178076f88c4f1fed054147ff34a081fec8c4f0282c80382a123ff919be0a5e0d19149040c52054147ff2ed3d0a0a502503f729d55a4e21c2e1aebbb4a82d501fa1157c5255293426ccd6d5a8d26481510888200215050bf4d1284693834980d9c28c802ff242210d98869506af81b201b8c05826011a15d40a9268a208008541436ca1b711a4e069a034e035781b2e0d9f037301a64a0a6059267f1a6ccc0820513745b322938653c15091ffc8a0602a881420141e502503dd23dfd0fdc86291da7a9d55a45a85aa03f4231fc157c0c6e0849354f8200a15051ffc9c2e23ea2d75c0de2297f1c14a3838122c09171be10127518fe081747cba1fa111cc08f60292031b857dc87c5464721949a69c15091ffc8491287b83c3d12ee520707fb216900a828ffe4282d20587ff2313e3eac150919be069228be810f008008542492e0ed3d0b9a05d105d381fc90fdcd1d44523814b80a5807c547cbaf15170c00d5e46afa10191a4e0695020f0134809040d7e036701b641b9e06cc1464010050a8285fa4663817f90a3c9088282981514385c07e863272f0d840bc10010a82852828e321b650db486dc469381a540d340d5e06cf01a646b9213820800d19228d2a349c1abc0d8f0270a1381130c51ab020321a510d2a0d9e1464015090bf485fe52f20e61c2110505303e2a1ee90fd085080228d12b8200217e9084a09a702c12305c2ff41001080285fa469301b38080c841e1464015d49e1405fe48441414c385c07e8440ba2f3c113c396e73fb040042a0a365d0d9886cd469381a541a5c0d2603540357c0d48040655a78138509c089a70477917f5108e0a96124f0ffe4206010e00c52040142a1217e9769e85cd02e882e9c0fe487ee689f2291c154e052e029601f151f2e88e702630e18078a8b52806af2357d0d648d27034a81a680d9c06d9069b035e80d980dce06cb145240fd085aa1b8911ae1102e884e1d50870a85190046a42ff22238158c10560a8285fa47ff21580a0a605824653017f90a20861605478c8f82a0b44a90db28d2706af0365c0a5005424270a261809883595026301ee90fd087c54284011440b5405346bef05414294512382fd2363c1b2e05824844205582fd3443c0bfc8614288b21bc476f407e85464215d00ac006ce4ad985829a5c03e5d134c04e046af2349c0d9ca32208028542460702b182bc68d5f434a81b300dba108828298d1c9385c07e843788205d6a6e915f464f019d0687047d143dd2213e326410010a82854247ff21418169e096f043b140dd0b9a05d105d391ebd0fe487ee434904970a0d084020200215050a501ab203dd34230a1b48d27069f03578d5ac10010a848d26035281b380db250b2469701a801b8e08c74232342ad08240410020882a78222484e14385238591abe86b143592377c0de20695034c01a681c9c353746bd01aa81b2c43ee42c12120476f24595283907c5820021aa40d6004e15a7c82098121d0fba080085fa42322104808900410020881fa109c28d5f435821ac90d2a0d2e034d035e81b8e0d9602c12a320a0e405fe43e2a30380cb2115f4378838581d3c076a03b7363d8200215090a5c052c03e2a3e5d11ce04c613fe8f15170c00d5e435821ac96a500d27069701a680d9c06d9035003658118e84644209016090a8285fa47ff2a3200b3c05fe46472323d181e0a8f0a2105414294010010bf4d05103f4341491a4e0d3e06af0365c118e84e04270a108881349abe034a21a541b3c355f455f90cea8268400820022c7ca0968d270693140ec203410010bf48ffe434e034f81abc06e20463a119109c084e1422621088139e398746170c8e82ba8116024809405167f0541429403ff90c523de31ab8103a07116058460772349c27a40d2681bf065a8c9b38486f69297f14038d419aaf416b81dde07d507ff23fb89d50436227eda18a49fe850094523940401ebe054147ff30ce59d60087723d72347c78b415050bf48ffe45fd03cbc1ff4cebc86734ffc280303d7e667c19e58f7c8e0e43788d1c919f4087707af93ac09d683c5a0a8285fa47ff22fe81e5e0ffa619ca347e7634150914bc34be47af90ce50b004fec043b8f0f8230816a80f2a1b33421c834991a4e069c06cb812790cf285e202f2012800fd085925aa7889682a1219e51ebe4ece466f82978697cb6761b7193e1024b84339467d015051ffe4f9645bf0a5fc8f7c8baf4382a1c191c1c86d546d7236bd0ddc0ddf03788349c1a5c0698038481db41a4c06d903500371c0d624f9927d8215240f2b3e921ffc8c8f4324231ec0c68372905f72d2d9997e85e806678c788e1b415058f5c84e142702ad3c79020a96204d01e010f028cd640cd05fa433caded87ff52d0498e80ffe464381271093a847a047b89bbe3ddc17e90f8a8f975e2a235791a4e0d7e036c87fb028f43ff908c205aa0314cf798382a1c210ddc06f403a881da01d9ed5720cf2c3396779033e89ee607959ec5049e42fd219e51ffe0b7e05d7a1b550dac8d27034a81b380db206cc02f102f180bc810886abf05416780a152408008401424f224f90cf28bc605e3817900fe487e8457393c28597a3670279601271093a84810473023dc08f847bb43e2a1bb89e6a04a8470b21bc40de01039040ba3e5d083c042a1e2a2e180080c846846afa13180ac0088e2381093e44b30122048148f97465f8f151170c909d1abd093e4382a1c191c1c870843770377c0de206f40384839fc0ea20768076f837d81d9e04a842d68c7885a92cf13447b91eec72e21bfa8d790bf6433d32de059f206065b7ca1a01199c05f433a5054247ff2283c0a100f7f43dd2e81518fe213d1abd054163d6a29380a4831ac1b6f21bc40f8a8f975a4b011f040cc849c433412fd9b75410010bf4867947ff23ffc18bc0c5f031803cbc0fd48c8e4371237191b8e8d27034a834b81a4c06ce036601b241b5c0baf457382cf90b40858245ef022bc0ac00bee420322f3808b40b274d33a05b82a0a3ff99d888f2f07fd2347c189e433942a0a14a63d6d3ac024b84339675f93aee667c15051ffc8a478faf0d1f8f5b067963df238390de23472467d03fd90a828ffe468f814a6480c15051ffc925c2401b0ce50f340ffb4294c98982a12217c99b6cd9b2712a1a38153e0aa602aa840290ed0876943b521bb81bbe06f1038281d541d5e0e4e037801c841d4c35d7092e138a03e7e0a17271393955163e0f5f033ca1fd819f40795271801001093c854142fd219e51ffc84a0067b03c3d0f8a8f975c300f1516a500d5e46afa1ac10d648c8f43242349c0d2a0d2e034d035980db2069d035b035e80d8c06e10350036589cba8bf7031b02638181f1b520bf485fe488d831bd0c2c09c604c388352526419e51ebe0cfb033ca1fa119f40795020021005093c85fa45fb219e51ffc8c8702f102f180bc80cf607fb23c3d0f8a8f975c300e01d6a5006b143592323d0c908698034d018d00c6a0dd706cb13871f2ac12790cf28a5f0298014c41f5e8f8663d607c9823e4dfd848b937fa0495383824b84e08458f82f3c9b824df643fb0291e6e8c18507ca606160303218b40ce2b6e6464f015780ac00c274203220bc083d2f0e6baecd1346ef21bc1385c8bdf99fd0f5f033ca33ec0f2a054147ff23fd91e1e8d1f0294c3ed847b89378200a3838126e884f048b92f0d105e4022163e0bcf256c1370424b84dce05f721d350e9c8e9e474fa1bb81bbe06f106f301bb40e120e7f038703a181d6c0e0e073f01fd89bb81f3f9ba30401449f2150908f840cb449ba1224109e04a865e1a14d4c5cd3709093c8bc60cf3067945ef017c017be4dbf4378838381d0e4dc0423e07cfc19f60f5f9b3f04e593a34d790803093e433d238581c3c0e9e03b501db86deec88b025421a0137b8068123ffa2238165c205a465b810010bf4925c0f9f936909b3e84be07a7ae5fa4b9417e90cf2863107c72e5f87bbc15051ffc8ff6468fc6f382a1219e90d240a5e26a722f3c95b04d7542f802f7c9b0e86f1070b038780ed4076e23ea2dca50d008b2e8fff0401449f219e91c1c0e8703b30d4dd9a340680476ba1bd00e1804a8423d024dd0b8a084f0fefcbc3833d22fb90e9a874e474f21bb81bbe06f1038481c440ed00e86075b01db40ecc353764458e7fc9ac006804667ccf88200a24f90a848bf6432b0816922be8cee6518271ac0a980c1e02e3012a1096cb65d4427023de5e1c1005127c854245fb219e99a0e4d13260c21bc40de00e8703b30d4dd9a504d2a0340217a00cac0bee48afa1d350e9c8c1e03770377c6cba8709038881db408f408f710d009a790950cbc342a6349c87ff2321e643c24f90cf48ffe4643817c09a34068043b423b5d0ddc06f4073d81c3016aee25e17ec85e8032b0457d19dc8c1e02e20b77833d2d75d0dda86f04e1721bb80de208ce0386838580ed447ff0d01067a467f0333c17be4cf95aeba37790de09c2e46ef81bc408cc0712089b4cbfa63981005127c854245fb21d180ecc35375d4a281e119dc8c36030e02dbc0b6a05cc45f721224109e074d43a732f0d0ddc0ddf020b01c24386c870e0254215304af43d7c0a84ccd7452f4ccf849f215090cf48ffe464381fd80ff04ccc07ff23fd922292ec60d244b4125d81314899304cac467f132fd0de24cbc423d012a198ca1c26127c8e16074f48008200a15090e080e0e03a003a1c0ecc093742d68213c9834cb7825e1a625c14f60418982d040165e8adba90930084f037892f0d0e0807400743810609782cc1a42d68d9746e8a866a02de330590bd251420802893e433d23ff9190e4c76424c0213c09644bc3420c132186dd486f107438d9740d00cc650ed10ffe46439319417ec8e7f03a881da01dbe05ad260c21bc41d0e07661a5632de06a90674e98e43aae470721bc660c410050a848ffe4643823dc08f84bc342140213898c28a7f025b21c450ddc0e7b03a682d5c2fc419e96dd486f103908393c1d8e0766050b902ac98a6865602dd01a0122622fba4c127e260802893e433d23ff9190e4c3642f8812d412cc4c184378838380e420e4f076381d98126e88f7023e12f0d142e0428051f87f5d0cac05ba0340330743b4424f917ec867a47ff2321c981e868c0345130610de20704070701d9840f08cef4677218740cb21c1f260d024dd08f405ba025421c250ddc0e7b03a691458200a213c24843ff9190ed90a17ec870403b30d2b140f084905ae30cef8200a19e997ce4bf61d572213c9786841825e0a19580d00876843b4a1da91dae86ee06ef81bc40de80742070381d000e18049042d6cb43833d21c150e0c8e0e43770377c0de20e7f03b403a1868e485ad0340217d00cac2dea127c8bf6423d023dc08f804a84384a38590e1886ee037881bd00e02073103a101d900e800ed71b96a16b46a228c1e0ae1093e433d32f1c09508709438621bb80de8074d076b9ba582f4811e817dc9f73126f04015c3a04428200a24f90a84867a420b01060695886f1070b038780ed434725b75212a10d0085f472df0c4f867335d7443f021e80dda8dde437821bc91bce86ee06ef81bc41bcc06f4038281cc40e84074d075781d900e240716038f039380ebc0ec603b8038580e30076a1a3921c880e82075402330233c0b5a4b8a092e4803849f22fd90cf4cb75424c12de00c0c85701304b2d0c6cba05bc5aa40979d0d0085f40677a12c88ec42fd9195e2ae716f7093e45fb23ff9190e3aae423d012a196c20bee5b7cadcb5096a201302f88195809c80c86130482ddd183d2d720a8485e802fa08dcd0a9812da127c854247ff2321c10fc087a0316015c019de8678466f21964142e4b431d57211e80b7404a845f7217e514f440ab425a0233c0a0026da127c84988fe90b1f05e783ff996368c46259d218a658341005127ccb3442220111824b92c621fdc040145fb23ff9964e8ab702ae01f441f744b29031487d982d405ffc2c543ff924b84b1f259023f196f0606281fef4b140fc50ffe47abadea40c501ed21dde05e103bc4b158777215a00b50465e0fab2c2a0b5005f943a6a3a790ddc06f1037681d441cde34566e174ae2257412c180fb92bfe17ec867a4326019381f9cb71742d447bda57e212f095f23d5a0f604af543ec216a06dfa11624378b898a19ca15050a848ffe65752291c14bc07e247fb2dbf41a3f16260fc485a8772d0bf6433d218c818cc07e542d438b2857f03fb895b284bc03d503d9895b00efb443bca5c87dbcacf82a1216a876f4c9d403788e2251c1c0aa7206a049d83fc81f700f604339656012b14957e4a5d240186ddc78b4150914bc0f0f42d512751a5f421de55f4c6c07fdc19e519f44a9e024f215050a848679433d22f180bc8079503fb012800fe48ae702e803fd914bc4a7c03e2a2938951cc9e564f002838941886f10fe811e6146ba868903202078824f215050a84867945e301e540fec04a003f9217401fec8a5e253e01f15149c4a4b02a0a1ee98de68987053382a5809c29ab206af2357d7e700d27034a81ae81a8e0d7a0e27823b8287415090cf4847c1ae9a196494c086f1070f01d301d3c076a03b702fb994cc36f94340214d412bc868a02cb033b9225c90f20a8485361ba508169755c8595694707400743816b45bd4c6b87fd410010bf4840504bd025ec100c05fc03d7226fd15ce0d5f435921a540d3406c606cb02b3db73410058672879503f9217401fecc9e0250621bc40de00e0e03908393c0e800e87076381d980b5a49e125182205d0cb2084f0427010a0142e4a2f126f372222bf049e42a0a15090cf2867a45e3017900fec07f243e2a2b9c149c4a0a24f2a1a0146ba8a0e03b421da51dac853e205581bb81bbe0de60dd0239dc0e3c0e7608c227f5d09fc8b760277013b4d01438789032dbe60800840142a0a15090bf48e0e03908393c0e800e8702d692784102e841e0427810a0126e847c050b81f15149c49e5453f028fc1f2ebc545c30035790d648406469381a680d9c06d906cb0a32040b2db9a0a828f7f643322a59b79c23dcfefc150914de06560915a1db10edc86ee0378839fc1d0e115f42d6b72282d50d75d4c0c17e6912e49554384a38590e1886ee037881bd00df2074d03b601bc01dae05f945f722d180b5405a805ef02f7c930a124f07f7015050a8485fa433ca19e91ffcc99e24cfa2fec0c92064a064b03bd80f340fbb03f321e290d00b1a3443b818a414de122b432b0291c811ac9891ff70fb793250542433d23ff90f540f6607ab2c68d0d0086290523829780d0325ca0fb80542433cac68d148e0a5e03fc84a2c19f726221a3f1e6a0a828ffe4b0a4901842f92560249e0fee03fc815090cf2867a434021a0414de122b432b032dc25161f3f24b9033e81f6f25a20a8285fa47ff21ec80bf836ba47b3a357d0d608d1f812f0679467d83bbc0f2a07e2424f215050cf28ffe42f10179009400f0f47fb2347c90bf219a0802840802048442a44d21bb80dda0711071781ce40e88075103b403b7c0fb80401449f2150917ec867a64780dc3063468a470553815340aa00a5e052b81fe491fe0bee43a723a791bbe06f103870389c1c6c073c03b69206409508489025b224d98f6888b70473023dc10ae045e09278172916dc0b6f09158a85492348632063382ffc099c13ca0a828bf6433d23ff991e40b1e034024a2c558431b707fb218191a3e063a02cca2d1892068efb47ab2be4d1e9c88770547400e833ca33ec1dde47ae85690401449f217c00950847a240ca24d91c3c891602e281bc4102e8e873fbf05a81a2ab7f582a132271154e054d02a8029780a5a049a024c83fb80ff20401449f219e99170c8cc42f802f7c09508680422a1206518ec0e1e470fa1c410de20de6037a01c501d0e071c076f013d5519c082f099d0401449f219e917dcc80903a7244f41bbe04a8439e03a180ec01b97040ba15b8163c0b3742df234180c7419761fdc0401449f2139091500bee43a72377c0e1c0e36240c812a1096c884e040ba10588d4424f90cf485f005ef812a10d008454240ca31d813ce8e1f46f3071c83fc83fba445c24f90e1a074d911b093e4382a1c191c1c86ee06ef81bc40e12070e074f1206428a22fba0802893e643e1221017dc85f0241b84a8849f21d391d3c8ddf037881c381c1c48198fbb0401449f220b80930047a0254217c017dc874d43a721bb81bbe06ed03a201db4102e84290427017299030114345b7922b824f219e5178c05e403f123dfd8e6d1b1a0802854147ff31bc4907a8e16640b21bc411cc082e023e01bc08e724736040ba1f157caa841e1376ad4a0131c065013fe81ac10d6486484647a14411a5c069a054701a801b2c45aa118f0401449f320b10be004a8423d120650e1a870e470f21bb81bbe06f1037681c181d0e480b126f0401449f2150917dc874d43a723a790ddc0ddf037881bb40e22070e07071206409508489029f06e5dae4411ea0544150914dd201208028709470b21bb80de2070503a101d340de0093745f7224580b8aeaa20802893e422a0229c373012a214de450e08c23b7c63fb47dc8ada0bee849f215090cf48cfe02f40dba90be004a8429c3a7982a0b1f5a3f9412202b6816f21fdc0795024f215050cf28ffe42f102f180bc807b00250033d80f448ff65aeba347c0de086f11dbd016908e5e1fa241aa24de0f60250507f7015051ffc96148f5d05291fed05d576b10e16074f01da9c3bc2fd90cf48ffe464381d000e8c075803b3033bd0c1c062c430101870172e85cc42d622f7c0cac05b528a720e16347389e1d0d06281ffd0401449f21bb40e12d216098804c51cf004068200a1bc01c1c0817447b8936a35807a283ca91aee3cd43ff970c03c545a94035790d628d27034c035f862c08b4f0647b1e748b3a8650702705fa5f29830b828e419e519f51e16080286f007070d9913fa0049c424ea1c250e14870c447b81bb81bbe06f4040ba1d340e3c0e97076bc6c7833ca1f8919f6049e433ca3ff90bc40bc605e38179009400cf603d1216900800854242fd23ff91ffe471a07fb21a4814bc472f03f431cc88e6c46c607bfb1ce47caab59003dd22838597a34880787b1d140c908c8f430481820181e04e146afa1ac10d6286b2434a834b80d30069a036801a801b5e0d9602c122b9c0b3c057505d7a1189080c841016cd054243712371d6a500d27069701f150db206b0029a0f20469883e5e1ffc863e167d28c8834a2e0150d2a0d9e519108771ac30d220787c17e91ffcc36d0d999195c8e3c86e246e32349c0d2a06ce036c81a740d9828c82130040f1aa143ff90c90c023431ab5ad82a12337c0ba0285943f930d888e06c36d0d9991b188cae0f7f43dd228386c3e8a57029683e5d0f8abc545a94035792491008e0fd0c6fa0787a16a868e49c2e235c21bc41c1d1b360a848877229e83dfd8de2361f450701ee96b20d7120800854142a123ff914ae052d07cba1f1578a8b86006afa1ac10d64b528034a834b80d3406484647a1a741af406e10350036588d9c863e04c7019406b2045aa0463a1189151c044c420805109ae20c6f82a121544154e37c2024eb0351556cbda4de34f0cc94a424f91c2c0718071f039780e900e9e075f1150c254422b823441fe08d64843c0fc5067a4e768e7e0711285f842f51622a35781f890baa3fda093c8542433ca1a488c9c8a5f029801f580fa48ba702e883e9d0fa8c66803c1319a5168c05aa1e63a3e9986da0a0f232b81ed98d0046814378839788d0c86e246e3ad4a01a4e0d2e07c321b640d6005341e4082abd0a781f261ffc86484647a18d018f7163e0ecd19ea0a848ffe4297014b01f0cc6740f930ffe5a9bb19ac0f92c59507c32d4a00c908c8f431a818f88b3a04e14270213492f2415090a78edc2385d19820a828ffe45a7825bc152e8d8646c3b0d1036243ff90f04c65407d3216988cae07b64d82870cde63c3ff918dc3c290c91054245e78e225141e0f7b5dd712948d18464b831c205a82843b6e83f1215050bf48ba702e8918890fec096f231922fdc093c867942f102f180bc80cf60787ad6b46aca358f07bfaedc80fd0a8c848684023824f215090cf28ffe42f102f180bc80cf60787af9556b2007ba42840edb80fd08abf7f73067962ec033ec093c854242fd219e51ffcc5f50270a13810bc40bc602f2033d80fdc87f262fea1850185c09a602688323d1f2e8f7f437121b917852053c1a5c2349c0d3007ba437881b080d880a0e8a7938051f2aa10010bf48609060b8263c347edbba1ffc8d5e46afa1ac10d648d27034a834b80d3406d9036301a801b8e0d9603242323d8bc40f0f5ac7c5a68200217e92480846462d522fdc0c2c058242c801048567c12790a8485fa433ca3ff9154e052e029601788178c05e403fb033d80f8a8f975c300d4a00c908c8f62d0a35791abe86b043592349c0d2a0d2e034d035980db206b6036301b840d400d9622d303c3d2480846462d522fdc0c2c0c7e02c122718419280c60bf4c59d4304016782c143ff918fe402307bfaedc83f4417e909c09c6906173e5582fd235790d608d27069701b641b8e15e80bfd054245fb219640a68115f460fb4fc870b01da80edc07711b948d871a83c2bf88a8407f88b0b0fff8b070679467dc57d82eca17610b5c0b7e1b2da1bc62adc15050a848ffe43ca83fd90d24404e03f422d1c0a0a054262b0315841e1e8b56226e83dfd141e36012245085890fe486f105cf81bc00e6a0e6f1e4707eea1b6c54083d1305f9168c0b5621f68f0f8200a2fd90de00e0e073301cd41cde0ea61f5ba8585093a849c595a91524102e842d02c6230982b94100517ec880e020e016310c4015fa5ad4150a19be124f8a59054144b784a2210bcb3f07ff424f90a828542470b039781d3c076a0557a6f7014cc04a8454ba257c0be00a774687b6ea833ca33ec1ffcc3f3227da1e2950d68b5606eb234b81b8e45020647a1921127c867a47ff231fc0f829a6a0ed98edc83e66360110b123f590bf285f84378831b80de00735073781ef1791c1c2c43f821bf9173c06ee07f3a1c24e1e43ff989fc0b4722358fd682a121558862c402a0a8487952272215540aac100a43b421da91dae86ee037881bd00e0a06f00386113a9168d0c6a1e1ec2cb05ab0d8040f44c4dd1eff446f2270a2d58787c3c3d89a685d202ea44dc9e7c0ffe87ff21fb90fe4b4724e1701bc40e6a0e6f22353cf982a123ff9896c85ae1a392e2740de206f0070701cd41cde446a225ba1e891efec36d063f8ee59191e8a5703712371d1f2e8d270697035bc0db206b0886544671e7f05426217912b50de09c2e03788c92542c48aa78677054142a1219e51ffc867e03f421e89552687ee4e5f111e888628aa7052b814b439da0f9743e2ad2bd0cc2448a07bfa31fc14ec0c8f4371237191b8e8d27034a834b80db21c61036e81ac1c39424f90cf49f3302fca17e10be00bdf034022f5c09508709437701bf8385808d7444726bb82a121cd91cde8738437701bc41bcc070910b12383c154e8722168c17770787a1fa1713b10be0a848a0f1b00bc8e82a123ff91ffe04911dcb302e4154e3c8043e2273b4791c0f7e463f8267c88740bae4331110f4889486d9436d21b711a4e0695034d035780d7006991c1e84e082fd217f90af0061a436f236f91b7e8d27034a834b81abc0694035cc43284c701940247070e60daa8daf469381a601a4c0d6f036c81ac4707af2060802b838127d040142a122fd96f68b7b35b890d1180de20dee0381039bc0e8007461e3ea16b00aa20aa705078ee4c6492c40b030326d71186e061c02b502e5d102e848c02150eae80bf285ea05eb02cbc234c11a608028bf6433d218380c1a0c1e060f82c5915ee0817444f0dc55083a85ea05eb0469811fe84695a7e259410be03ba642fc219b0a294118487c08b4602d401e561f6cd2dc2a0c12790cf28ffe42f102f180bc807f8067b01fa1542884e521b686bee131c12790cf28ffe42f102f18178e05e403ca81fe019ec05a502fd22fd91ffcc3961549a1fb9385c05d403d130e6087689afb469321a651a4e069a037101b70191ec023031f01fa10bfcb7b45bd9ad11868aa0c0e0378818190e80074602d6381a87ff30ec484ca1fa20802854245fb2ded16f66b4461a2a81bc40e080e0e039a81d000e8c37dc42d60295c0a5a381a07cba1f150c0c8c0e060f10d396e822c5a0a84855569ff054161bea25bc08744383480521da10ed48ed6437701bc41bcc0736073b83a981cec0b1e210b90cf03f44d1c90de20e6f07530dc2c842e1fa20a8487a261b10d1c9772c86f1052b814b41cde0ea607cba1f156e1607e861b3a6bed1a4c8699469381a680dc406dc804738601c03a35791a4e06d986b3054242aa840290ed0876a476ba1bb80de206f46d3105425a392ee590de20a57073783a981f2eb70b03f426bde130410010bf4b8601c03a10191abcb9e006938d2bd0db2709a1a4e0d2e034c034980d6006a110a630268270c15a1c0dc1bc16cf103460a84c2be434702a7c0aaa0556080521a480d20076843b523b5d0ddc06f1037a01c140e6c0eaf037801c3086248b460d1890c7d1e0ebb7c816907b0218d23c3d76f836e70fc50ffe4787aea04168e1fa21ffc878a5d4082d1c7eb419e519f40795024f215050cf28ffe42f102f180bc807b003ee01fd819ec0ff6617b83c3d76f813fc03f12e2946dce42bf07bfa1e89140e052979f1054147ff2141885b607e25f2722c7c85d642cb03d1221d87ff90ba20a82885f0294c16d82a0a3ff90a54096f1b8030b08833093cd0647a19211a4e3685036ca03482a0b0b6168ad0b5a0a82c2cb03d1214a812de3d7c021d0339919cec035064f01fa10b50f9020a82849d54bf88b486cc8370c04730bfa90a4c3e5e0a82852a09443fdf85ab38649eb3901fd092207f8203d01f700f60067960e9233ec249e049e433cb08040f2a05e205e302f1c0bc804a00251033d81e1e87e242d401fa10a82854242fd23ff984d4885f0d7da10c41a4c8694434ca349c0d2a069a06a3035780d780d97037101a981afe0d9e06df01b706ab010dc2011a1ee91efe8d1f02a282a3c0a920a0e07fb22978597a427402ff218f8167c861902bc030bc69e207f247cba14f1e16c17e917ee10ce45638182858d607ee43e2a11f0841812760a828ffe612ba2a580a902a144272909810db2b4eb6b5b05fa6011a1b891b8c8dc7469381a541a5c0d26847b054142a1217e91ffcc2174d629086c28160d1f02a481ee91efe8ff64507029786da23456165e908d91a4e0d261ff0234fd0d408695069701ab00d9806b00270aaccc6b2a4225099505fa469f035781b2e3fe04463a138109c28694422c01a540d4c06ae06d390891134c05fe460b90ce82a1217e91f2e89ae4242814f0785a061802e087f2836ca6af91a4e0458380d42104693834f80dc408c76011a1160d5f434980db23fe049fec023849f21c150e0c8e0e43770377c0de2070907478397876d812a21e1e88771c45812790a82867945e3017900f2a04a01aba107b10a920a961ab8103a081dc8d270693102852332ffa60800854142fd2fff06ab441d7200a217f9754e8d8f46cb215200a480d27034d0ffd10d5a06b202010263c135c26fe0a8286d95ab82349c0a910662249e4163442f81fd81e1e854160cb2291c0a90054903ca9070c0a5207e260bf0ff6857f0e22c7ff841984693812790a8286794294829380bc40bc70250033d87c9c8ff643e2ad74c0fdcc1ab02c222c1d437a05616d2105fa47ff21b210d92869506970351c0da006e106e70371c0c90c19c43040303c5afc31bd194e202b023b05b1869f0363e0b541e54093c854142a123ff90940417d03f12d1596dfa06f04e1701fa10de2347220bf03fd9599a8d1f052b8a851820a3d8645070f7f9ba7854282a0ae22c6ae03aa7454b103a081dc8d270693102850d6086b2469701a680d400d9682d5054147ff2347e0b44161181482c1e0bf4b5701ffe0d79073d5055a0a84867960a3a291c154e0a5e052b814b419f60f0f42a0a3ff92c2905520bfcbe5319cd0679433f01e541fec8f9743e2a90fd0dd28dd7469381a601a4c06b170cb049e42a0a19e581a20bc605e381e540fec04a00787b04d90a520524052703fd9758234697c9d054147ff3049d1a3e0a9607fb2d1a4697c07e25f2721fb910ee3570207402c7e07ad04640fd0b7b4437881c101c1c073507378127581a8411b206b07e29b0a8df707fb415091ffc8b1f1f272a8516c2a3612450703dfd820a9afb469321a651a4e069a037101b700c908c8f431a911ba08121b892548e15a1ffc86484647a18d4223686d95cf8a349c08900d3e06af0118913de138281dc8d2706931028581be86b242b13487834e034f81abc0d8f02322873022646ac881be8d264693835781b1e04e14583a1315f364100181428406435821ac91a5c069a035003658dc3421dc6ae0ea9e179e34c74e1d05f9849f21bb536aa94324377025994bdc10050a84847c05e7824dd109e08174fefae7e9082c082f020c016b50cb83715448b848b90a6840220a84852d1dcb0127570d6127208028bf647ff2321c156e055c030003018714c1f660a848488053d0a3f822a0150917ac0a6e12bd040042322f5d0463c100109c284e0604d21a811a5c06c96acf040042322dee0463c1a541a5c06e106e3831bc32441005102e90394245010a051fc150914bc0a57029683fed0f9c8f8f433921ba51bae8d27034c034980d62e01e80508a4703fc0493c80f29a311e1f054142fd219e51ffcc06a462f0317c1e5e078947a3a32398042096f037124a91fefc1001093c854142a1219e580a08530029881e480f048f3e44b7901487f9c852c029701f251f0c843a1c300e234080c848202691b0686c32deedfecc1e5480983c3e6e7e85a8809307a242a0a25be0244d11995ac15051ffc843a20212347c805e3fda093c867942f102f180bc80cf6033e100bc1fecc02903f4272f819cc8ffe5f298f955700a06351fef864882a1214b00a5c0f9743e2ae235f9c4fed9f26cfb89168c401743d1210e8787c17e9396c3ffa0a8285fa433ca3ff918bc0c5f03c4a3d1d0a0c39812511054147ff21416009ce8042fd41279128c06796006033e9fff44a5108b2496e0a8285fa433ca3ff918bc0c5f03c4a3d1d191c896f03712349c1a4c05287fbf07dc1d5dbfed87ff234990d328d27034d0363c0dc406dc494b04005ff4a10191b1e845802ba8349db15c1ec07fd43c3e786a85aa7fc41e8a0bf4b63a1b1702c1d08c8857409248d3e82a0a25bdfe5cda2c2004371d0dca8d2e034d01aa40d44ff421b0c8d8743622349c1a5c0698069301aa40d42092e5f0c892f824f219e50a606c0a093c8541433ca3ff90bc40bc602f2033d87f520ff6468f8fed80fd09cbe06732f94c7caa93cd031a8433948b019220bf48b1f02d401f897f5c35741b8024f342ff41b650db88d27034d01a65daf417e97bc63f9d03f12d5c00b088b0749e90f9b1182e36355b4604e1849f2150917ec867a42d401fa1358a140b03dd23dfd141c3f1410b0a1bc41c2c0e1e038c038f81cbc0748074f03af80ed4076e03b88fd597eba86560657819640d0087c5453f0e234155ebf38053703e5d0950b6f95009816d40d1a8640030321d450ea48ea743770377c1bcc0764072701d140e440cef450b816180a4285c9024081fc9125cbdbf7adb067a43f72d9256cb6bdad05ef8acd03e2c150919dc876443b2a3b390ddc0ddf06f301c800e4c0e7f03a201d441c8e0732039c0cad47e5807ee5f9a81f15142e388d1f9c03e5d717c853c0290a26780902e81a0800b8600d6d9ac8849f215090a680aaf429f014f00950850c047d85168200a24f90a848bf642d70f6b40b5836495b2da1f150be805f0029a0874d1a1c84a8431c8617d306e0606457b815c84b7c884f0b19054245fb219e97dd43eb74378839780ed4076e0e6c03e5d660207f243348333c0d00b5074537817d00b880d0e431c818190ea28ea74377037981c8c074203b201c880cf0850c058782ddc0fdcbdad03e2a14590a2a88e604c31c4c9f7201f157b5a07ee465781959f5141960195cfa8a093c8541433ca3ff90f603e2e02f102f180bc8079503ee01fd80ff00cf6033e03c3d0f44850604b78f9a108743ec45eb722d38169e06f103f421f891cde05287d35054142940f78c7d0c07e24d698fa680fd09ac503dd2fad07d6a86f1075301d99a39cfa942a14faac0f8abdad03f72d1c9195e065603788fa890b0c15090cb00cae1f51085850de23d8645070502c7bfc2fd90cf4989707cbacc040fe486690667989385fb2d1186f68b2b503788decd0e6a076610b0a19e17b1c0f97598081fc90cd23537030321fb90cb03dad0f8b05fa5cf9ad5c00b088b075bda24f480de23e6c460701584182e115f43f7213853898865906af21ac10f8a8d2706970f5b41a4c06a01f0c892e82fd217f96d208619299b054147ff23fd91a3e052a021d017e934623e4d03f42f5f019ce8ce65f298f955182c13cd0270a6334867417e96b5a17fa0bf48ffe430a81860637c323e767c1f8a163e05fa5ebe0f78c19ce8ce6464f0f9000fc4b5e402c222c1d185e4d660bf4be3442d70510511cc1c4c4497a30580d50b5ad034a8f5b5cfdc17e91ffc87ee464f8d6b4428217fa093c8541433ca3ff914be05300298814c80f2407d003eb03eb80f048f3e4283025bc7c2a0faf468f814a86fd42a5e080084644463a1040a22c15050bf48ffe5ee801f49169e08761c4583e99688c37b4437881d980a5035701eee2f78c0b088b0749e90f7dd197e06741ef40457d0f928c0e02ff21864351214720bf48cee503c232780c2805fe460b8158409c28fa746afa19640d2a0f8646bd0a1e833a0335822be87d44607368886c7a1b291b2c8d27034c01a681a4ce85a17ec86784677a32fc7b34866a0334018196e8a065807d3af6b47c3415050a50043a18398f6a50de20e16074f01da822c4b7b41ec32e1dc179c0fa643ea2f6ed0db29abe469382418e04415090bf4bdb107bda28380f6c97844d052305c6b98dafa1ffcbbae063f8db5dd47411d4125e8d4f49243d6d875301d9842c2b2b5033c232fc193c3d9a5bc8019a80cd00f865ba283e9d08eaedd617ec87c959798edd10fa884821a9b819a41f4e8606596d819607c34100517ec866a066b01819184c058a4214857e872f03a7822c485f8449f215090cf4b6e548dc21a30def41ba51bae86ec469381a600d340d260358b7be8209363e82a1214f0148c8aaf48be07269bda177a86a7a1aa91a4e0698069301ac5599c118476f807b003ca81fe00fb8054142a123ff9789c8a47055381f8916ac3c7a03fb0f3dc0a0a3d4803d1229780882052d07fb285890f8a86f10378039bc78fa3c500fd1054142a1212447a5c0ff65e34a14b00a880a8e1e9c21bc1385c06f103f92d1c868681fba6dce21624378839bc1d4c32b51a418e07c0fdcb38a0fe5054247ff2337c7a280f97452b01f157a3436e710b1273b40de2073507378f1f40fd08b470e5f0339d0ca2f3ee0de09c2e03788d1c80fdc84755fd50541428c0f41d6dcebc584378270b80a880a8e037881fc9671034720fdd0ffe50b1273b40de206f0039a839bc78fa07e845a3872f8799407ee5e4703dfd775c443a093c8679452f814c0796207c942a0a15090bf48ffe42828f2e842c49ced037881bc00e6a0e6f07530f1f41f4c8b470e5f0f35109220a5e02968c5811f5e8f86434c0339d19cc865006db9c26879f2f31d791c0fa75e6503ebd656a3c735c0f8ce283ea4339d19cc8661798d3c911ffd05fa464f817f90db286dc469381a681abc069919290cdfd146c13826dce84410378270b81e7c86f103ea2d0d068e43e9e0a82854247ff214b014ae0a5607d7a3cf91f0c85051e502db9d0de086f11a3903e9d08ea90d21ffca1624e7681bc40de0073507378f1f41f4c8b470e5f0339d0ca20fa75e4703ded34083bae191f0401433d27ccc716c05f942fc2205d0bd00ad70ad821a0136b80bdf0afd34f70bf5054247cb2295c79fc100573fabb8b71130541433ca3ff91a3e054a054b033ede34c85890de206f0073783a98656a34831c0f83e9d66861f520a848ff6452f014b00f448f975e2c085890de206f0073783a98656a34831c0f81fb966861fca10be36e75980870b83f94138109c284d204d325e487ff22d1d7f5c15051ffcbb860282815091ffcbc2843fb01f8927f836d24d698db9078680a0f028401e8968908f7f43dd2eeb80de237b41dbf87e885e7b96e8334b72185ab330683712371d1a4e0d2e036c81ac0d174245c19ac22f85033231f9ac835cc83f121001093c854142a1219e51ffc8b5602f102f18178e05e4033f01fd81fec8d1f1e0201e890882361245078142077260f7f43dd21fa118fe0c6e05a3894110c8c844a03712349c1a4c06ce211f3bbe458f8d1186e2438b11bda2db9c0fdc86f11bd9adfc00e480e6f03a001d180f7485ac1df88ee307bfc24f90a8485fa45fb23ff97422bbae063f8c94910de0c8f4323234990d288699431b0349c0d2a069a06af01b141b3e06e9035c01b700acc0ce746732caa80bfc85b0464f01944197e07f2430a013440cc208e603e2a181938728f97460f8ed51774c8a2f429d017c00aa2053538290ffe43f42eee5775c0b47221d054247bfa283c776836e777190542437821bc46dca91b8453f1be683712371d1a4e0d2e069301b640d603252345d0bf642fc22e590b92874d43a721238091a061c02c281bb81bbe1613030321ce40e78491268e486f1037834ae9b890e2c46f6886f10381038381cdee18e6fbe150a17ac0b2f044f048a06f7a2c5a0a828528029483fd927f807a25b7207e2863f831b8168e323a15fc07f876b105aa6f690bf6466b0d2e12f58d4de6e72287e125cb6b60a3b05aa1b893841866b0ea59a5c416a808a2e7f60a8485341894a2abd5a92236f11c2229e814fe3b525a7681c15647e86ee0ec5040046a78363c125e85845c3c9291833ca33ec1ffe3b4f0feb0ffe4322348e849f21271597ae29e0a8489771da5a16a9d9f4ece9d9f424f9092205e0165e881312c30903b591d21bc4096406f01a1a84a887ff23bbc0fd085a66d6b0401449f22c7c75648a471d8921028102c04700238811c8129c094f03cc83cdc0a828542433d214a40a50052403cea1e310f22869202f0024dd0e0a8e0e438421bb80de206f4039301da022c48ecf134c817a82d5a86f20faa0fee02a0a150917ec867a5d7fa18100c0a0cff077b8ec050d243b03029407a482f00e834fee415050a521ffa0a8285425d71215580d24069003488ebd90a523efa0802893e433d2eb900d00876a437881bc075d684440222b8ba82a0aeb95406e85415aeba14a43da41ec1d40c15050a523fde127c8541433d2eb310bca05e603bc81ec41f740bef43a6a1bb80dda3ad302940f4682a0ad75c149c0529029203fdd0bc057f6757685414527014a40a48077803ee01ec01fecbac142f0384f83d803fd91f2e87c542f00ded4811468643d1424f90e9a8e9f4377037980e1207001c4b04a8824f212900ef0079675590542452f093782a0a3ff90a0a05e175191fdf102f05fa47ff2d7900bfc863e02ba11c48200a114017ac05f9474fae58d1bcc041803800205d109c11aa19dc84d86b8b0bf645ef8333c0b928cef430e20788270269309ebc150974e0868e02ab01a4874f0885f03ea81ec0201c87dc049f21da11dae9461437701bd00dfc070c7101047a12bd079507fb217e91ffc85a41cdc0d5c06bc817fa093c8541433ca3ff90bc40bc605e3817900f2a07b003ea81f701fdc07f902500e95d73b007a242f0017781fec87ee468f890900b48da5a1ffcb71202d20e8c510be054142a1217e91ffc84390d99a34990d288699469381a540d34069c035a81b881b3c06dc044b8a3200bfcba3842840d6190f748a8f0262901687ff2e10473fa8f7f4228831fc358c1eea0a82854242fd2d5d06ae005fe5af22d774152c3a1407bfa283c7082b5d703d12e86d1a4c8d2706af0363c09c28c170b09362e4365236590d30069a035501ac9b6d43ff918fe1b636b25054147ff23fd91a3e578a0ec88766437701bc40dda0e9e1aebb7598979092e827021385224004d1730f0b075b1720558896048b88afc235d2ab6e2261b9c195208fc056e0b7d074d474fa1bb81bcc070072eb0eef1c4587e8820021b650db88d27034d035780d324956080086e946ebae7801a4e0698020321b640d6206ca712b05fa4374a375d1a4e0698036c81ac4717617fa093c8541433ca3ff973068a5f029881dd80f2407a907cf81f581f5c0cf703e92e68c1f5e8d1f02fd23ff90b48043c1cda2349c1a4c06d91cdc017f96c5c93cd03652e4949fb417e917ee05741b428b07820023ff90d780d8f037101b980dd205844583ae1e4191e8ce749e684b400b3a059e1b1b040687ff22edc0fa885a40573810f00a8285fa47ff22c1d1b1e86c94365236591a4e0d2e034c01a681a4c06d906e381aa80d6436da427022a58191eb5e435a9040042fd21310098a42321ebe07f6730136a7191d049e4252397982a0a299c130e04e14c6e84e9833ca33e8721039440fc508d6446ba227808a004014fae893e829c095e8200a24f9113c041804170e52872c60bef42f802f7c72c212a20e9a93290e9d0542433d2e5510ddc073903b402c780d00859a429c039e912bc8de61c3f0542433d21c341cee387d44af239d90a700de6076b06808384a385d0ddc0de6073b839d8922c12790a82867947ff22f180bc8079507db833d80cf80ff6468f8e4887116392f03f723ff90b4835740937215849acc17e91ffc85da03f92169015ce0b074ad921b296d0a869806079b588af10f7f82fd23ff925208d26434ca349c0d3406e2037301ba40db80ce64673ae43c0fe4b2aa0e4c01951181e4a760bf48ffe42ed01fb9193e05fe430a9292824f2337c17760bb704a3012790cf285e205e302f1c0bc80fb7033e01f890fdc87f25c6f0e3b525208694434a836781b4e06e807ff216905190d4c61ffcb8e21c66210011b1e86c8469381a541a4c06d01c658406848302bb8125cb8bc0b8138c91c6c2241815dc05c05c3d8da6820023ff9719c8d27069301019719686d0434a81b21c6643ff91b1e05a4342f047402b105b084930124825208d26434a2349c0d2a0d9f06d3816c115fe17020a84853c0a41109d1a9f09a709c1054242ab040296cc611aa3e66045c02fcad9dc46b4e27ce39c2f3c0bf2874d474f21bb80de206ed03a8839bc6dcedc2e096412a218ae162a08028bf647ff2321c0ed29da96c03073c488f85f985dd0dbdd6e2406f11b73839bdbfacd48425441140234c10010bf495e30270a13810bfc8414030c8b06847381318e2643ff90b4cdae2127c85f9499c21d351d3e86ee06f301c240e0008d6446ba22dc94e42f58163c591a1a4e0d8f07ff21691071424f90cf48bb7387d0817481386f982fd23ff9387289a602ff218d4158e815e11ec047917fba1bb80e62073660b51afb700f384e6de1054242ab01545be7c17e91a4c8699469381a681abc06dc0270a1381131c7fb20dc48dc74693834b80db206b00d16a14c9b8935d782a12155420149618424e27da43b4424f90cf48e16074f044490bca05e60beb37e24e3c8704d6f727d8a0800899f04df28579103c423a52fe3829448b01224102e9bd6025421c250e1486ee06ef81c141c0e0734182b049d833d212712bd68705470722f7c0ddc06f1034021c25a4dc100517ec858e5a2d058d8db11c738200a2fd936b8861c061b815a840f82e5e0bf4b7fb1c028e01d1abc8d5f469381a540db20d7a02ff2263850f4138109a49bb60bf48ffe469321a651a4e069a06af01b880db81ac009c31afb4218834994bc80d27035e0a1e85e7817e50e9a86ee03a8b70b849f2150908a2050815772d821bf1c36191b0e8d270697034980d5206b06db537de24511c134e25a7dac9144283cf98412983ed64ada0938849d4240823986fa007f255498bfa920440f974dc221989b52cc2c0200c10050938849d4911a1140113c08174240210b45fee8b16437702cbce38c100509389223448b145986ab36da846b2215c40bc349c1a4c4a2217ac17e608220422080d0c5e356706f103b537aa9b9fadc482014876843b521bb80de2073607533708880536f782a121a486f0607d502a122fd96f348604030283bdc1e6e0fd743d2216a012ecdd8a6f3085a80fd10fee03ee015096f2689760f45377103d801de1bc4c2fd91d4c076610b0acad40cd41a350cf105425ba82d118656a373f5b7e87a2849f215090cf485e502f301de41e5c07b107dd03fbc0ff407e947a3216a014bc05f543a6add3874f41005127c854242050205808e0047104a701e641e6e079443c6216a014bc1ae5126f0a5e0fee21d910ecc86ee037881bb41d3c345602fca2f58fed41c750e3c86ee06ef81d340e1407696bb30f3f452f36e4837701bc40dda34566e81093e433d233f80bd434f517dd0bf6433d232bc0cac624e0818dc061cded1220b5034461b7badc480de20e6f6e113713125f0bf6433d239fc0e88075103b4016b00c0cb54c05cb21954b11419e90cf08cef432b161d849f219e917be05f00340212a10cac71ae0ada2dde0dda86f046f3a86d50ddc06f1037a01d900ed407546abb0bcf02b40b7782fca45102ce46f1c35441bc1286486f1070b01da86914458a6e12150a0ad01b6240e1052d69a9040145fb216390b1a856902b50d1e830342bdc40bc15050a5405d5278f345642d401bc10de2dbde127c8e166c3b0e16074f01da86bb0458a6dba84590e0386ce85ab0d44985f43ff90878062909fa36e6833d23a780ed46e966608100635923ffa6a2646e2355ad1a60e9a8e9e437701bc40e120e0e6cc90ffe422c831fc2d04c94809c0b6c309c305fa47ff2134418fe10560bfd0b566c1706ed43782379d0ddc06f1037a01d900ed40754195a885a90cf0b5481aa6365b8200224b9125e88470413040682fd23ff918dc04c540ad04005a5d05fa87db83d7db5ac48c46a7c12790cf285e205e3017900f2a36ab1b52217e96d3c6cce157e13f3486727cdc6cbc4a90371413284dfcd1a0374c17e96c528d8f469381b380db2d57e0d288699434a81a681b3c06dc6abf07050386366482fd217780bb807ee43f92429d876410010bf48d26036cb64089750d2682322231d089068620bf4857612ec362382fd23ff91b1e86c943652349c1a5c0698036c8371c1bae05fe494f0c8f8b9a900a82f49c2a837f237fd0ddc06f1038483839b0a41d091d0c8e8743770377c0de206ed038481c180e5c074e03a4366282ef36148a2386fe8200a24f90938849d50c4354d82f4019582df424f90a848e16038c038f81cbc074803a603a781d7c36495b26812a10a7c804e127c85424253029b98af415090cf4b50745f7233f814fc35220bdd073e05abb47282ff22bbc20342118203424f90cf48bcf6a7d040042c222c1d0824592a6c6817ea2520d8ba0d288699434a81a681b3c06dc6c55040042c228150583c1b3859fcd8842ff410010bf485844583a2afc0ac0d88208009290590936171ffd05756c3d2cbd641b0574211924130951054245ef829f8199e1a36120e24ba0c7c05740b4136130a8534c7093b0a5e68cf2cbd61830ffe431b01314e05c1bc40de0d75e177c33060d698d12481a410050a848a6e0537845e1234c06f16bf7040143b52720d0de2087f043d93228378011a911ae884e6605054248caa2f580bf2874d43a723a7d0ea086ee06ef837980de80e2f071b01c000e6004f14235293b8557c17e91ffcb5dd032424fd91b8e8c17285905fa430401824255216120bf2b48a0bf10401443d35cd82ba8116059fc1964179e047c08aca15b4a0245928200421f840bc17e90dc4b5b724933598080d081744170937830e81964e0fc12790bf4867947ff217880bc80eef03ca81fe019ec35ad02ff2805d080086e246e3a349c1a5c0d2603580138109c289a73445040047ff21b650db486dc469381a540d340d5e06cb81b800dc40d9e034c8138109c286485acc010190988359518df040042110109459fc1001082804110b2506b00af192589ac40ffe82a123ff90a100a0f03dd23dfd6aca8636026291be82a123ff910ee1b334787a34990d32850805078349c0d3407ba47bfa1b880db806484647a18d888dc15d051908b074ad986ce820021b650db88d27034d035781b1e0699027022c1d439868fe0bf48ffe488d817f9191e84d1637d28c80bfd0cef5aa606788677ad52033c4437121a04a521ffc8c6e02248b27870701d9809388cef4240832fc2e0c3ff918dc164608f4d21617ec867a4667819a5925c2fd90cf48caf032b01819199c1a02080085914593a104844b42fb90be00bdf025421a0137b8065624570bf6475301d9819de86784334910682e682edc0fe48ae702e022dfd120e1992120cc91208e816c20dc48dc74693834b80db206b0569f0a6e155f0542433d217a40bf2874d43a721bb81bbe076803b681a010a700656134f115f8df4067a8fb59618849f219e909508480438621bd01dae0680432b017a05bbcd3f82a141d911d9e86ee037a01bb40e1207084391297f201534aa429f1c24839081c900a1814560bf4b25202702d3d0ff6425985f34100109c095e366e90400428f218690848121a0a84853669d30d27031a9be985fb219e9500e297f119701a0109388cae0382a1c190e1086ee06ef81bd00e400e470767814300cf0a6090dd105159a64049d82fd21b891b8e8d270697034980db206b00d99817f9134c138245a024fa127c9fd0023d04a882a1214f05fec0aaf424e2478472f4d1c90de20e0e03b3347584bd025ec4df4335903c425bc493c19e952fe20e118d1a1a011c1c85e840b906510ce30e0e0737b47983a003a1da4ec24f90cf48e16074f01da80950960617dd0705438321bb81bbe0e7f0743016b45bdc213825b424f92bd6916242f802f5c254424f90a8484880245012a1597a853502a71a01827304fa82a0a12510a90125a127cb43b0cf52cbd61ff069a06cb058482542243c40bc2fd9656a347f1452858e8200a6d71656a0ad702c6a15f040bcd158093a849c423d3066824ea11e8ff5ccad433c424f90cf48e16074f01da822c485f842f4017a5a1ccd159a33c42742e0c24f935ca1ad31a2421275093886f1070b03a7822c485f844ab8259825442bd815ee060642b608179a258401849f21cd91cde86ee037881c241d3c116242fc22f58a28c10f80880205e0de20ea603b332bd849f219e90ea28ea6437701bc40e9a0e1603b5045890bf08bd602f5045d425443ff9098a06360c191f690e130400424f215050a8485fa59a1a2a580a880a8e03fb0ce5908d8046d02370237811be0ee603c683c980f300f36077d21e41674c885f021e03c9d16ac33e41a0321bc41d3c216242fc2283c17bc0f1e592e235fd0d828695034d01b680da805fe466305c182fd239bc1d4c076619f9817f9134c0a3746bf21b051a4e069a037481b503708205f43ce22b98656a16360a8486d9436d2349c0d2a06bc0374835fc3708205e43ce21370657a9c4102970f1f85fb230386794103459e121bc40db286da473783a980ecc0d27034a818191b3e06e906bf86d713708051d42af01e71197e05b2595a8327833ac1509141e1b0f478f21314133e325c491d1c3982fd22fd9206886f1073783a980ecc06064dae2157867620a3746bf2349c1abc0d9f19cb9c3982a12267c1e3c9f3302fca2f386728133d078fa1e710a5ccaf60bf49b0c424b226981a9e86a843552349c0d2a0698036c81b400d6205fe592a04e1860b05b2824f212919c54ce3d0ca406be45b3a1a68369417e9134c04dc02ff2194828841279094a335607cba241c66fe049e433ca1788178c0bc766e70400436ca1b711a4e069a06a7835780d3204964270211d009a4101a080085fa59afa349c1a4c0da602e0a33180bfcb36102032134809c09a8c46afa11d4131c06524e050474103395e382fd235781b3e04e04270a26980bfc8c16060b8b5f824f217e90cf2b2524249024981a4c8694434ca1788178c0bc707cba349c0d2a069a06cf8369c0db8c9860cf2b289067d8ccf40ef0079666150400424f215050a84b30b47cba241c6644888604438251c364e8772450781dd1133e0a76027ca1ae10d7286950697035d80d801c05592e2261c285412790a8486795929234990d288d2f469381a540d300d4f06bf835dc092a84751987214c40f04b25c05078f7b82a12142864b86a3a3500cc0e093cb2ef442f81291981c1005355a087b660533011f2f087f102f040042fd2241c125c8d4f43552349c0d300d26036c81ac409c084d204d31a298200212790bf4b2ee0cf332c365b90530029881dd80f92890704972353d0d548d27034c034981afc06d903588147540bc8cc602691a29996a8f978200211d4125e9c4c46a7a131893041001093c85fa4483824b91a9e86aa469381a601a4c06d903588138109a409a602ff2578c0948101a10cc086f021e03c3d093c84a465690bf6595a885850cf0858d42c721880184c181a346e2fda08008406469321a511a4e069506a78369c654c89071f2f05fa46732339d0cc0581e092a84751949812790cf28bc605e381ec00fb80fee03fc81f891f2e85c150b1232fc0cc406f110b08ff6824f215090cf28bc605e381f151f2e85c14297019887fb41001093c854242fd211b008da046e046f0237c1dcc078d079303cbc39088efa43c82353d0d5086aa469381a540d300d7e06d301b640da006b1192ca217c08780f2745ab0c9701e3c8a0f0f99817e10bf28bde05e7017050b6285b04663018282ff4150514ec099f40bd05fa4e2621381134c05fe460b0305c2d94100110cc086f080d0bf6433d219a80cd00606432a8680992301e810ba41fb6173c05d40f430474080d054144b784a20497418a07fb419e9481e85ee467f0341d90dc24f90a849fda08dc21bc40de00702070703b1c093a849c4ff58c7d90802893e433d28f11643284890ddb0122012cc048042fc210640e9c8ddf03948c86919fc068413048cde8fdf8539849f219e909508709438521bb81bbe074d074b817e10b90068a17cd30c118f1a2d18237086f1037803838093a849c58fca24f90a848ffe42a6012c863e084a845a782d3823a23efe127c854258fa02abd36ea706a3ece0ffe4d19016943c2424f90a848ffe42a6012c80950870948e881bb80dfc1bbd03c2216983c2cc7847fb46ec849f415051ffc8d1f1885ac7601ebe07e243f9217418d141005127c867a54038a5fc41c231a34382a38390ddc06f1038481c440e880edf039f03a78237084a84244817c037620bee425b217a0637a1a022454371e636e2016445b81194102e88f763670bf6466b81a35187c173217ec8606456f204a83f3217407f3c1f910ba03f9a0e128e16437701bc40e0a049d423e023dc20721f0a21b21006093c854147ff2c4983746050507db81294093c893e42a1219e50bc40bc605e3817901dde079503fb01f8962e8b17e02542c5fc5a92853403e2a90fd0dd28dd7469381a601a4c06d90358ab4f85e7b15d8200a1c251c2c86ee037881c140de0049d424e211f18a0c24f90f74b163587f82f3c1e1eb15d043b812a10e1286ee03828127508f807c544c3848e521fca8510fd0b13440a70d5703621c5696f10aaf82a1219e93fa0a394576b81bc40a98049c438c038f81d3c0ebe1209a1c150e0c8bee434201bb81bbe05f01009839fc1d0c07f242d683dfd16ee855e373b07c5447b81204487e8817481c81ba5122c0f97469381fc91b4c06620b83054147ff2141018dc1cbe0324233991b8ca32c434a81b3084441509482685364729054142fd219e517f6064a064b03bd80f3407e6433821ba51bae8d27034c034980d6206ca0294810010a828ffe428288730366604e0420321094583c19e50f2a0cfa0dd183d7c61d42aad07db81fc961f4b0ff03fb242382d5046e140989618491421d5824f217e90cf287e242f102f18178e0eef03fb01fb90fd090a7055f04cf40bfc85762af50401449f2c3650ddc0705024ea127111cc0489048b012a11c2c86f103780205d11ec2859485b093e438481c440950840145fb212240be0049c518fa1c150ddc0e67073f81d100ec405ac02e5218806188885715f70542425b244d96b84127915fc09466165093e45ab085892c30a04c437881bc01c1c1bbd4fb381bf936ea46e60cf28cfa615f305640f90401449f21509609811b8437881bc00e0407040707039980e6a0e6f0753012750938848118330c16d24501bbd182b040e4102e8480448782458085a042a0286812a1162c870a470ba47451bbe0de602a601c780e32127c092783d7c60e2b073184026e8d83fc90707ff415051ffc8d1f02d283c390f0c8781477fa1988173c0a7604cf9b2d87ff216943c143fd93746306d4d022f8a82a0a1fc91f2eaa9307bfa29d8133e6cc60802893e447b87f40102e84a8421681c25162c86ee02dc9c71982b0100517ec88174216aa908200a203808381b5c058b215f90912091710d0270e8da3c1005127c8b4602d402d585bc2049d424e223980902300e42448a5fc122c0917025421c251c2c86ee037881c681d1c074d03780205d11ee0419041b823d83e7e124f180823fd90a828ffe468f83edc1ebe07f602a123ff90fdc87e8550a21f151f2e9cbe05378194409ea8671431a019840c9086e246e32349c0d2a06d903662867833d217b8debc15055deaaf6757ef8bfc85fec124f0b0b0c0090a52054142920f9e87fb2bff45ffc0f5f599b2fe90fb50fe64af421f35551a0dc74331161a9198893e849f215090910053c25750542429a015051ffc9f3f07fb2347d7f5472f921fcaa4d216c10010bf48559055b03ed90f948b9e033106e112aee170a0802893e42a1219e908f808f717db22598096404880487812c45a929fd04dd00205d14cc0a6f0378837791bce8680471f01dc41bbe06f4038b01d503e7e124f17c982fd95f748c7b032001819181cbdf217ec85014346a18844dbc1005127c854245fb219e9095087094385238590e1886ee06ef81bc40de8072d03a681c781d2e06f0075303b5c102eaf690557a6f1914cc0a6f063d87cfc0d0086400303230385f26124f5ef9040042fd225e812f6097e07a7a70e50a1c9bc71abf049e42a0a19e51ffc8530029883ebd0fa887c9468f81988191e851d491886e287db83fd9093c854142fd219e51ffc8d1f0647a1b891a4e06ce036c81fd80bfc8bc602f201fc90af02cfa0a84af550cf5093e42a1219e95ea6aee816a4812a10e12870a438621bb81bbe06f4039681d341d2e0ed70557a29f85bc46e96127c8bf6433d23ff9190e2f2c44b3012c809622f37577602fb90e9a874e43770377c0dda0e2f038e81d740e521bb604e3813f90a728500461f833f8320c150917ec867a47ff2321c155ea3844396a33f80ddc0e2f3e6d0401449f2150917ec867a47ff2321c095087094385238591c2e870c43770377c0de20de6037a01c041c4c0e46039683a380e9a0dfa070381c780e580e9703af01c840e320ed704e38bbec155e853c053f0b7880920868045f722038085423f44683847550c828bfe099b0542433d215305a322aeb4b240bee82a0a15091ffc926216a383d7c5c14854c176a2cc197082b465376c90271d1d067a423e0bb813fa0aed7437881a180e5414e6127c84a84384a1c290ddc0ddf039401d341d2eb856127c8966102e1fd0849f215090a680a6f173ba23dc5d5e2ec9025427f410de2904e08028bf64384a38591c2e86ee0378837980df40e26038d01cd80e84075a075f81bc00e800719040ba16b409c8042d166f0163116ee860e0cbb0401449f219e90be805b91749012a10e12870a470b21c310ddc0ddf037881bd00e6c075e076301dc00de01039076b8205d0d00842d173e816310d1a91d80cdd040145fb21220121e1fd0440ba1bc40dda8dde475f01dc4384886ee06ef81cd81d8c2e7d0346a19b90c4011d80b190bf647ff2321c0c8491d8061f058c8200a24f917ec8ffe46438b9655a328e8e4747a1d210e9286ee06ef81bc41bcc070907178399c1cdc070206fb81c700eb804a84272012013f10090f041b8107171fc1005127c8bf647ff2321c5c76896604878904d17dc86f103a6a1d390de00735073781bb81bbe08174717838d81d6c0419041b8107009c809e6463ba2ff80c1ab4120802893e45fb219e91ffc8c87025428d750e12870a470b2385d0ddc0ddf0378837980e02071a03a681d681c0e0716072701c840e32048045f72285c09c8080e020c820dc0d14049044f32148118ee8bfe136d067a423e014e519fc05e83111067a43430b4650a72874a437a0e56849f215093f082df30557a1cb50e5c8e5e43770377c0de207090717837d81d6c04a85169013904728ad4905e70b2fc5ab8b336127c84b2025421c250e148e1743770377c1bcc06fa03a681d681d2e071902720b78859882fba431c19ea127c87054383238391c1e86ee06ef81bc41bcc06ed037e01c240e220715071781c740e4007260733839fc0e88075103ae81d880ed00edf037b037d81c6c0e47039483a181d1e0756075b01d801cbc0e9e039c012a15b6e0f5f5adf040142a1219e9091205f005f72b5e95a9285e80dd881a014288ad8f4dcb8205d11ee0ad716ce8812908ac853402768b6785b36ad91462b066c45f111d8057b058c85fb219e90c0ca04a44cb813b409e00c2742c301731136e068913fd040145fb21390117e880e110e22bdc08aa0cd70336017290c0c850c02da816d80b68058c460f81834145c09e60a730542433d216b0463ead1902f721729155e8cfe057b029e8336c15090b5a2d3916a58b5990a7c20130557ab4645f7419e909c82d4716a888e1147288bce03428b3445a52854142fd219e51ffc863007fd21e250fd48f77468f81125282417e90cf2ad1905f722f7855e4b4a65a822d475a87238442f4239482a0a3ff90fbc8d1f54210679467dad2982a1219e90a7c20130dcb82abd17dc86865a4b054142a1219e91ffc85040283049891dfc853e100986e5c38488aaf45f7233f85a4ab4660a84acd742a60b4847fb410050a848817447bad0e82a0a15091ffc8d1f168c0b46448268a6f5429217c0cf5040142a1219e959ec2cf90340217c45a069b97040ba2b5c16f6ad07032ea14d0144c0456083b0bf645ff018380afc1632093c867947ff22f180bc80f7f4787a437118fe1c0d0d9d067a434201a185bd4100508f808f7050b8205d121e2a144200a15091ffc8c8705378709137f4a41342f88117810ae085602dc81631147e11d8033722b187ff2321c15ae0ad6022a831dc099c279a127c85424557a29e8096a1bb1599b0401527aa13c9083411560a828ffe47fb21fc91f2e87e855498347c397c6e120a828ffe565f83fd91a3ea85249ea9b5908ab093e42a0a3ff9094c2b2a468f0347c0a92054a159b844591fecab5055d88aef80fec079503f1212790948067956078b0c8093a87054383238390e1086ee06ef81bc40de806fc071781c740e400726073f81da01c4e0e47039903a181d6c076003b6837fc1cbc073e074f03b3c0b5a2c3b464f0b134142e0cfa59071b87080d093e42a122fd90cf4ac6642f4816f10cac0caf05f72157843a686804303215300958241b15c28345c19de861d04ff01480556cab0e0800a5e4028821385081c23ba093c867942f102f18178e0f5f07db81f150fe487ee53aa8429c58a08d2646938363c1b3e1a1745afa21dc157c10291e1f1b3315a7a4664d07c10050a84867a47ff2321c0a6a0cae032c02abd43a6868045eb017d049f826b5463b81390101c900a17ec867a5304833b90c0cab85089609fd438d61a02127c8bf64473011e008f4095612d4818190c28049e42fd219e50bc40bc605e3817901ebe0fb703fc01fc90fdca7550853817f90ac205b046cfa1b451a4e0d2e0693036980d9a10cb08440f0f849f22fd90cf4a97f152e8af8511cc0478023c8255c08f409560255096a45032060643348982519dea3b3464f034180c380cfe140929e590ddc2782471301c680b5404ce027a812790cf28ffe42f102f1c0bc807ba43f721fa118dc0abe05b3257fc2c8c15090cf4849d4382a1c191c1c870843770377c0de206f4037681bf00e88070e03b6837fc0e7c0e9e076786f70155eabc645eb81a014fde89164d6b0401433d22fb943a6868c134f0a7dc40f89e5a127c8542433d21d450ea4a80703770377c0e0a072d03a683a5c432412760b502b9e43a8a1d491d4c875443770377c0de206f4038281cb41d1c074d074b838581bce049d50ce849c82a12addd0e0a870647072383d0e10a18d43770377c0de20de6037a03a580ed0070e0399039781d3c073807678ae14155eab47423c2b7f849f215090cf484ae029c058745f7424f90cf4895704ab02fb943a6868a1405a266849f22fd9093a849c423c0255c08f4095612d4818190c542b65437701cc40e6c076402b909478677c10050cf486ed038483a58434008174216010b456ae0bee45f32345c0d1495060e9c8e9e46ef81bc40e640e6f02b9058c91dc26e48200217e938d21b3302ff2138109c289a738cf040142a122fd90cf4854c068b01a014a4006065304a18800c5406560683816314a42257a1ffe0b46159607f58657068082fd29bb542989afb04d381385131c17fa477026e45549093e42a0a15090cf48ffe47ff8aac50a9809560257014d414dc053802560906c093a87054383238390e1086ee06ef81bc40de806fc038e81c800e4c0e7f03b401c380e640e8603b0037fc1d3c0ecf050b81a0155daaafc4282014181eec8efe45ab23b887ff23ffc55ee8b4611dc252287ff81fd5477085a805ab2a14862f018c00f8090d50f1305a911af2aea4dee11169005040187ff816b455cc1fd6183c19e20cf4a3b845f722d180d140d1715680ab44555a0fb702a0a3d7c0fec07f807fb21f890fdc87c5452787d510b54908e3f3c2fda17ec85bc45bd2a6010abc0c260677a86f10c3a09fe02900aad8249e2abd0fe507be43e523c19133e25ff364907e247bfa3c3d1f2e8ae704cf897fcd8fc10050b54046842b82203823049ba550462a8a15529116955481fd10fc28ba60fdb2aa607e7a17383f8c1740dabcaa75549c15091ffc8b4611e582abd47e0241d093b047a02f4812750e0a8e0e437701bc41d2c0e9e113321d387fb21fc9173c1fba0b1a8b16460f057287fd23f99173c3f7e0a848fff05bf0a01c52fe29f5448b0245c54b02a5d0557a1fd50cf4aa62423c012750e0c8e0e46ef81bc40e1c0e86074f0a99954da8bd702f481a011a2ca9420802895e45f7220d80b9005c502de2a50833d2a83d53ee0d160d01067a542a8a5250d008bd752e90e5e5429a1bc408f00e0e093b0e7b439f21bb80de206ed0384838384340127637ac8b5602d402d185456067a47ff2321c0d00a94945eb811e0093a87054383238391c1e86ee06ef81bc41bcc0720038703ad80ec0076d074f01ce00a18095e45f7211482c1a0b8f142f031e80cbc343a127c8542433d233f814fc28554931011e0093a87054383238390ddc0ddf0378838bc1c6c0eb610e9a1390095a24f554291b1e0f8326bb43dd21fa108923c3e287e1efa0cf4aa04467f0a15508f0049d470721bc4222ca1d342f4a859833d23ffc0d00a949423c012750e0c8e0e46ef81bc40e1c073e03faa8fc117ae62660a84867a47ff2321c093887054383238391c1e86ee06ef81bc41bcc06fc038a838bc0e3a072003930395c1cfe074403ae81c381c8e0732074301d800eda0e5e039f03a780e700aaf488b28fc1533029c703402a52517ae047804af22298089a29c116af067a467f01a3043a68b9642f485ac8200a2fd90cf4868054a4a2f5c101c0478045f02579106c0452020d0271c534e0b97542f016310b58860642df21874186c0cb704ff8285d2a842fd91ffc8c87057b018190c82299b02a0226d80a448a17465b0a2f82a1214f0136e27fe08028bf6433d23ff9190e0cbf068b01a0117ae0bee42e202e385306847804af22298089a083605aba163150bc703253028afe52f52859423d1ff983b4285710ddc09160382849c85eb8a57852e8049c4383271e94b8c1005122c05c84c11040145fb21c150e0c8e0f51f821bb81bbe0de602d401bb40e640738040ba2bdc50bc060642b9030dc2c643ffc0b5c047a05d7212750db08706470721a681bbe06f1037603a181d3c0bee42e203fd916f48c9e065b87cfc338c10050cf4a8a4024e21c150e0c8e0e4707a1bb81bbe06f106f301bb40df00e2f038e81c800e4c0e57039c81d101d2c0eae03ae81da00e1c0e47039901cf01d0c076003b6837fc0e7c0e9e039c01d64102e8680548e819e51f6e0ff6467d290b82fd219e51ffc8fff062f0317c0ff8a3f0547ea2d1815fc0af70322aa0491b8e85ae0697036b85d743d7c17ec8fff14628a3f41f8e8ba607ef211e80bda28ce030322be80be4173208028bf647ff2321c17ae23f045f72a3b012bc847a140922be810ae0606423404a3450ac2d5e0802893e45fb23ff9190e04aa14660271c51ac2812457d0215c085c06064320827fc0a80a2b6450ba32d81a1c8612145f1ff945c38a338400e8cb702df234390b3015c2251a065a0b7d0ffe464381150113e2d5e1ffc863e02ba0b3e824f217e917ec867947ff23ffc15fc0af71409216b808f405ed05d7225790daa86d644470349c0d2a06d90366017880bc807f54fbc2a1780b500b46030321fa1164e861420790ad60c0d0401449f219e91ffe0916040ba85700dda86f0507081a010ddc06f1038281cd80e9a0ebf03b60127508f2095703faa2fd90cf28ffe47ff82fb922c48b8f05a30a16515fc05a80f9f8a1780c0c865e030a071ad249e0634032421b891b8c8dc7469381a541a5c06d90366036b81bac0bae42ec23edc50d60cfb50cf05fa433ca1928192c19c6093c85fa433ca17880bc80f5f03f421645158e17fa17ec928d02c6218380c1a71ae1fec87ee45d307e2831c1a02833d23459428410050e5a90421cbd0542433d2a0f809388705470721bb80de20e7f03a2039781d3c0aaf434602e590b58911642f48bee8200a24f91ffe0916040ba1bb541c206ee1417a1c140e9a0b8f024ea255c17dc1fd608028542433d2a0490ddc0705039681271155e891603460a08040bc3ffc19be27e80feb0dde4379283841bbe0de603a281d04c19c10050ec88ecf437701bd00dda0708207d04014376839fc0e88081742d6024585cbc2fd90cd2254d13fb860683a8a3a990ea886ee037881bd00e0a0e1606f3a1c8828821af11af48d27034a834981abe9bb60caa25a119dd0542433d23839437886f1068b11a785fb219e91a2c068c10de233bd0c3817320802854245fb219e94dc88b4613e0a203808f0049d4382a1c191c1c870843770377c0de206f4037e03a580ea20768038701db41bfe0e5e039f03a781d9e0aaf535a81a0117ae269e04af22fb90c0c844d134d8be682a1219e94b52279b467f09649199c230e11d9a2abd08f20a7e0346012750e0a8706470721c210ddc0ddf037881bd01c5e072003b40389c1c6c0e47075b01d801d3c21d34767813904a388bd61231848b920149bd517ae054147ff214153c942fd90938a5d71039070592de219e90c2825d747af88d644c128c9e131203418195c2747423089e081f6e275c4ef7040143348245819de8817431509d593aa419e519f404004200a12790a8285fa433ca3ff90bc80eef03ca81fd80fdc87e243e2a16a0149c270c03f42205d083c25e412f02349c1a4c06d90203217f90890056449750401457f09d514eac0817448b27559380093e888a87ee8200a3ff9190e0b57473da39f90ddc0de6037683a581d3e08174fee8bee8200a24f91e1e8b5602d509c9516fc0917048b097fc102e86ed437701c141c4c071a024ea133811cc04aa027a89c29093c867947ff21788178e07ee43f421ee9157c0c6e05b3248c032441005127ca70c040ba9b790954089f024ea1c150e0c8e0e43770377c0de20e2f039003a580ed00e27072381d801cbc0e9e04e382f9920141bb54624377a0a828fff07c3a17611ede86d644c38299c0d2a0d7a0a2106ed437821bb80de207050398839dc0e74049d42b8812a8d01419e90d00a60543b5297f10de240e60ddc0e7b16af04004d7d81019098c13860a828ffe528d244590a0a9b5e0a84a3cb12c122abd08f023f0093b0401424502458085425fc12f7a2f5d302c10050a84a6954407011e0093a87054383238390e1086ee06ef81bc40de806fc074b01d440ed0070e03b6837fc1cbc073e074f03b3c155ea3f0535aa6a6824f219e50bc405e403f4294103dd424f90a84867a467f09649199c0a7e10e9a8634095a0bd613542118023443ff9190e2d5e17ec867a434022f5c12bc9613134f09a70303419542258343a44cc866910c6983285fb219a819de861d0a45093e42a1219e94b048b4612d4899c919fc2592466708c3847668aaf423c829ec14fc049d4382a1c191c1c86ee06ef81bc41c5e07200713838d81c8e0eb610e9a13900a1804ad05eb093d4d4c496f10c2825d7424083d7c093c867942f102f18178e05e4077781e541f6e07f603fc01005127c867a47ff2987d15fc2635448b0245c42b8081752fe01a010dda86f0507082f5c0ddc06f103f721c141c4c071a0398839dc0ec8073a024ea13380ae226094473012a8193c0d0602d8a680809ea06d143f421ee91a5c0abe063701b342c8c1fc94c5c85aa11ac87e5c4c12a6240fdd07e85305232784c4807ee455f0988916be9b3349520d9f832b01965302c17e9214e0abe4bd107e249fe016a00c5423590787a1fa119de8cbf0335019a44bf825ff12f3a1fc90f8a841e02e0a97901b4c8d274bc1235908ad8bf6840ba2fb922601bb60cf4a53c4340211e80ed0a060093b05414292029383e1419e908f2049d4382a1c190ddc0ddf039001da01c8e050c0340232b828b411a10dfc87004377037981d2c0e9f311113f90bfd0401440ba4cac248410010bf4898e0263108c82fd23ff91abc06e20270a192135f686350d1206998200a19e909388705470721c210ddc06f1037a01bb41cfe0744074b01da01d3c0ecf040ba1a0117ae0bee45f3219a44b7c8cee432b05ac833482be85cbc2fd90c0ca53243a8a1d491d4c875445eb81bb81bbe06f1037a01c140e9a0e97070b0379c093aa34a09390bf645ff096484a64865505eb8968446b233ba4a9a112c0687261980ed8876d43b721bb81bbe06f1038481d880e0c22d212a7849d849f215090cf48cfe11b1a34580d140aaf472f21cc10de206f4070701d40093a895717dd0401449f2150917ec867a4fbc08f2c36aa0aaf440ba8fc0093a849c423c8255c08f4042a02450245822c485f9437881d350e9c8714075301d841d8e06ee06ef838bc0e3a0e57071b0957117fc2078468b0cde85fb219e90c0c915f426706de11a0c04f5067f0271c47e8861e47d122b60a81049c50d00cde8200a1d911d9e86ee037a01bb40ec40708040ba1271122c048a19bd062a0677a18890ec886ee1d5d0bf6433d21a014a64876843b522ff80ddc06f1075f9b788200a19e90d00876843b4a1da90ddc0ddf037881c141d8c06f0081c881e10938a07c19bd08d749fb08360ae50655062b06788310058c831c8d0e828b25948286415094876049d4382a1c191c1c86ee06ef81bc41c5e075103b401c381c6c0e47074303ad80eda0e5e0557a940137463fda1ffc8c6e032429160593c3d7c1feca4ed222d05a50f110542433d229f80a78068042860341c28b42fd90cf48ffe46438279d09e28685369709fa09c9054147ff28fc1168c050507db819e519f4049e42a1219e50cf48ffe5252017880bc80eef03ca81fd849888bd702f482f580d0087ee43f4229f809c8246303dd231b80c908dc646e3a1a541a5c06cc06eb0164519cc8ac746590ffe44af2874d111c24b903f4272f819cca32c49e6818d522dc3ff90b5005aa059701f891e1e8d0e464f0339d0dd28dd646eba349c1a5c0698069301b641b8e06ca089208160324412790cf28ffe452f814c80eec079203eb091cc12bca1d34447091f41f4c85a802d502cb808a807d243c1234390f6c8c9e0673a1ba50dd48dd646eba349c0d2a0d2e034c034980db206b606e381b282248205813af1cbe0673a3278489e0d0e47c3228bd130c09df0e0907b682a1219e917ae0bd6034023e9914f60a7e0e5f01f2509c80ce746732198448c61f5b0f6d093e45fb23ff9190e0bd702568915d369613c61ffc8648459324fb86e3424f90a84867a45eb812b40d0089e7453f04e482fd22fd91ffc8c9e0328819401a1c8fa7431a016f90c90928d0371218191a4e061424970ce7467321941196417b02df4239808f2047a07fb290b50a828a4f0f8b049e433ca297c0a620fa747c321944e33412790cf285e205e381fb90f8a86510673a48cc2d8c158499ec3bbc0f2a07ee4787a1fc9372a1f8a3ed605a51e2d093e42a12255814dc049d44e3a1c150ddc38be0cf48e9e03b5045d45f7419e946de239451c22341c677419e90e0a0e8e03a681d90093a8bee51da8cee849f215090cf48bee42570255c0bd20bd70557a8d08197c86804266829ecd7c410050914042c04ff8540833d21c151c1c910d437701bc40d18076837cf0401449f22fd90cf4849d424e211e008f20957023d0205d0bf29162424501d350de206ee038201d840ecc2078438481c741cae0cef51b3a30d846920cfe0a81093e472f21cc10de206f4070701d40fbcc1005477011b84fed01bc40e040e0e11d0a1275466e080e0ff58480849f22558095c6d261a0e05ba0bdd093e51d321bc443a6895702f4812750e0c870846ef81bd00ec00ecf3ae90e0e03b081d98093aa2f919dd040145fb219e90de00e0e03b081d9840f08817424ea33b917fc0684438d093e42a128e290de20e0e024e212c812cc0aaf4db58bee849f215091cbc0e9e0557a12d45f7424f90a84918411b9a1bc41c1c1fd0024e212c8155e872e43982377c0de80e8f03a8017b85f7415090cf48e5e03b51c1c849f215090ecc8ecf437881bd01cbc07083ef50bf651b1a33b917fc32fa127ca07850de01bc4093a895743a7067a434021da146241da6127c876443b323b3d0ddc06f1037a01bb40e120e96074f01c20093a849c44ab88680c4441005093a849c50d0087114672042a13ff093e4383238391bbe06f1071b03a7813ce84ad17dd040142160490849f21275144e0cee43b221bb80dda07090ddb04a88200a8ca449f432fc417a0fee45e70489048b012a10e128e16437701bc40e0a06f00d1a0817849f212710e0a86ee0384839fc0e8804a842d6017c05cb417c0172c85b517dd06ee06ef81d341d2e62220802893e4396a1cb91cbc86ee06ef81bc40dda070903b0038380ecc049d424e233b9438c08174487812a108f2047a197d049c4382a1bb80e4007262867049e42a1217e90cf28fff1166217840bc40bc605e383bbc0f6007f5480721a480ed0876a476ba3fd90ddc06f1037a088c40e0a070c07cba8b49177e05dc02ef01f890fe4a2b90fdd049d5167049c8ddb011e4254424f9434240e60ff222b8424f217e90cf28fff02f102f18178e0eef03faa2efc0bb805de02f001f890fe487ee47fb2429c923417840f608ad2093895ed0a450fff110b08ac03fac1908e1b412790bf4867947ff288bc0bfc86d9436d21b711a4e0695034d035781b1e06e203530369c0dd0069903242323d0d10228f07fb288c40ccc8bc605e3812880fc49096024282b9c2e04899009388705470721bb80de20709039001c981d2c0768072f03a784464066645bf024f90a848ffe47cba89c0237084a842d4029e80fd085214557a31b8142e85340f75093e42a1219e9094c22660340229ec0a428aaf429a8a17833d233f8cfec1204448aa232033322df8093c893e433ca2f18178e0eef07cba17010910224c081ca1bc41c2c0e5e03a603a78444ea2220cfe84a882002103011ec04064f9f81080084a1382093a8705437701bb4446406664777810010802849e433ca2f18178e0f9742e021228102e840c02bc840687fb215050a4c84de0bf48ffe430a830bc191e86e2469381b3910d419e91c2c0e5e03b501a01127c85424244029ec09508956155f0bdf057b85cc824f219e5178c05e4167d049e42fd219e51ffc8fff066f886b80bc40bc605e3817901dde07f5467b019f00fc4a1f9430a01854185e21df10de0323d42e4849c4371212041a4e0da60b8105fa47ff217f9429686d946db2429c1a4e0d2e03f721ad41b1e0d97037001b880d6820660882a19210f8aa0d044e321389210004e6087e8f0f830a0331840f0a1b510de01fc90de2049d424e238590d041bc40de06ef60a84867a472f03a780ed40aaf48c28bee8200210e40b08841409c3049d50d0049c847b823d865f41005127c84a84248211e01c0e9f31102f112440610bf64382a1c210ddc06f403a883b3d03ac2fd90dda8de7437701bd00ec8075440eb0fff10b0a85a80de20e16072f01d200e980e9e10c6812750938a19d0feb0488429b0401449f224590a7c1005127c8542433d285b10b502188040ba243c122c04a844ab8255817dc8aaf43460be68384285ed0de8062a07678cef849f215090cf4849d424e223dc08f004a8425902598155e8bee434305ee85fb21c150e1086ee037a01d441d9e0606462b0cef82fd23ff942968665430a870346e7c24f935ca81ee17ec86ed46f3a1bb80de8076403aa068dc677c2d5881dc1d9840f0862a19df0541453b09f78200a24f90ed0876a476ba1bb80de206f4038281bc00e18049d424e2205d0912047809511afb09c105fa433ca3ff90bfca13b436ca1a20e06c24f90e1214512287061506178323d0dc48d2703670b3e82fd217f9198e942a0db50400424f215050bf4867947ff23ffc0cc2066202ff21fc90db286da46dba1b710bc205e205e302f1c0bc80eef03d801fd51fdc07f902500128819ec05dc069381a540d30069a034e034f81a8c0d5e03628363c1b2e0d9f037001b880dcc06e9034f035fc1b1c0d9e06bb81a640c908ce7507001019083c20e403e2a14280ca8847602d8283b00acc8590107703c3d08b008c6423121510107e083e146f040149fe20e68200a838c157c0f0f43f4216a8385c101c2c3106514111043202ba8b07906f093e82002100906141bb50de086ee037881c141c2c049d424e211e8091212a20a828a6741a304480b25088f09d3040042a0a83240b08840d040f01649062410010a828412020a0158018de8a6709d304005047a13180828082625790400424f215090bf4867947ff2291c14bc0a570296881f80bfc86d9436d21b711a4e0695034d01a701abc06c506cb81b800dc406e9034f036381b3c0699032423fd919ce9c1902f102f180bc80eef0250012880f8a8f97432881988411084020263026f9204c899f0d7d86ccc116c057a167f0400420321348137c84e044c386bec36660c6f444b1c3b87fb219847cbc245840bc127522c4895723710bf6475301d980c0c8cef43070cee830321bb83a8c2f3c0ad005f943a6a1d390ddc0ddf039c81cf095bc68f424b4196408f80cee424ea3b3d0de81c220ddc1c16198c170a0a828525146f117917dd088e08d105e81a1d0ac60bfd2034191f0c9f0c191a9e191d05740bfd0ac62c9510344b0c21bc408f406f00707070a8fb7440d123c212720802854245fb212750e0a8706470721bb81bbe06f1037681d440dec0729072f0205d0c0c8aaf492f041d8294015050a521e960bf485844d088b0782c80acf820021611404684120c6606d98447811911a7c86a04693834b80db206c90200217e91ffc85844583a4334082405fe4232218580d4493fe191f063e191f0ffe46438802c5f7424f917ec8ffe4643817c409681c2404e39c1785e78b578280227f910ac22fa08028bf647ff2321c102e8606450b818b83ff80540426d0522826c8217913f6188a08028bf645bd216f1184c1ff004af220d80b2c15c20a84867a4342014d432ec26982ff424f93fa004a84384a1c310ddc06f403a683b5c0bf285f84fb9067a85e7815b82de424585f342fd93f9419ea127c87644fe411b985fb219e90cf08cee461b819340d14337a080286f0070701271093a890f21ad064c03268cee849f21d991d9e86f1037a03a780e1005f844b3049c8200a24f917ec867a48dc21bc40e040e0e071701d840ecc1b79024e21275121e09660244012c4090085f8441b81d350e9c86ee06ef838bc0e3a0768071b01a0113cc84e44fcd833b919de860e197d067a466701a24136e1406093c867942f102f18178e079507af83edc1e1e87f24853821dc15ce133a341f0cde19dd0401420c81201179e1156127c8542438d238d90ddc0ddf038481c180e5c04a84db3849c8834849d849f212a8095a049d42fca45e4707417a00b74068043450cee8dde849c85db833585cbc24f90954718e0ddc06fe377b093e4b0c2127112ac1bbd433d21c01234c8de603431224837681c2480c417e91ffc8c6e0e05a1921182c12490dc5049e42a0a17e90cf28ffe468f81788178c0bc7077781e541f6e07f603fc01fc90fd090a7057382af82af4133d0bfd1b660a8305424e0002abd34428e5f422e03798e3244a90d99c271c0e3a075d382f074d48139c7986ef8dde8200a150917ec867a481da58fc39da06f1037801c840e480e4f073301cd41cde0740074383a980eb00761076381d983cb29ef0427287c1919fc1d404537825fc0982080f03008301c1eae8aaf4e84814f00f5a9d8c4f5f8768c3d4410050a848bf6433d21a0114fc0aaf429a029b83b0691a6046b2235d3808845c04ef013b4098004c203008301c3a283d5e0802893e42a0a150917ec867a47ff275cd0a081eba4f6881a0114fc0aaf4b1b014d4095091a60384a1c290ddc0ddf074701d340e3c05f942fc21a281a2e0cee432c9e2a82a122fd90cf48cfe0eec014d8195c1e730557a19e10a781ebf02fca2f5c3d1e115f42860307c28ac3a7d38f28de60f47a1c00d51424f90a828bf6433d23ff9190e1e5f467f077603ce61e91430081ea10f5887ad4f47a261c14ce0c6e05eb817e50e9c8e9f46ef837981d6c076d0380031e838d688d7464f02238095404ec4b0c035b90f3c8d2e023a835ec288471e434781f8a0802893e42a122fd9098004c1040781804180e0f574f3f07000155e84a8429e01c25226076320a84867a47ff2321c0a98068602fca1d350ddc071d03ae96498200a2fd91ffc8c8702f4019580bf2874e474fa71e51bbe0de60407818041bec0eb603b681c0018f41c6b2c8f093e42a1219e90d008a7e0f280aaf849f215090cf49dcc0f0d81a0114fc0aaf4f210791d0e9c8e9f46ef837980e520700029ca12b046bc24f90bf285f84257017c4eacc1005127c854245fb219e92c6c05350254246980e12870a4b170235d0ddc0ddf02d681be81d1c074d038f017e50bf08d170f13017b9382684c0026089fe8200a2fd9179e08ae440781064106c0b7b432e0181936b81f8a08028542433d277600f601c7902fca2f380bd006860e382341c17ae0aaf4384a14f00ddc050c037d01bf811ae88ae420c820d808340a2e0b0c077e43bf807b94eb807b582a0a3ff90a0877de188c058e2517054143e2a299c3bcc0ffe47d783fe80fd8877c04c382d1c18dc16160e0921921138c92bb0dc5054147ff2347c0fdc86510673a1ba90d2a06d0024f219e5178e07a2423a85b1849f217a80bf2874d474fa1bb81bcc070903800235911ae845d2539040142a122fd90cf484e50edda750114de097f0260813083a121d45428aa34181a0e11aa09e50542433d21a013a588a7e02d702abd0a6874560802854245fb23ff9190e0a9f0348040290ed29c8346ef8130009820c07038f01d78b24c1005127c854245fb219e92c7e1ced0eb8275cd3b068cfe0ea0229bc12fe04c1040781804180e0f574e0002abd0a781d03033d217e50bf085ea0683815c819dc964545c70cde8200a150917ec867a4340229f8155e8a6e08d30235d380884ed02600180439c00cbe19dd07a607b7a71e4d1e424f90a828542433d23ff93a8a0f6e07bb83de90f7807a607b7a347c0ca21c7902fca17e13ab00680453f017c4155e84ae0e4d84a88200a15051ffc9c7042f502f5c0e1287b8437702d1c0df406fe046ba22b9106c058e46230339d0a0a72fa0a849d2c4537875013a763d5e38f21c0442fca1bf9211a71c208028bf647ff2321c101e060106038197818ae058e42b9217a8245685f9488f876d82a122fd90cf48ffe464381a0139f60a7e0557a29b8234c08d6446ba70113694045c022881804180e0f5742b90315c0afc2c5e0f6072ce0a84867a4349058fc39da1d090340273ec14fc1ce002901ce6849f2150914de05e80e00017e50e9a874e43770377c0e120e3602542227c278c24f90a84867a4340229f817be0aaf42fc229b80e9a91a60377023590e126f260ed08ed7437701bd00dfc074d0386103182bf059150ad01cd40677233790a84867a453f01a240d1409fe42fc244c038ec15090cf4853c03341c20849f23ff9190e065602dc017e50e9a874e474fa1bb81bbe0de60384838d81d6c0700063b8235911ae84f2422e812b0254417e91ffc86e946eb2349c1a5c06d906e381921191e8635353d1c830805072b90fc48bba0fdd093e42a1219e92076963f0e4881bc40d0086f0053f071e4155e85f942fc212b80be211a60254270100e1285394377072882fd2724c19ce8ce64328124682fd272187ff440ed0de206f00e3c817e538e085e80384a1ee50ddc06fe38590625062385fe8e228f1783b421da91dae86ee037881bd00dfc06f003861bc386ef876d83a6a3a7d0ddc0de6038481c00de1c15a0179e16660e9a17e6127c867a45eb81a18380012a20a848538384b1b3304c704e1826304068673a6f2050fc1c0046b4255c3770235e080085fa4693035981ade06d902ff2132409900406427115ea824f219e51ffe0530049f8128409706c0a093c867942988a168d1f04e18e09a37f924508ddf05eb01140deec1001093c846d0237049582a0a2a38124c143a0bf085f942f81a82856705928898070982a0a3ff90a0a26fa0cf48768076f9bfb8e0221c0138548de602f492248d9ea17c0a19440d1255470120e0091a646f3017a0912419842ff42f5c687415090cf48e5e03b506fb8557c1c841c9e0a170a410680453f8aaf88dc872d833ca6fb47ff4140109fc8c3f0c83162e09511c1008030ffe46371c0b846b2235d08b8516627b0323e186e181a1ffc86484a2304ea86a7892e8693834f8463c1ac04df4100511ac9b4a022e081782a1214f808ba0aaf4db488d68346868082a1219e90e0a8e0e437701bc40e220768072f012d9155e85f105378680837101ba40c90868219cf06e20c91076a0b031162849f215090dda86f0437701bc40e5a116242570aaf8387095e849f215090cf484ae029c058885f7410050cf485dc0d9e8205d08f0049d4da4a1c15221a8bd7037702f7cb964117425441ba90d2a35ea0802842c021505018200a24f911ac88d7422e01174b07c100511ac88d742150106440bc1c012ae017e60802849c424ea243c80e412d4127c8542433d212c814fe049c4382a38390ddc06f103b403a780d0085e817dd05290a830c1f0c0d0534138f040143b4a6e703b542b9cdaf4377c0de2071203780205d121e045e096d05fa4dc08339919ce8660064f817f90db286dc469381a681b1e069908921a1785770b078583a2118463c15050a4c066219cd06e946eba349c0d300d26036c81b282248683e22580cbe22bf078442e80f0e849f21509237086f107070127112cc04b202fc22abd0ea086f40e610e5f46f3070082590aaf829481505149c1f222376323a17ec858e4dae018343034160525321b2617ec8b16430e058e8d9f840186eb8ce783f022e783f0c24f90dda86f0437701bc40e0a074d070b01275352e17e60c2431de089c235e093a91e122c5040145df81275093885f8420e01241171e2c5a0832083709e3093e433d21bc1286486f105ef838580ed411624b0304a88200210e4d4ec15051ffc8d1f0331033990dd28d27035d035f80a1414720a84877242840ee78200217e90ab0055903ec221dcd53415050bf4867947ff21928192c0ffb43e72347c0c500529053b0267c0ce2923235390542477d214203c741001093c846e046f03cbc0f341a89146f054243c1214203db412790a82867947ff2297c1f5e8d1f152f04004218810d82034143028a415051ffc8449063706bb909881ab24270a2a588dec10010a828ffe4d6d81191152c0648437126b606e3c1c151c1c8708437701bc40de8075103b403a781d9e68f208008d3e43502349c1a5c0d2603581a42861705fe839b239bd0e7086ee0378837980ea20768074f03b38d1e418a42c14101908b0231e0c6c323a1ffc844906370119128402c9e0bfc86090c910400436ca1b711a4e069a069f01a6408c88448080d04e142088464862f8c8e82620223c33f8138609c091bc191d0bf646f3a6a590de80c56031501d5030343ff90c520b4f08cd0582849f21df92d2484aa11af063e0bfd0434080d05fa433ca3258192e1472099a145212ae12a20dda86f04a1921bb80de2076403b5058848b143c3d141e3dfe08009a640d139a4b86bf235fd1a4e069506af01b68344e138209508bdf2c0d1a7e34b50d270dab0400424f215050a848807020202218110e077a077b01dc90eea9a27450781b690ee8869504cf829d80d7013e60a84878a450787c182a121e25141e1f02080086da46dba1b710d2a0698034d035fc1aee0699348b0400424f215050a848886044381dc90eea8a0f03ba2267c14ec04e0480da4a5c6af413811abc8d27069301ae81afc040642850120851bc101909a4138224681ac2084a101a125e964b0d630bf645df017e50bf09621431503158303419603034178011ec12760b483ffa0b4a3ffa1ffc85a40fc504e04200217e909a2112002ff2578c203417e91ffc86242ffd069a036e05fe8262040682a122abd0e5a8e5f4377037982c26070011af05280a830458080d040042c222c1d341e85620577108b8304018582ff417e90b088b0742b0815d82ff43ff918dc044902322275931b834fe1ffc8c7f1ef70b1e166f180b45a30493c0fb867ea17ae62220d60923408c9093e42a122fd90cf48ffe46438621c33208bd6025682f5c0bd2095702fa06660312e1776437881c601c6e0e3f072f01cf81d6e076a03b882abd18ee06804346a669033a2849d4382a1c210ddc06f403a883b3c0c0c91d819df0bf64ce2818190ea286ee075781d9019de8ffe4643866f116ac18b217ec91d8061f033bd0ec886ee073f81d10306a5ade17ec8ffe4643814250c8004fc05aba18190ea287524753a1bb81bbe0de603b20381c1c9c074503a0833bd148c85ac02c30172448fc10050a848bf645070139030b004f44303226580ea88817437a0de78200a2fd9098004c20b8d25a49092218451c8d07b00200a150917ec867a4cb5a1d910eca87664c2f81bb81bbe06f1037681bf01c5e071d03a881da00e1c0e47071f839781d3c0817430322abd17dc88fa04af2113408340a2f465701a011a2e08be2f5704014c83a658108f21022424ea1bc40e0a8e1e0377060dc88e410050cf48ffe4643865210b5019320677233bd195c06590c59a1bc41c3c073e074f01da8306e0bee43402205d17be06ed4c6519298ca0a625d32648cae05ab019e10b0c64a20a848ffe4643833b919de8cae032c862cd0de20e5e039f02abd0a10192842c30b5785fb23ff9190e066a0c4ba1819195c0751433c21bb8c8dc2fd91ffc8c870c88264690cd418974303232b80ea28678437702c3c1d5e18b21ffc8c870677233bd195c06590587862cd16ae86f10e7d0ffe4643860b9308298480378833bd0e7c062a16af040145fb219e9311e8cae032c8625c19de8c460c59a1bc41c3c073e074f01da817dc868045ef863280c0c875143a921d510ddc0ddf037a01c141c0e0e4e06f38205d11f418b944af2127416ac05a804470247c148c899e0c6d8f0f86afa1a5435b412790a82867947ff217880bc807a243dd21fa10a50043a063701381164e93ee1abf0d27069f04648200a2fd90c54061d0c5c8205d0dda8dde43770377c0e0a0e07072701481148c8512024e891f87ff2321c11f4095e4453011345abc100517ec867a437801c101c9e074003a303a982044081742d60181911f4062a030e81870148c891f42e4a2f7c0d008768437701c341cf6095e4226983285fb219e90cd0066a0340218190ed486f11d4d115f467721bc40cd00cd603a603a7817cc2fba17ec8bfe03008196030fe0cee433405d3cc3b410050ec8876543770377c0dda0e47040ba23e8bf3c100517ec867a433c244b0183e1866040ba23e8145e8e46439221bb80de2076803b71442833d21bb50de086ee037881db00ed4510a0802876443b2a1bb81bbe06ed038718388200a24f90cf48ffe464382f58095a0bd702fa01a0118ee11d8027a233bd132c111d0ec90668033505d3cc20c1bb80e4c1697466b05208200a2fd9305c8606437881d511c3c06f406f38205d11f4045212bd05e902fa016b02e4c3ff9190e095e44530b578200a2fd90cf48ffe464381bc01bdc0704072781d000e8c0ea603b30457d102e860646570196411f4066a02d6033bd0c3a062a0290229190a22091f420ea1725114c0bdf05aba1a01288e39ee0802893e45fb26005098004c20b36a5c6916fc04912d39172b03ee17fd8b219162862705fe8200a24f90cf4975f467f019a02ee68bce05eb012b40bd209570bf32196019dc967643b2a1bb81bbe06ed07238205d099828be0802854245fb219e91ffc8c870bbb21bc41bf60718071b838f81c7e0e5e074f03adc155e85f8463b8281817be0d17045f05de82f4c97be424ea1c150e0c870843770377c0de806ed039301bd80e640ecf040ba5bd4677410050a848bf64bd5a283809c804f444cb0205d0dda8dde43770377c0ec80e070727033bd123e061d148d0ffe46438271c0a1284d80a05040142a0a150917ec8ffe430321d450ea4875443770377c0de806f5038281d901c0e071607270379c093a0cee440ba247c148c85214288826d9083a8a0e02af01e891e1e87ba4bbf87e882a0a3ff90f0487b647d3225bc18dc0449021d050842ca43ff92eee05a50f0b0b471ffd0bf6475305bf830342fd922c485f9437881d350e080e4f075301d98204406ee0677233bd1dbe065803032187423b08a4645ef891f833d25d082e9e116242fca5cd10de2074d43a7219600ecc06ee06ef844b00ed0076d28850bf6433d22f5c0d00876843b521bb80de20e4603b203a980c0c86582d57093e45fb219e917fc066a0b9a22f58095a0bd702f48255c0d0096fe4378876a833d245890bf286f103a6a457d0ddc0cae03b406808200a1f702d1c16890b4a219a82e4417070b8a916282a1211e4093a96184382a283c0ddc16132be5079e423c812752d24911e0e0d06f103780205d11f4044d04af21c350e1c86ee06ef81bf00e120dfe039716eb849f22f58095a0bd702f48255c2dd216fe437896ef8200a2fd90de00dee0727839980ecc115f440ba33bd0c3a062a029022b7c0a2210761bf60dff070b0397808d2964208c1040142a122ef8176e0be70b5ba1bb80dea06fe039881d9008d288d7456f8283c2dae041d0b56081785fb219e92d90068043b4a1da91bbe06f10703839382d84891f0288829190c3a19da2d7e0676428885b090de20dfb08c1070407278247c290c2fd90c3a11d843b8a1bc40e080e4f048f8a4685fb219e91c0c072603b403b7c123e0a464340230fc346c19a0340459346ef41005127c8bf6433d22f5c12ae0a2f42660307c102e86764378219a00de2076a0d0116974377039180e9a10692d250e0603930247c51fc2fd92d12181a08028bf644bf8130828a415091d4c965d43788283c81dc100517ec86580b3b21bb80dda1613040ba23e809980a2f4723a1c951bbe0de603b2837bc0cf08c1e083b093e45fb239180e9a076402fca19e112ae0c1f145f0401449f22fd912fe04c0026103d7919ac052043932393d0ddc06f107230458912ae1452127c875143a923a990ddc0ddf037881bf81bf41162425695ee8677228f828b424f90950870a46ef837e823041a60355415d4203419044ff4345c5f3422b846bc11402cd440ed162c86f11cdf054245078581446b41cb51cbe87304377037980de80709038001d40818c24f90a8484a6022e823590e0091a646f3161c82a1219e90e12870c437701bd00e5a074d076b82abd0bf0853605ef8680833d219e119de8d0703450680872f814d8557c34b81bac339a093a91e12077054147ff2347c7fb41005127c86ed03848205d089a12a208028dde07238205d083404190a290c9f0bfd0bd70d01093e42a1211740a7804a8429a8aaf8368a34b8366c24f90a84867a42f2817981f7407cc43e3217d914ae1179204510224378837ec1bfe046008d30705437707268886849c820024b2c4fb417e90cf28ffe462f0317c3234263c270c12790a82867947ff23ffc0bc205e205e302f1c0bc80eef03bc01e581ebe07d507db81fd50fec0fee03fc8128819ec067c0abf056d9168c06484371237191b8e8d27034a834b80d9c06d903660375819cc95ba4844154682fd217f922360c2f167d0ffe463f95ae82f484a886938d8f87ff2470c32442ee815ae2c5a0bf48ffe432321b891b8e8d270697034980d4a06ce036c81aa40d6006c906eb0339919ce8c9e0acd230bcabfc15050bf4958045fb819800fe4954647ff2562c0fc48b074583216980abc13ed0fd1040047ff22ed8167c85a245a3811680fd094d902032549c24b417e925ac17fa1ffc94290a42231f8abb4198019cc8b7f484e86e982002556909ac156d421201084ab7c379874fc53340d9c168a080085414ab003399273886e94376221181a4e069a06b78355825d227de0bf48c2f0a66834dc08b4109a17ac48a208008ffe4aa222d18191e86e246e32371d1a4e06950697034980d4a0dce035483758080c8ce64673a5364969c3c3d12de502e0bf494f20a838549129960ce64673a30bc0c300660064f01fc9299a040047ff234981acc06ce02032138918dc07e847ff22cf90b4807e245db0549c25e4125a11cc04740a2087ee8200215050bf48ffe4a7e813e90c300ce64374a1ba91bac86ec469381a541a5c069a069301ad80dc20dc706ab01019191e892e424b22d1c151c0826020811258200235bd0d708d27034a8353c0dcc06e9034a052ec24b415050bf48544049721aa91aac8698034d01ac40dd812c919cd054147ff2535c0fd08c6e0a7001388292c8544053b05314121c8660067321ba51a4e0da602bc0b7f86b32359d1a4e0695037481a9819cc86600330890e82fd22c7c297494cb0673218600cc00661048721a951a4e0d5e09c106e946eba349c0d300d6603589122820021a950d4c8d27034a8353c0dcc06e9034a024bd294e339e080085414a4b22a180a880a760a530339919ce8660048721a950d4c8d27034a8353c0dcc06940497a4b48203410010dd286ea43762349c0d2a069a069301ad80dc20d560203231bd125e8826020810118a46033990dd28d270352835bc1b4c06d9027d24b009afc17e90c3006600330813e9121c86b946970d4e8200217e90bfc86d9436d21b711a4e0695034d0353c1abc0d9f037301ba40d700da7037401a6419cc8ce74a350101925a404e142630105095e4515c25b21466022d146382002109409a84a9a1ffc8c7f13ef040143b421da90ddc06f1037f01bc011ae889e102f0bcf2889054142a2029d825b024ba0bf291310d0105f00951093e42a1219e914f40a7b025421a010e1886f41daf06ee0ed110900d6d0421080d0bba02b414188687068082b402f3ca02410010bf48ffe42ac815680fb08b560783231fc08b20c8f486805a0850b85218376a1bc10ddc06f103a681da8883c34b80d6013860d2a1ba20bf48c0f0304848e4673c11201ffc8b4e0867211910d9886951a7f0709470b21bb80de2074203a0124a8a090444822c486f103a003a1ca0641c251c2c86ee037881d080e8005ad0b790ffe463f811640b4a08c742d0a433c69f416f9264a874248469112823224ff432441a68372c4964372c3ffc0fea8b560fc50ffe42d3018d41ffc858448e1064887ff216980b0890ce436421a54366412790a84867947ff23ffc0bc2067e07af81f540fea87f607f701fe409440cf6033e04d6512ee0c7e09d004e14990c349c371412790cf28530029904fa848305c082002209c0824092f491d846482fd23ff90c1406080673a491c32441001093c8541433ca3ff9250a925442c2212c0110c0d8f436421b250d948d27034a834b80d3006c2034e81a801b0e0dc703550375c08c88c8f4324224bd19cc84a9034401040089884e8054ba14c00a3404f814ef0aef026b04e7125ae4e6219cc861a4374a349c36f419800fe492954693835bc271688e6094da327816bc07ee45e781768992c10010a82892f424b21510084227de0800937a0203234991a4e0d4f036281ba4159e8ce745af1361820023ff9104e136146a7a1aa10d528d56469381a541a5c069a06b301ae81af40dce06e381bb009c4864646732339d139c0661050b12d0824b24d74960c2dfc09aa243a0cc20660048724a58352c10010a8285fa42ff21b651b6e86dc469381a600d340d4f035e01b980dd20d77034c8339919ce933f02032209c125e8496454704b410a32285a0800840225d10c9f0673a48cc5afc1701213a363e08029162437881bc0102e889e046ba1bf90e0086ee06f301da01d3e45821bbc8ddf1c0f06ee06ef81ce40e78491622c485be43788e87837808178200215050bf48bf709802209c0824041402b104c20125e8d4f4354235591a4e0695034d01ae825908d7a06e701bb0150c1015032a0ce782a0a1510151c12c8469381ad40dc011252547040042fd210191a4c8d27036281ba4159e8ce6430c0339919ce8b5e0977a1aa90d3006b109c105414497a1510259092ca46938d5e82a2092e82fd217f90db286da469381a541a9e06c5037481ba0159e8ce64673a2d78092c848204830666894c86a9860b04e1836ca349c6a7c125908e808e70ca904004413810500ac4050e0ca9042209f505fa430c04e082fd235bc0db205fe488d813e90c30129a19cd05fa42ff2446c0c3213ea0b6019521a4e359a09508aaf48be0709858f0599849f215090a100451046ba1bf91bfc86ee06ef81c240e1c12a5095106f10de10d96434d01ac8270c170033342f584af4349c693417e91ffc86e20374819190c2a339a0b48192208a012a219ce8dd646970371c94a4349c6b7c349c0dc40ffe463f81690647c209c2034100110ce0438080d0bf64308926387ff249700c503f3e08008430021a840682a0a3ff912de0b4f043b024b90b0886aa434c06ca8200a150917ec856a02b48205d0c0c842c021681635186c05014281228384e3c17e9174c058446c7a1b291a4e0698036c8375c0bfc8c9f19cf0c261a1d054149268ffe86938349820341330132e14e60c523ffa0dca88c7434d06a2820021a580d601120080d0ffe45a7821d8248092350b09054142828ffe85038141877fc1b642ff416b45bbc17f91a4e1b662376375a0cc017fa163c166a17ec858e430691ba82a48c8f82a0a3ff912de087605a788c7891a06a989188d5e891b84e18338a1ac50d30375e0d928d2e0d41122f0dd506e946938d7e86e321a54368419e91ffc8c87225f0c761a1d0d2e035804e08380246991bcc05ea074f85f98200a483d17ac116242fca1bc40e9c8e9f4378038381bbe0de6038701c0012bc8478040ba21e808d2842a09390401449f21509232a8a0f0901221e810fc08174378247800de20e160951093e48fa844340bf0849c43a6a3a7d0ddc0de6038481c00095084b108d30401449f2479c09508709438521bb81bbe06fe0382837e808d2849c42150460849f212d012cc0469424e237fd0de2383a0cf486ed437821bb80de2074d03b5045dc8b142fd9186e0c360d1b1039024ea14300a2a12020a84867a4384a1c310ddc06f4039681d341dae0aaf42fca17e10bd44616191e8b0746e3a34b8364c1a541a6c105609c286484358234b86e3c2c7859b44234254424f90a84867a470b039781d3c076a08b1212a10bf084b502f882abd0d0c1a020bf2911f1c6d082f09e30e5e155f093e433d21bf90e0086ee06f301c240ed00e9f025421a010be217e209c08d96434d06b282fca45102cd424f90a84867a48bd817e50bf085ea08c2012a10e12870c437701bd00e5a0ed70557a1a30340424f90a84867a42f8812d40d008aaf43b421bb8396c24f922dc150a0de23a7a22e824fa0bf085ea02f8868086ff838581d3c046a4254212d02fc41d351d3e87504377037980de80709038001cc00950846a44b38aaf874f01da8201417e617ec8ea603b30181919dc8c370cf1054243490100517ec85f943a6a1d391d3c86ee06ef81bc40ea20e8603b3019e119dc8c37030322adc0aba2dde16ae17e6223e1cf2127c8542433d21c240e220768225305424537011e80bd2095e45f72447c3874449c2a141509155c100a42fb21da10ddc1d361a0c18f20eca8ddf1d0d0bf643068184033c412a10d008489053f84b688088c6f8200210c88544138909cc138609a013821bbe1d3a1bbe391e0ddc06ed102f05fa433ca3ff918be0c7e0bfd0fff0feb05ce0fe50ff642e807f2849f21509097204ba09510c7f191f0705470721bb80de20768074f040282fc432bc303410010db486dc434a81a681b4e0699084b040682a0a17e91ffc886e0447843a8219a05fe436ca349c1a7c06b503710118908c88a9605470323d13dc40460a8285fa47ff2363d0d928d27069701b640d400dc702ff211910c6c0a960c910ffe463f811642d0c1271093a8916047b881787ff231fc08b20c8e42d0a1b891a4e1b3a21023ffa10dc0ac60b09040042b0842ec080c8aee084b22dfd0b808d8f4364212101a4e069506e781b40205019920800854142fd23ff910dc0584436421b250d2a0d2e036801a801b8e0b5f42d82303c08200648454b046484370406836ca1b690db88d27034a81a681b1e0d9f06d381a6484e4349c6d341001212c040642b1016c1081c161208008aee02e0220f8583c1b31191c86951b8d05a1422d04068377070982ff210190db8869a0d330ffe45a3016a816ac07e843f122afc0c6a16460802893e4206041a0207686f1037803838102e849c424ea10a8121e08d6437f21c010ddc0de6038481da01d3e04a848050255c2fcc17e91ffc8b4602d502d580fd087e2463f8158020aa8d9743662349c0d2a06d906e3017f90c4c0635191d040142fd23ff90b2485914447018d40bfc86da434a836780b428b3e445782b9c08d087f2437f237fd0ddc06f1037683838102e8916093906350bfd076a080510348200a1bc01c1c08174245049c86ff838581d3c08d7446b224f90bf085f9425a012b42544349c6cbc16a83f44327c5afc1bb8376c15051ffc8529031404e18200a1bc01c1c049c424ea122811ec205e0a828ffe450384f98254222dc40bc18d82764150514ec0a87050b050e82a0a3ff90a0813a60bc207d507f701fe40a8490010cf50401437801c840e4808174286023d828a41a400d221a02

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18778 22873 == neg 20 ||| neg 39 ||| neg 45 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 39 ||| neg 45 ||| pos 84 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18778 22873 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 39 ||| neg 45 ||| pos 84 ||| pos 103)) (b20 : f 20 = true) (b39 : f 39 = true) (b45 : f 45 = true) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 79, 91, 168, 206] := by
    by_contra hno
    have : (neg 20 ||| neg 39 ||| neg 45 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 91/2=45 by decide, show 91%2=1 by decide] at ek; simp [b45] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b39 b45 b84 b103

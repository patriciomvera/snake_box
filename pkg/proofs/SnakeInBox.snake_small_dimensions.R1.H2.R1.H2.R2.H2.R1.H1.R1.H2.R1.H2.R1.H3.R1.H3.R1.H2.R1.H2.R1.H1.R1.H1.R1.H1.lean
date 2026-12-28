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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 13087318147) (leaf 13087334531)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 118482109776547054372307076) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740152582149))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114910844559497))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504530632850))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 18143619768329) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462601)) (.fork (leaf 101715094446217) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 15944730714125)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 22542605918217) (leaf 57728185999369)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59926403915789))))) (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 103915460010125) (leaf 130303739076749)))))) (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810447) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 131403519221927) (.fork (leaf 105015105904783) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 130572843752768134553338000)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460773) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 65424633258007)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 132384387839312852956790934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 67624059232283)))))) (.fork (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 136617030286625992909299906)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166948361) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107132035269))))) (.fork (.fork (.fork (leaf 128107132035209) (leaf 128107668906121)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 61028197556295)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573)))) (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 117112149942421) (leaf 134704470319253))))) (.fork (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 103367511432038939215151174)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)))) (.fork (.fork (leaf 135804653068499) (leaf 122609976631447)) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))))) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007398866557538517150) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338361987240)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 149311710749391465442033838) (leaf 1974385)))) (.fork (.fork (leaf 62129856946257) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8255332443) (leaf 8255266907))) (.fork (leaf 8255135803) (.fork (leaf 17114833147) (leaf 16846315739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4276501) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4276503) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4325665)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4342103) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4325721))))) (.fork (.fork (.fork (leaf 4342105) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4505989))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4505997)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))))) (.fork (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4489649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 4424145))) (.fork (leaf 4489681) (.fork (leaf 4506065) (leaf 4407763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4506093) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4555261) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 9663807499) (.fork (leaf 1138707) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 13422911560) (leaf 745483))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 876555) (.fork (leaf 942091) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 9663832080) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 9664421904))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 9664618512) (.fork (leaf 136349106503696) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 1335315)) (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1597459) (leaf 13422362643)))) (.fork (.fork (leaf 13691412556) (leaf 745491)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10939990040) (.fork (leaf 10201030680) (leaf 112160387203096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 483363)) (.fork (leaf 1597475) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13691543628) (leaf 14228414548)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 876579) (.fork (leaf 1990691) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 98967589650476)) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (leaf 11677491246) (.fork (leaf 112161863598126) (leaf 11677687854)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 11677884462)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (leaf 12214689846)) (.fork (leaf 12214755382) (.fork (leaf 136351656640566) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13690830907) (leaf 14227767355)))) (.fork (.fork (leaf 14362001467) (leaf 1531995)) (.fork (leaf 876603) (.fork (leaf 942139) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 745539)))) (.fork (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1597555))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (leaf 117661971955796)) (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 136353669906516)) (.fork (leaf 14362042454) (.fork (leaf 14362173526) (leaf 14362239062)))) (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 16643981419) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2aa9863d821ea6553169b0565829ac18712ca9840e82cca695316bd0bd4492a63c96164a9c54c2bf42ffe0a3b065d82c4c5e530d430b394dca6125a08929394c214411513b298f398aca62d7633298ba5878ec4a513d298f2587daa5a531e4b1a94c28ec4a5317ff0ff18a4a6125a1f129894c79041601212984008798411c20b009b14c5bf4188638c89d14c5ffc4e9208a30f9f488a61002086106b082c0268530c150bff87da43e5a16e10ba482434155608cb054d49f2618020a150b7e82ad4196a1e810581826841b420d8d0b6183014140a17050f1c4bb2615fa165d048687c6c15361e4b04658336c3d760bfd0fc9879ca719316430b854a326182a36490bff483263c96164b05804bd2613321e99067249d26194617fe9da4c34ec3c6233498565828aa4693080105a5821ac6a9320910580495262ffe1f2d0b70881246b12090c9f24c30541a0a17fe9b24c7814160a1ff69d24c336c17f92a4986d687bb264930bfd1124c792c19b53c499dd885aea5893083305fe4d1262f1a0acc9224c5bf4171a0d8315d84c126192a1f129024c30542ffe1f690b7087cb43c613b8992c4832aa571331890bd54ce267b120c3891c4c31cc7b130c6b046587aea6b130c9b12c4c5d2c105539899f4482aea53130cbb18c4c792c2fd521898b1d8fa261a96085a9744c2bcc2ffe1e131f484ea262dc6170a9544c5d2c10d608389144c201c5962167b055e892263f2e0cfc9c44c30047c1216bd1468833f418f60b970fcb821ec2e0e1fbb0b3d82e1c100e17a9047887a042bc20cb10550827227c130c010be4828546a621f051404857842fc21e81043d883c418f6168704544a0262f9235f11b08823f413920d970fcb82eec2cf60c870403822a418d20cb09af8c30042f923cf104548321c150e0bbb0fdd82fec1a0e15fb065882724154208309e78c5f2412d216690658827243ff630f1863d85c1a41e30af306dd821ec17760c7b06cb82adc7ba228d091b8c5bf43d8616c306c54d5c667020dc904c28351410113171850a82bcc190e098705dd825ec1b4e0d970f5b87d5419fa08fd055e8d0c248e31f131c38c783450e31e3b0ba58326a40e30d4b0b65835025f630c391bd8c224c4f63086b1dd8c5d2c3c752bb18bc685b3267633621045448ec62f920a15057985a1c2f4e1797055b8a344115208fd06b4831f43eaa0b0b04054aac619fa3f110b6348ac63e820c789e58c5e9c3ea92cb18be482bcc17f6080705dd859ec190e08b70fcb822a410160c7d047e4acc6107233318b4d82b2c14d53d31867e89144159935318be48285415e63bd1067e823f4157a243104548321c130e0bbb04bd8369c3d6e1f551a18c262c101524318be48285415e60c7d06b48202c3eaa08b713e8c2eec1b4d3bd18be48bb44142933d1863d85e5a47a325d10be44f74611fa0abd1ae8c31f4101525d18ffd85a1c2f2e0ab10454825a411f92ed186cb87e5c10ae0bbb0b3d825ec190e08070433822a415621e690faa4a3462f2e0ab71068ca80419f93f518b7e8595c166e0b031da8c5dcc3d8608f299a8c285414960c010b7e833f41b2e0b970bcb82eec3f760c7b062b8585c166e08f30bb987b0c16061ed506ea87bb268a31ead067e491467e2209e69c28c5f24142a0af306438311c116e32909bc8c28542eca0af1065e85ea42efa3f1105c34b64679220a149ac8c28542eaa2a0105be8c646116e219185dd8365a7d23160b04f14ba461a6e1fbb0b0b49a462dfa0d830421823ca652308a904058f24619121fe505b44d24662021f629248c200414c222a09448c28e416720c389048c216410713f118fdd82e5a5e231fbb0f134dc461776271186dd87a0276230afd067985ffc3f4617e305fe4b4463ffe0d7e9a88c2e7414fd25118b7f8217414fd29118be48285419d20ae904544b8463fc61f129b08c341c2e0e0bbb063d822dc2f2e3c119500823f258231f5305814d04610020adb04ed8352c15961e5b06658b484160137e1860a82bf42ffe17610f888ab846cc20bfd066d8792c2f960d6b051d828c4126216950b8a87c4c2ef231009570c305415fa17ff0f8d8326c3c96174b066d820ac3c760bfd049882d8c2d2a089293b0c5ffc3fc60cd106164cd8613920dc90b448b5863de21e809ab0c5ffc3fc60cd10b89830b442c30a3b1f30c792c17352e61981085ffa6cc317610b1a8243274c30801061a8ee8416021775169087fb4103a1f1b044d824243c960d4b0f9d8216c450209329dd0c2004182a0afd0bff85d84121a089b064d8352c2e96085b0415878ec3f5a086d0f818210411261695049848a862ec20b009e50c336c15b609db0f258352c15961f1b0fcd8796c199627209b90c792c2cb5272184008b48416020a35043682e0412192d21840085dd4103a17c10f064a486133617131090c352c2c753e2186168b88615a20b009b10c2eec190d262185fe8e886160209db05658332a444317ff0b1682ab42d5a08bf051f87f5460430d63062648086180217c904c088b0477020c7b043d85c1c3d0209c906e482a843e1216b105fd8201c1776167b0643822dc3f2e08a915008cb063d520cfc9160c2bf42ffe162d055685ab4117e0a3f0ff1820d46a821e9b04cd8792c1a960cdb0b1d82ff416462d4186b185c4a6a830c01057e85ffc149a0c4d0b888358c17fa0adb06a585e6c185a17cd0fa8879d411620a7f05fd87fec50830bbb063d836ec2e0e2f818f4085a241391278186b182ff277030ab715008960267030c01043d85c1c3d020a8904e4496063ff616870bcb8c6063d6216b10be4823f419fa096906d4822a255031e4b0f4d4ca06155a08be9140c7e4c3f593c8185dd836ea59030c150bff8329411460c389440c300410f6170704e483724151227018b7887a0276030c150bff8781419f12301845487b443d012d0185b1826e26a030c150b72878542d0a0b849880c30542ffe0905065c4b806187a0d5f0bbf833fc54030a15180082bca44030c01043d8309c124e1e8104c285bc41289300184258312c1015) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe3175a496d6197a08a89cdac792c3e3529b58bff8e1c4112521b58aee87ad42d192eb5857e85ffc16260a3b0f1d8792c2e96164b069582e6c19b60cab04358326c2d7616730f3985e4c566a1f431fea4acd6182a0afd101a87bf410660a7f162a85ffc746a0a3f0f0685834165a0bd51b7c822fa746b08010bff85b742f9a0a2d0f1682b44117e336505808f25416912035857e8ff565ad20bfc97eac5ffc650a24250bf18b75257ab08330b3987fb47bab3721065d4b75610022b5505ac8db5412420c211f6a487562cf61f969f6acd99417360a2c9b6ac2004182a20d50b3989ce4197609bb0b108792c15961f6b0b558cba43df120d5857e87d0c6cca1ecb056882c8276ab16bd11444ad56100217ff122a858b43e260a3b0b1d878ec3c960d4b0ba58592c1a56173b065585aec160216730f398cd9472d12c558f8787da474092455857e8a794782a24951d32859cc3ce61f430461820cc2f260a7f1b32820042ffe164b0b3582e6c16020a390bb1822fc2ffe17cd0496828fc2dba3c9514f482d22792b167104b88c114177d249584008305415fa17ff1bf282be411861673065d82aec2d7609bb0f258352c2e960acb0b2582dac18761e3b0b5582c043e26174905a4878b42e2a164104208d242782b08010fb5823ac3c960d4b0f9582cec1976094b1dd282d226fcb0c15057e824542e920aab0b558232c15960c6b04dd8c9a42ce529e5860a85ffc7aca08bf0bb18839414722d25048a85b9468ca17090419859cc19761e4b0b2d823d43fd920e58b35879ac3c960d4b065d82cac2ce633658419830cc2e113d65857e87e34574a3a650b398230c10660c330b84834ac6ccb1e4b0bd5820e274cb0cbb0f5d8792c1196166b06358a24268cb0801069582cac3c960d4b0f9582cec1976094b0fa48ee96794a1e7295d2c2004182a2d250b0a824542dca2ca50b39879cc10661709069582cac3c960d4b0f9582cec12961f491e52ca5a416012ca58400832ec157609bb0f258352c1596164b05b5830ec2d560b010fb187d242c82084118804b4964c4a1673065d8792c1a561f6b0b2d8336c15f220691fac4989615fa08c30419830cc15f21709067585d2c2e552425840082bf417fa0cdb056d8276c3c960d4b056587cac2f561f9b059d832ec11d61e5b045d8332c2ce61e73156282c0452d20c39058c825044f512ac59ea28cda4598a0ad11c624b31610020d2104ac8b2a2718b17ff0ff187be2618b0c01045b82adc17760c7b05fd821ec3d6233458bc887a02468b1f3d12224f516182a09150b7288da42e913945867e8a5166322080a98a2c21f4115121458be48285415e615e50ef2822a41016098704bd87ada788b0bbb045b4b11642420b6a9a22c3084160124458aee822d4460928458b858202a608b08b50f9e890127f0b0801057e85ffc19aa0ad5046f85ab42c1e1fe3066887c4c42c2082c9cc2c7a141849298586dd821ec17760c7b06cb82adc782126858ba5821ac18712a8586a5822ea650b0afd0f818320c67121e729a42c22442ffe172d17308c2161262208584cd8352c3f952f05864385a1c17760c7b050b8205c5491230594828a44451a20c7b040b8785c4c092905864385a1c17760c7b050b8205c4c0b0dad04f64e8162ffe1fe30668834b43c620c2d1a02cf9842f95240585f68d264142e3621148848016126237f904494bfe615960d3a9bfcccd241a7527f98fff835fc2d5a0a3e99fcc5ffc165a0d6316fcc5ffc121a25f994388224a73f317ff0596824345cc2089b177cc352c133536f985e48285419e617ff0fff830f417e61faf06af835fc16fe177f067f828a42de609f319ac87ba42fc620b91a1c8c26246f31e4b051d4f5e617920cf304328299415f139798b048207252f308010f20829043e923b8904984d9e615fa17ff05418220c3ce63c4904494f1e610020bc9060a833cc2ffe342912a48243410d216110f8d8226c19360a9b0f258352c2e9608cb050d8372c10561e1b0f1d82aac3d7609310f898224c3e92167306548222c10820991045c87a5410ca0ac5047c87b9241731f7505ac89ce47ad22338939cc59cc15860cbb0f2582f6a46730833053f8d4a43c961f6b1d1c859c4765217930bd682efc3e7a0add1a4c4e8e610020c150fa482d24122a0c210f7c4d0e610022bd905808592c3c961f2b068d832ec3e6a1e730bd68c36257b308010bff8790461b21f2b0455832ac2d561e4b06a585d2c1596166b0575857ac2e761e3b04dd828e4162616730f3985ce41866168510b44c3661692375918344fd663fda0d590b844dd66186608330b848b4a41a55335984008305415fa0bfd066d87b6c13b61e4b046582b2c3e5609eb059d832ec3dd60ccb0b39879cc7f320b010f2087d241692171510b4833142d093f9984008280445d137998fc9879cc73121fac95ccc20746e421f1a91ccc300451a20c7b043d87a042f221eb105fd8201c1776167b045b87e5c41a13a998bdd87eec3c0d329985dd87eec19ce09e71a244d26651a20bed063d8785a5133087b0f404c26610020c15057e87bf440321e41052082504146a22190fa487cac115616ab0f258352c15960aeb1134857ac2e7609bb0b0a8d40412a61e72910cc3054122a171511348792c1ad6083b1a488e2a240330801057e82c042c961e4b068d832ec3e6a16730461859cc3ce617ad1f748a7a6155608cb0635820e27dd30c150fa48245444d22a691574c792c2f5532e9848a85d2245d30afd05fe8336c15b61e4b06a587cac1a360cbb045d87cd42ce61e730bd682d2466d30a0911b4c582416653d699994832aa5ad31683061c4d5a619b61e4b0f954e5a61692296984b8879c412a5216984008790412820a3505c28254a74d30a21057c4a9a615fa32698461820e244d30afd0fb58336c17fa3b11057c8230c60d32b290b39481a615fa0bfd1d888330c15f127a984368254a77531e4b0b354aea611521f5513e88321a7b53178d06664b6a62f920a150442831443d620bfb0bfd82eec3f760c8705c38d2a41151) (ReplayFast.packedGroup 6 0x1f0e9bb1c7eac4ec70d4b05b54ed8e17920c15067985ffc147a093d051782bbc117e08a5057085d8c10721e4d1b31cbbe43f5526638f2585f2c12612a63860085bf415460dc319d187a041b7617bb05dd87eec1a0e1e070b93820942c4a0a4506e487e22674717ff0f09857c42f52165106c887ab273470c010b7e82bcc10f609070f938205c162e1657144087a04135a0b030af882a8c1b8609c30b1287e24193a1fbd0405822dc17760d870ef38cc8e2f520d9114c14f48e2dfa0af3045982acc7247080b058182adc18f616569f11cfd442ee60c7b045985acc132e17971111c59f42ef93c238b7e85ff4180608d31fe185dcc11663e5d16e14ff0e18020937069b82eec3f760dbb0f1387a042be23cfc96e1c30042dfa0af3047989a443f062cc30f40857c43e8a1627049382eec18f608b705db8a11259870af306dd821ec17760c7b04db82adc50893f438600824dc1a6e0bbb0fdd836ec170e238291a1c30042f920af30bff8784c2d7a0da90f5e825f410161ee311b8825e43ee616991b88824da448708b305598f9746085344385dd82c9c7a5a16b304124c10e180216fd174182c0c18f609570bc3825ec3cf623838f408f60e2be20a510bd44d60e197a097d1cc1c26b4193929838bff8784c2f5216510f564ba0e180216fd057985ffc3c26087b0bbd8241c3e4e0817058b8595c166e3f510f4082c0c2ea60cd30af882acc135a1f7306e182a8c104a1625062287e241b820c9d0b2887ef43d5a080b1e228779a74070c010be485bf460060819050c8db34563a17ed062489cb260073a9d04ef8dff27ffb384d14684bff62e460bfc9bfec30042f920af31fae85fcc116639dd0b9e85af41b520cbd0f548b3f411a6177316e6834dc17761fbb06dd8789c3d023cfd84cc87d1259fb0c01050a85bf415e617ff0f098b77418f61dfb046387b1c2f8e1fc70bd385e5c3dae1f55047e87b8c2c0a1fbd0f4585f4457ba2cbd17de837241a0e0b07044382eec3f76097b06dd82c9c16f60a670f9b87a046bda177297dec3004142a16fd1d5e85c14127209790b4c87a041b7617bb05dd87eec126e1e070b9387dcc3f1226bd86e185892757b17ff0f09878e4190a08d905024b2f618020c15050a85bf42ffe0b03062b8295c12ae0bbb0fdd825ec1af60d07049b8781c168e17270f3d837242ee61e810fc485894184a0c450b6c837042e0a0bd5051787c3c15de3fdd045f490f6182a17ff050782dbc2cbe3fdd8fb485d8c19220ae118428253257bb17ff1eee834b41a1d3ddd8f1685ffa5bbb16fd0b2b8bfb4160539dd8b7e8a34419fa0c7b06cb8241c3e4e1657059b8a204177617730fb987edc11a60b0306e188dc42c4a1fbd0fc44fd7615e6285d1f2e8a34419fa259d063d8365c172e08d3059b82eec3f762691045b836dc50893e5d8b7e82bcc3d7a080b045b82adc17760c7b0b13824dc2cae0b0304698eab250bb17c90b7e82bcc2ffa0ab312ce85af41b521ebd065e87aa410162fed1acec31ec156d259d85798a34419fa0c7b06cb8fd4417761753134ec22dc10153a9d86008277c5c5a322d129682acc513a3c1d1a8e8a342513b0a15067883724461a0d070f8282eec721a29f4958ec2f3c19e20dc914968bc44160d351d863d821ec3d0215f106c885ea41b0e0b8705dd87eec13f60c870bfd82e9c75d93c1d8be485af41b521ebd065e87aa465da2fed063d8fbb25fdb0c010b7e821ec2ef61f270b3382cdc7ea21e811af6c7dcc1b860aa3041287ed4188a0dc09f76c77ec3ff616870bd38ebb61962284d04184cbb618020a150bee87b743cfa3dad05dd835ec17f60c67049b832c43d621fb50f828f5b41b8226ad0f404f5b62dfa0af311368202c196e0ab70fdd831ec3c0e1727143687e24188a162506e182dca44db3fad05b98311450da0c7b0efd820c250db09070f9387e2418493fad8b7e8370c46e20c77063d8241c3e4e1f890b124f6b62dfa0af30b0382c9c116e1fb70fc48589410161fc306c54dab61166080a9356cd9342f753aad860085f242dfa0af30f5e87aa43e8a09990fc187a0416e6087b0459831ec156e080a9396cf4b41776162706cb8cb0452593d2d8b0382c9c3f121fc49296c5bf4645a0b029496c30042dfa1fe9050c825125c5b0a150b2b8dd3418f61f051dc04c8b6180216fd04698b73417760dbb1c8687a042be209990fa28789c1a4e1fbb0b3d834dc3ef608f30bc1837025b9b17c90b7e8589c1b2e0937067e823cc3d521f830fa24db36180217c90b7e87fa410320a190bd785acc104a0b270f9382eec18f61627146887aa41289374d8be48315c14ae165705dd87eec18f60bfb0afd8a3441b522ef494a6c5dcc2f8a0b4490a6c5f2411520a871b26c7eec2bf608309d26c232c15552a4d86ba82c02649b0c130bfc489363d16167c9e26c5d443d612c4d842882b32689b3b810b468e13618f61f669426c28543e0a340d0b584fe361b4e1fa7043382eec2cf6097b06438201c10ae318096c6c5f24142a0b2906e885ac4100e2cb10b3d89c325d1b0a1505798321c130e0bbb04bd8369c1b2e1eb70faa823f416ca288d8fde8202a611b0af3047987dcc3c16370d85458202a4e1b1fa705b287d52561b174b0b5d859ca461b0dc918788ee025a1b0c150bff894363f1616fe9c86c30042f920dbb06438f8363d020d9104544d836180217bb0f1387a0415820cc104a24f0363f260bfc9606c7af41015340d8be4828541ba209e50454835943ea93ff5862d85d2c1b3537f58be48285415e60d3d059e8577c133e0b1f05be87a9467a2288094faca20418f61dfb0ffd8bbd610620cb09b7ac341c17760b269d7acd84413912af584008e9a42df122f5857e833cc2ffe17a30fd182c4a71eb1f19061c4a3d617920c15067985ffc3ffe0c3d051e858f43c7a093d0fbb823dc169e1faf06af87b7c1afe0b7f0bbf833fc145216f304f98bf545b6a162d0449828ec2c761e3b0f258352c2e960b9b066d8266c2d76167315da8888458a92bb5857e82ff476221f430be64b6d62ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabb1e3dc352c2bd52c7b86008268415420c049c3dc30042f9216b10f58827441ba23e0c9bddc30042d621eb10550833043d0123bb84038875419f92dbb8600827241b921f0913804a6ee1ad231bb8be48285415e60a690ff2827241a0e170705dd831ec116e17971a5dc202c117a177c9c5dc3294182928bb8fc182c0a617709650f1c482ee18020cb7139d82ada6e771e7517ad49cee3f760c7b0523821ec46771e811e9dc7c2417a20b689a9dc2bf4607616730f39820cc3f260bfd066d8276c3c960acb0f8d8332c49223d0a9e1dc5dd43c192c3b8f06858843c61243b860a82c9414661672981dc32ec3d761e4b04658592c19b60a9b12488f82a67b7269111edc5f4c7ea13ddb8487821742e1d35db8be48285447620c7b0b83827242cd20a69047e87d5475b7085704bd8219a65b71fa70b3d8201a79b70a690faa4b36e194a0c150b928227a71b73bb10b894a36e2dfa0b8d13ad8360c16052f5b86068cca41935275b8b7e85a3413860b8c99adcfe6c1801235b8f5d879ca7ab7083f0bce830fa6ab717c906dd821ec17760c7b06838365c2d0e0dc91e95833f274b70a430f714a96e17221eb0992dc372461e228d09e2dc30043fba0dc904e4823f4138208490f8e85a327f370cc10f60831e26f3717c90579821ec530a0c7b0fde85a1c156e28d11606822a27337080106708dcaa63370c150bff87e2c1466369b8b39832ec3c960aeb0bf582a1413893c9b850a829dc110a1e76924dc200415fa08d5066a8237c7e371ee116554bc6e182a0afd067985ffc152616930eff82e7c3f1608a3065285b943f320c7314c489caa7c370a150afb82214171d261b840082f24176217b10fa782b3c5837322b0f624d06e142a0a0f044282dba50370bc9060a833cc2ffe1fa50faf87e2c3d293beb84008318416c20b0091f5c261412893deb860a85ffc1922176317758246453560c390b4a8dec25dd70801060a85ffc76d609310b4a8224c1476236b0f1d4d3ae1a0e1707044382eec18f6097b062b822dc2f2e1f3713c54edae100217cb041588dae3c96174b0b25821ac5095256b8ba182ff272d70b670fb38239c17760c7b0b3d8315c116e17970b9b89e2a64d70ca30506489ae160208d10f184b1ae16c617129a35c5ffc192217630498882143c99206b85fe8feae1906089297d5c200419b609db0f2582b2c2f960ccb049882244160135ab861c83104126139ab8fd185c4a535709190f8889fcc18713eab841c89ec42e2536ab8b7e879ec5a56097b0b5182a8c12ae0b029655c5ffc19461f2d159882832515717c905fb8a4b415521eb09795c2f8c17f9372b84b082c024e570afd067985a4c3d2609c49195c366412893d2b8f54822a25a570dbb043d8a61417760c7b049b82adc611a28d09715c7c3c3e0a1fee9315c200449963c8b1d254c8ae2fd61feb0f258352c2f560adb1e45820e2505708a90fde8b03240572fcb15a54ff2e3c960d5a97e5c200417920c15050a87804120216110f0882bdc2dee0a7706bb8f22c3e0a0adb04bb8352c3f3216e50475833e255970a15054787c14183d3ccb850a8323c3e0a081e9265c200415b61edb04ed8352c11960acb0ff587bac1996344a95a5c200417920c15050a858443c220a7706bb87c1412ee1f990b72820e47602264b9e9485eaa749708390bd58792c2c960aeb0bf58d12e16020a85050487b1250970b01052c820e24097258904354fe2e1a420b0097c5c7d246f173a4d063549e2e2dfa17dd067e823f4611a3d8b855185a8c1605358b846982c0a4b17083d0b78837225317092d0bff4c62e1a5a17fe90c5c5ffc125a0a3e9745c20e46d170801057e831644122328b85fe88a2e71ea0b009e45c2bf42ffe092317fe4922e159609db05fe4a22e12320b009845c28543eaa0da70fd382eec2cf6390d040387ac2661708a5060a48c2e11a20b009e85c2004121a1e0d1f05828d42eea3a209885c220c16860bfc9f05c2bf4121a1e0d061a82dd417f92a0b8bff85d8c192209310b5c89d8c3f95240b8bff87f8c3bdd280b8bc687b3260173a030b168f92413be2bf29bf9c7af4444527f384358962412612bf38be4828542dfa0af30bff8784c784621330b5e836a43d7a0cbd0f54825f446663d2316ee831ec118e1ec70fe385e9c17ce1ed7055b831dc3eaa1ee304058362c4966317306e48341c110e0bbb04bd8315c3e6e397385818a5ce46e21f7298b9c5bf468e60b03062b82eec3eae09370fb985ffc3c2627b30b568268a68e716fd11b885f0c3ee6093705dd87f9c122e35831ed649ece2dfa17ff0f0983214102609f90f5682c0c18ae0a570f2b82eec3f76167b049b8781c2e4e0d17060b87dcc2c4a09ad0586832743f1124b38600828542dfa1705049c88d0c12f20b030b4c8255c3d02097b0f3d48cce180216fd040c82864563a292d06248d10c2c4d2133843783004142a16fd05798eb4c126e0d37059b8fd0c17761fbb063d836ec13f61f4706e38315c116e0b870f1387f1c2f4e17970f4082c0c3eaa177d0af885ea41b220ac10fa285d4c10161e8b0be88eaf275a70c011e098834c19e2288106e4831ec1a0e178705dd8f60c4e2120d3860082bcc2ffe1e131129822b4532617730fb985d4c19a639a3063d85e1c17ce1797055b8f60c2efa080b0f4087ef41b762a6319494894e60a63d2314c985d4c2d5a08f3058688a4a60a70a150bff8784c2ee61f730ba98334c73460c7b0bd382f9c3eaa0885114982c343d5929938b7e85ffc3c260ab31e9182c0c2ea60c5704798ca4e17763b129149c5bf42ffe1e1310898ac4c15663d23058185d4c18ae08f305dd87c3476271f5704d14ac4e2ffe1e130bb987dcc2ea60cd30f868e68c3d5a0c7b05f34844e2ffe1e1317418c10c44860c7b0fb982f9c15461eac9e09c30042dfa0af31f1185d4c19a63d230fb98588c73460c7b0bc382f9c2f2e0ab70bbe8202c3f7a2a6305818315c14ae095705dd87eec12f60d070f0385c9c3cf61e810af88ce8c2f520dc90b56822b42e221f890b1285e6476c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5516c68359411522cb1064382a1c17761fbb0b8b8365c178e0cfd047e82a2c3d16177306698aa3a62df0a150b7e82bcc2fe6237705b285d4c739e1f550479827947f5e0cfd0f5e8f8bc7ea209850fc1835127f5f1f9719e3859ec7c5e080714554aebe2f920c150b7e82bcc2ffe1e131fa785fcc46ee39cf18978300c115e09af06d78f8bc3c321e650bb187af419fa0b970fcb87eec2cf616d706db8201c2bc63ac70f5885e4c2e220aa904dc88c342ed60bcf0ba5835c43bd608449897ccf1c4f160a3e9f17c30042f920a150b7e8206418321f0106018780c3d5e2fcf100387d54115209e50643886444c6d2fcf850a82bcc2ffe1e1304ca82c2c19fa0d9705dd8371c1bae324c9ce7c30042dfa17ff0f09822f416a60cfd05cb87e5c678e1fbb0b3d87c04180616fb0b6b836dc100e15e31d638f1327e9f17c9050a82bcc101617e510a787d52669f17c9050a82bcc4cee3b0f040585f943eaa284f10a7cf13c172e1f970fdd859ec194e08070672826a43d613c4f8be4833f411fa0ba9063e8cd5a509f0c010be4828542dfa0af316c68359411522cb1064382a1c5d1a1eb105dd87eec1b5a0afb0b8b8365c178e0cfd047e87a2c591e2a8f85de8e41c10320c190bfc4b23e180216fd0f9e85d443e020cc10b60877b413a60b0313ad828fa761f0c01050a82bcc46ee086f19e3833f42e7a08bd05858871c3c161ebd0faa8321c13ca0bbb04c282bec17f61eb10ba8833042d820ac10ba288c3467ee27f706778875c1add27f7860a85ffc120a3df699fbc588c171a3a289efbc30541a3e1e65167b85ffc3ebe15ff04df827dc3c321e2d0bb18b434520e08930b1c8eea414752cf7860a85ffc3f160bbf0629879cc15760d4b042d8ddde17920cf30f1e828bc1ae20c6c91bbc5f24157a0cfd06cb87e5c1776167b06438201c2d621eb106e889ca24cef0c01050a85bf415e60d391ddb8815c3eca1fe9060c82864642e345706a28582c3c162ab1053c4eede142a0af3040589a5c2fca0bad0faa825946a2d39b78600828542dfa17ff0f0987e5410962a01065b8e09c656f1fbb040c830643c060bc705eb8c932716f0c010be4828542dfa0af31fc68db9c43ae39d71c1b85fcc40ae1f650ff4830643e020c030f0187abc400e1f5504f28e05c4c6f0af3067e823f4157a1e0b053a85dcc689a171d0bd94e0de18020a150b7e82bcc101617e50faa85d9459621eb11203836e410320c0310738975e2fa617729cebc2cbc3ede33c713c54875e2f920c15050a82bcc2ffe34570bb787bbc2bde09ef059787dbc3f160c5319e3833f411fa2357040585f9418fa1f5505d48cd5e764e08a891abc3004182a17ff10e382af43d7a0c87047782eec3c5a0afb05fd87ac42ea216c105c68588c3ce60d0517d34d15e142a26970fb28815c772e1eae902bccf1c480e0cfd05fd8d884438d3b97860085bf42ffe1e130f808300c3c060bd30f5182e3414ea0abd1d44833f47e220db6934bc28542dfa0af30bff8784c10163be70bf287d542eca2cb10b5887ac4480e2a5b04e88314418061e030f57829d43d460bf50f464d45e10de39a6928bc285415e60a4b1fc68db9c642e080b1df385f9441ce082516734c85e2f920a150fb2822f4400e0cfd1c0bc365c172e0bbb0fdd8321c2d8e08a90fc8831e277cf17c9050a82bcc101617e50fde87d5411fa176506cb8b2c4177616b106438c9ea6dcf08b70f5b82eec12f60bfb06cb8261c63012ce785fa8d134116a25670bb985ecc41cf0a15057985f9419160a8b0bfc823f443220dc691b3c285415e609e504598821a4acf17c90bff8784c16a608ed067e8365c172e1f9705dd87eec2cf60c870b6385b5c100e1ee30b5887ac414f20dd104d4822a25f4f0afd0bff832ec2d761e4b0ba58336c3c762da7844987c4c1ac62f2a9cd3ce09c54022ea710d3c28fc2bba0bbe9753c5f24142a0af31dc08fe34624e0c7b0405821ec2fca33c70faa833f411fa0ba9063e8b2c4115224071d93c321c19ca0bbb045348c9e15fa39270f39859cc10a62c489c93c2bf4584e17fe9893cee0418f6087b19e3833f4438e08bd0643833bc17760bfb13434b09e1a461e2305fe4909e688e1e8e9c13c22dc156e1eb705dd831ec12f60bfb043d8261c70f52bc78fdd836da678f0d970fcb82eec2cf60c8704038e1ea738f08b50f9e83332638f0d97067e4871e2f920af30f5e82c2c400e08a89d63c285411ca34869963ce66c2e320c389e63c2c6416012cc78f39889ec3f0924c7840385ac2718f1ea911dd87ac2618f0801057e8592c2cd61f6b066d82ff4193208990580828e455e92d4785e4833cc3ffe08650fe4830a411d2281a9f23c2f2419e60c650b424991e5f160c389d23ce41c2ff622890fdd85af410a2377a9a23c200417920db105d883522608f0c150b8a8592417092f87847e833f44f0f087d14154ee1e2e6a0a4c95c3c8644190d3387860a85ffc1a0a17d896c3c2bcc116e1fb71dfd4e61e480e08071543859ec197a24889743cde6c10fa29849343c9604555224069543c201c5962167b045e89222590f0c3305fe4d21e3d7a170a9243c285415e617a7055b8821e5df61f549f83c309c3e4e1e85041249c1e10161fe50faa4ac1e67620da69983c33cc6df617fe9e83c201417f21fc306094941e5d1a08a89c83c841c180129078bff85d8c740d21078b5887ac413a233449b03c8de43e2526078f6182c0a740f17ff04498b114157122078f9585d22780f1e4b1603c5f2c3c613407843585f62480f0c010b588a96c13a21e809003c285417ca0dd10faa8cb6c2d613bfb86c58202a57f70a1505798341c2e0e0bbb063d8311c116e17a705b487d5418fa2efb8fb28202a6df70a3b065d8224c14161e72997dc28ec112522fb855b8f3ee581a28d0967dc5f24142a0dbb043d82eec18f60da714688bdee17521f549bbdc2e1c2f51277b8be48285415e60ba904728f5ee511a177c96bdc300415e609dd1bcd87a0411e20dc9192d8341c6c221ebd05dd87ef44d39327b86e8822a244f7) (ReplayFast.packedGroup 6 0xd1f2160858e414722021059c8df843e1d7ee184a1858cc8f026b6127b0829fc18f60dc904e485a1c82c16ae1863d821ec6f7572e1850a82bcc2f4e1797055b87d546862177ca670c200419c2090d04a0830e289c30dc920b082722b1c31ef10b7885f4a91c30c010be4822a4109208f10f038c67c3d016f61924890c029ec316fd06838221c1776097b062b87cdcd7016b618b7e836ec3cf60bbb04bd824dc12ae6b80aeb0c7ffcc34255a1063d85a1c2f4e089704cb85e5cd8c20dc904e49b9841afd616184449b28282c30c010be485a24f9416e61860085f24142a0af326d0822b488c21e810f8485a24115252618f5485aa42efa1f552e30c262c2cf96c6184439de8412f60aa30f9b87dca88c317c9050a82bcc1b9209c90f78823c411520a690b3487d542efa4fa1858582ef2ef4316fd06838221c1776097b062b87cdc160616a30fb954e8615fa17ff3a50834cc1a8636070f9d536862f9234eb3bc0556862dfa0dbb0f3d82eec12f6093704ab8f62c3ee551a18b568ee02c3430b3723c082a8c3ee55ea1860a85b943df14ea1860085f24116e0ab70f5b82eec18f6097b0683821ec130e0dc904e49f2863d020c893650c23c411514ca19df5820e2e9430afd067985ffc17fa7721066d8222c6c0d48a18be48321c628a3850b050c350c3e861f13051d9bc863c960b9b0be65dc8615fa0bfd0f198aa1415b57b21840082f24182a0afd067985ffc3ffe0c33051982ff414fe0cdb056d87b6c13b60c3d051e858f43c7a093d0fbb821bc1afe177f067f820a4145216f304ee8792c1a9608cb05658272c2f96162b0bd58346c3e361e9b0fcd820ec14760b3b065d82f2c3fd6171b0bcd87bac199608930f399070416020bc124e08347c150a095305b8821b49b820b350426977043e1e08d10b18828c4122a1fc10be087b12bb830c0113fc967029b830c0138e085f543e1e08bf0556967065d0e270111865270618a64440b8e0c2984a3830d750f0658706bd8217c8a0e0c2004140250c0af60c36ec10f60bbb063d8341c2d0e0dc904e482bc4d5830c89045452b06182a1e65316054b0611220a4cb160c7c44197142c1840083054c982090d06c085e04149a48c0b260c2004182a0a4104a0820d491831f630f32832e2a18308013e2082c641282164113d45bd0610020bc9050a82bf419e617ff0f1285e943d4a0da52fc082ff419b60adb04ed8792c1a960acb04e585eac1a361e9b041d828ec19760bcb0b8d85e6c199608930b7f879cc660e0a3d0b1e824f43eee082905148347c3d3e0c5305199110414020b193e20c5f6459021f991df58e66c2da20af50fe65110610020b01052c85f6410721e191df58e66c3ec616911dc357e062dfe0c330f4f53e062d121e80bbc0c372451a21ea911d851e062dfa1657059b9ae0616061f7305c185dcaa7030b0305dd8315a87031f3d045a833f41b2e0b9705dd87eec19ce09e71ed45e6066f160b48acc0c334c13e2177306e487cdc12f60886a0c0c2eec1a0d7e818b1982872bd030c15069287b129d0333d10bbe5da062e2208b0ab40c22f42e1566818b1a82ff28d034b010f895ea063f260982ad40cbcac2e256a8184ba82ff29503163515265ca064b02230d063d82bc410f6170715438bb7a99032581187882722a9030c01050a85bf41b920d07058385c1c17761fbb063d836ec18ae0b7b065385e9c3d020b030faa8bd241b817b01845283054194a0d2ea580c2bf4121a310b0f0658c06109a1f34a180c2004121a710105208998c19b575018f88824c42f96082b0f2585d2c19b60c9b3880c200415fa17ff0486878346cc20a4105fe824c416860a2b17fc87c4af4030be30f89568062ffe1e133a0085df2e40317c90b7e85ffc3c260c7d04b48921c3c723d06ba00c7cf43d595401840285fe42d4217d0bc00c30042dfa17ff0f0987a0416061e8505d189ffc102a0ad9051249ffe19b217a10efc8288a67ff0c010b7e857b413da164310ff85ea42d820b4d043a487fe142a0af30485835941ba526ff8b2c82ff275ff17c910bf822a4190e098705dd825ec1b2e1eb7067e823f453be0af29fbfc7cf4176a09ec9bbfc5a242cf9277f8b7e8a9fc15e52b7f8be4824dc44fe33b09ebfc5bf415e608f30bb987b0c1b260a8b0bd9485fe1802087b0b83827241b921f0916b04a9fe13260d930bb9489fe2f920b370f9b831ec12f617970443823f42cd209c89fdfc30042f9216fd057988ec418f60a070b8385d1c186e0b3719ed827241b921f090b348222418d20809047e87b041b2e0b9705dd87eec3e8e0dc7045b85b1c10161679049c8ecfc5e7f17730fb982e0c2fa53b3f857985ccc19161ed906024f4fe17920cf3051e858f43c7a0d4f0fd787b7c3e1e0a7f1e5087b843cea2b991f054c8fe2f661772911fc3004198208090f9e83542487f17c9050a82b1c2d8e0bbb0fdd8321c160e0ba704548af7e79b609c899efccb041b9123df8be482aa41b520dc9067e8e77e67a2170694efc22f415da080b054585dca5dbf37bb04e44db7e3dba16b30f4e4eb7e2f920aa91c634cb7e17760bfb1bdd4f37e2f92230d04e485aa46f7628df85798201c5962167b0585892226ebf0dbb064388c0276bf0afd0bff85d8c740e08930b418c9241475255f85e48305415fa0cf30bff87e2c147a163d0f1e87ddc1a9e1edf05bf823fc14fe08bf1e50879d42faa2bd51bcc82ff27f3f2cdb060a4be7e142a20070faa8c22c3f4e09d10b3d8931a7b3f24a91ccd4b67e3c720dc706eb8f41a733f0d971e408cf1a633f1fbb0bdd4867e18020a150b7e82bcc77023f8d1b73831ec10f60c27049387c9c2cce0d670fb38205c3c2e1657046b830dc3c6e0b3719a7887bc1a722c1f0bf98815c3eca1fe9060c87c0418061e030f5787d54642e09e506d7898dc7f5e38b704574b07e18020a150b7e82bcc101617e50faa825942eca3837165885ac43d62240704e885ee41b720819050c8300c3c0625170f57487be180217c9060a828542dfa0af30bff8e75c120a2baf18b78202c2fca)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b19c091e0413924f810bd9544a63d626fc8b094c5b0414e9412986a985a8c11e55e29841182632dc530ce30b85538a6168a294d04c2558a6142a770906e48341c160e170705dd87eec18f61f47062b822dc170e16c70f138585c2dae0db70bd387d54805268299c5d85bfa905317ff0bb18224c8d121e4ca014c7ebc2dfe6dc916885bf261a5a088ea7e4c285415e617e504f28202c130a1e0b05a25af262dfa0af30bff8784c3cf20c7906858e96abb9315f9049c5b726182a17ff21f8858b41a0a1edf0679857cc17920a15067982bcc2ffe4949051e824f43eee0d4f05bf923243d7a0cbd0b5e8202c177e08bf0bf2824e4e3120aef0bb18224c2c761e3b06a585d2c133616bb0626859cc3c6a4d30a464c5ffc2f5272e10b8899d24117e2fa70b39934c46cf2574986b19da22ce9317ff045682ab42e9a0a3f0f8785c2c2f261e73065d85aec3d761e4b0ba58232c2c960cdb0f1d82a6c49226949a3408224a92930bc9067985ffc3f4a0a6505bb8293c16be73890bd49cb842e226f890b2f822b4155a174d04a88297c141e170b05b785e4c3ce60cbb055d85aec3d761e4b06a585d2c1196164b066d82dac3c760a9b124891a043d716f8997d3879cc2f267c890b858587c3e8a16190fdc8a41c16dd7389850a82bcc3d7a16bd04058597c3bca17e517d38327c12721e730b39830cce3123b5f05b75c6262f9216fd0bff8784c3d7a0da93d448e96c18f176898bff8224c2c9a4689977c858eaf51317c9050a82bcc3d7a0da90405879e42fca0938be44c2bf42dfa17ff0bc98314c10a6170b0f2f8258c17da08931b14828ec16061e4b04a18e922fe131e730b398214c9a614f0984de82fb2ee131671067882bc42dfe6d09060a87c941a3d4b0985e4833cc3f4a0c650f2f8587c18a62cc6b684c2f2419e60a3d0f1e82efc1a3e0c530f398e62418d94909861a8de62e2131f7706a782efc3e1e0a7f1a9d828fadc133adf2704c34b42d1d76098be4828542d52176506e4878e41a0e0bbb0fa35c82615e61797055b8d7442ef97c0985799f6c494e248710f0585dcaa8130af3068385c5c1b2e093706e485df4d6e21772a804c5f24142a0af30bbe82ea43d520cbd0f5e87d54a16217d30405836643bca23eaa5f8c3004151209a10ffc8205287e30af3068385c1c6c220bbb063d8262c116e3cfaa2f8c30042f9216fd057983724139208f1067887aa415e21e81067e8a34415120d97063d82eec120e0c37059b91e04190e0dc70f5387dccf36216c3325885fcc102974f18be485e9c10ce0c7b04bd85c1c10ae33dea478c30048ee223b115bf831ec140e170730b883724f66217011d7f820228ee317c90b5482ea464b56b718f0582bb4177973718be4965c418f672e10f54832f41b920b07044387eec12f608370f9b8975ab2e31707061b82cdc1b9267d10bb9585c6180216fd0579821ec2e0e0c37059b91e043d020dc90bb985ff4121658e0a538c5f24142a5471063d85c1c13920a690b3487d5475b6177caa38c5f24142a17a70bcb87d541ad2177ca438c5f24142a243139d8831ec2e0e217f04e4829a43eaa0ba7043387eec12f61f17042b82ef42ef973b1850a82bcc2f4e0ab713835f6c62f920a15059b87cdc18f6097b0bd38221c57bd79b18b7e9c6c42ee617fd0be95c6c62f92478127b0831ec1b921ea939705bac615e6080b045b948c4196d66b18be4824dc166e1f3705dd831ec12f60dbb064385a5c2f2e088706e4827243d5254b1a0b08888ac9630c0106e48272482c248e1339882a843ff150b18be482c1c2e0e1fbb063d85b1c2f2e1e7906d485df2ce630c0104d082122f66317c906e4879142ee6093705dd98cc61b760c8716dd822a2ba630c01329885f229a631fd337a085dfce7a16531864485a2411520c870b4382eec18f60d07043d8962c3d017e318be4827241a0e0bbb064387f9c122e08a904d6821f42d396a31843e85a741ada177ca918c2eec3f760d970f4b8888ab8630c010be48369c174e17a705dd87eec18f60dbb0643820dc2e0e0b3706e4827242ee658e10f4087c2411520cf133e8c2bc42fa547d184e48341c1776082705938e612e7a30bc9050a82bf419e61fff2668830f4147a163d0f1e87ddc10de0d7f17008292c116e0ab70f5b85bfc17760c7b04bd98c441a0e09870f4f94b443fba09dd05ee828fc14fe675105df54b461b925cd104e450b465b760cf10454573462f92616119c05334619fe475105e482bf419e61fff051e858f43c7a1f7706bf87f7413ba0bdd041e828fc14fe0bbf0b7f99d4679422c48a3a8c30f410de4b50ada8c27246dea0a24a5a8c7ffcb422435106bf58d4614262d86a1a8c2f2415fa0cf30bff9f44417fa0cdb056d8276c3c960d4b056585eac3e360a3b05958796c11760ccb044987c4c11167c510b7f98c441666163d0f1e828a4147e2d210684879d410397c51a4c8827241a0e170705dd831ec190e0827059385a5c116e17a70bcb94c44166617ed0be4828542ffe1e9f21c888ec4115208ad0af2822fc184a1f550bb187a1412ca0aeea1c8c5f24142a0af305949664410161de5061287d541aca1e84acc8c2bcc2fe637f2a4c8c3024d1225311059985fb4179217c90679858f43c7a1f770f4f8207411124c9119c0831ec2d0e17a704cb85e5cf22251111bf9822a29923080104c085bc416023f9f0410834841071689186e48341c17760dbb298882ccc3eee0801060082f2419e6163d0f1e87a7c103a0a890f408260419ea0b00a988c5bfcc6230c1505929ec82fa230afd0bff8350c3e861f13051d8792c17365610bc88c2bcc2d0e17a7055b8202ca22317c9050a822243bca08a90b5487d529c231fbd0f7a82672ac230bc90679858f4127a17ccad08c2f2415fa0cf30bff87ffc3f665d61051e858f43c7a093d0fbb835fc2de609f3051f99f8412860d430fa19fb849ec21f1329d08272414760c090f258596c103967e1857e85ffc17fa74a1066d85b6c79421e4b0ba582efc1ad61f1b0f4d820ec1476096b2cc08d0441126) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9431d638f92412c60893051d858ec3c761e4b06a585d2c19b6099b0bad85aec2eba08dd0f6f9d6143be67984bac2c2bf419e60a930b49831caf30b0bc9057e833cc147a093d0fd7822fc189a1e3505fe57a162dfa362904c682e0c1b063ac6b342c5bfc177e165d051f56a1611c6280ab542c2bcc2d164284b942c30041b4e28410bd350a16142a0af32f82827241a0e170705dd831ec3fce09170bd385e5c3eaa098b0b4e826b45a220cbd0bbe57c16180217c90fff85a243d020dbb30e082eecfa0a0d0706cb87c741b921ea90bbe835fafa0b0c01050a82bcca40a0bbb06838369c13921f550b448262c820a1e80b882c7ffc3f6645f906bf504162f760a7b30e087eec2cf60d17060b8e60acc0b0c01049b87cdc1776097b06dd8221c5f0152058600836ec3fce09170f40826b42d121e9cba02c5bf419666ca93dfc82c0af00b0c570b2b8255c17760c7b04bd8341c2d0e1e7b227057fe6108a6ff984f5857ac3c960d4b0b2587eacdbb17bf986a9985a42ee56bf9850a82bcc2e0e4f61063d85a2c79617df98b7e82bcc2d16098b27b087dcc1386099ca2fcc3004142a16fd0579927642c5a60f90b80823c41b920d07058385c1c110e0bbb0fdd831ec12f609fb0b4b8315c116e0b8706db87fec2f4e0be70bcb87cdc3eaa6b59040587af4bcb217a90bbe82c0c1b2276590b3e583e6142a0af332b49d9e42fe652690b99970c4e6e21f55067885f9413160dc9068382c1c2e0e088705dd87eec18f6097b0fa38209c116e1e470b638789c2dae08370bcb9cb843e6e0939271485af4e3122e8928045d9e6d7b21ebd060a85ffc1a0a5278ad3cc5bf413927ae929c08341aa4f34f6905798250cf5d21faf3358990642f2649190b0585d4cf1720c31283c87b7c9d7277b8a83cc3004196616890fb987a0415465ab9255c5dee619e615f304008300417920c15057e833cc2ffe093d0fbb8353c16fe0bbf051f8347c115a1725261c822fc3d020bc124f4907a43c96164b066d82c0417fa0891049a95d229d730c010bfa92ae4b5721e810b449aae2b57340390be45aae66a220bbea55cc30042ffe1e130f568779c2fce0bbb0b3d836ec2d2e1f970f408ddfc2ef978b9860085f243e1e16ad05569a4e42fda1e890b449ffa43d020dbb05dd8341c2c8e0ac706e482e642ce20aa906bc950e417920cf30bff828f43c7a0bbf045f82bbc2faa17630b368862411256939860085f2498721e812f6c82aa43f220dc9068382c1c2e0e0bbb0fdd831ec3e8e08270b4b822dc3c8e1e27041b85e9c2f2e1e390b3e9402298730dbb291885eeaa8730c150fff8787c11ba1f6f05ad878643cca503986a5857ac1089403986dd821ec17760c7b06838319c3dce0ae706e4831d41552280ab5ecc2bcc10166819055b93fa418f63380beecc2eec3bce1eacb6ecc200477d60b01058c830e2cbb30c150bff958a45a220d053d6c52766142a74f1283487d5411e243f106e457b6618020a890b4482a849fd27de90f5e9a062f5b30c01050a9a9642e0208f106e48341c160e1707044382eec3f760c7b04bd827ec2d2e0c57045b82e1c1b6e1ffb0bd382f9c2f2e1f370faa90fc4d6b25958bbacc2f2419e60a3d049e822fc90520aeeb5acc5f24142a0af30bf9949a42e6617e539709b1841b5216bd22ac820c4116145598bff8784c3d5959598b7e82bcc10161ebd0bd48e434bcb24e590581579661aa626910b8553966b322765986599b184530566598b7e82acc3ee60dc305125a9662f920a150579941a42c5a656929cc85fcca4d217332e189cdc43eaa0cf10ef285f941b920d07058385c1c17761fbb063d87d1c104e1e470b638789c2dae72e1049c826141b5216bd35e488caaa7334f6904a19eba418121faf05e4833cc147a163d0f1e824f43eee0d4f0f6f82dfc11fe0c010be482bcc2ffe7e190bfa9ac642d121e89275087a049fd2080b06dd821ecc3821ebd05dd831ec177e0d070b2382b1c18ce1ee7049b82b9c1b920b99063a990642ce20aa90bc98582c18da280b06bc8316c117e0aef0ba585f542ec60d9b06265ac6614fe5d19055699ac47a7e6419248c82efaba3308bf2a0c85e4c92320bbf0bea944643f5a399b125487e6a92330b5306699a062a2330afd1e5085f548bd17e19851f89fe4115a0aa3335887c3c117e1f730fe982acc19664fe93ff49e7a414fe0d1f05e08307493d2165b0f25907a2a83366b1320cced442df944198f4085df4b033219106dd5a06615e64f29040582bc4116e418106e45ffa6182a09250b928287a9fd30af30678837241a0e0b0705dd87eec104e08b70f13826141016175305a25f7a611620bfb040382eec2cf616970fcb8888a8bd333f905fe5e7a618021e811d4c8212293d30801057e85c6416322620a0f4c2bf42ffe17ab051d830e411263beb06b191ba649160ccabd74c300415e609c9068385c1c110e0bbb063d825ec1b761fe7048b85a5c116e17970f9b87a0410161ebd0bbe859f419665f690bb982d4c13595f698659857d43d394f698b7e82c0ca6520c57052b8595c12ae1ebd05dd87eec18f6097b06838365c3d2e16870f3d83724a96209c8b2b4c5bf42ffa526929948354c3d7a6169335885dcac2d36ca9134885c2c598609b706db82edc17761fbb063d8321c146e0b0729689f2a41b9152698be48285415e617f338d885a2c15161f550bd38219c18f6097b0b838215c1b921ea90bbe541a6180217c9050a85bf415e623df3a788d56c3eaa1e8121f88372413920cf10f5482bc415420a890b448a34419fa0c7b06cb82e5c128e1657061b878dc17761fbb0fa38371c3d4e16c7275485ff48f02168b0bd953aa62dfa0af305818fd44173223db0b05835e42fe61e3925f882f0c8be142a9ada882052f95309c920b085ecad9530c01049b87cdc1776097b06dd828dc110e1e8104e485a24151217b2b054c2a8c3ee60a23049b82eec2ead4f298b7e82bcc10165329045b82adc2ffa0bbb063d87f5c47b55329860082bcc101608b7065b82adc17761fbb063d8341c2c6e) (ReplayFast.packedGroup 6 0xb070b838221c17761fbb063d825ec1b7609fb048b82e1c1b6e1ffb05f385e5c3e6e277b0faa963d43d7a080b3efc85a24d6b158f5860082bcc2efa72e104c597964f7ca4f812d3c57dd62f920a1505798315c14ae780505dd87eec1a0e0da706cb87a5ca4c20dc8b1bac22b4bcea0c57052b8595c12ae0bbb0fdd831ec12f60d0706d385c5c1b2e1e970b43879ec1b926e6104e4579d6142a7bb5068382c1c2e0e1f0704439b18417761fbb063d859ec12f61697045b82e1c14ce17a70bcb8239c3e6e68750faa9e2d411e27fb4b43ac5f24142a0af305d4823946e1a177cbfdac5f2415e61ea90b5485df4e5c20a8b3a0296642f76b17c90b7e83724139208f10f5482bc42d526569058182a8cd36a0bbb063382d9c126e0a752f1487dcad36b0c010579836ec190e169720b087a0413420da13d5a85df42cfa1e8b0545982a2f56b0b970bcb87eec18f60a670fb3829d4131942b5a3b892762f96b0801057e8cb1c73360bfd041c830e43cb23cc6bc5ac3004142a16fd0579826542d16080b209482c0cc8320823055182d4c3c16098d309485ea2f66b1fff0b16934d41afd4b358ba98202ae66b0afd36ec9328477d61e59061c85c6417f94d35a3b89276492a955358be483054142a0af30bff87ffcc6aa09950b5482ea41aca17650472826a4ec120dc9068382c1c2e0e088705dd87eec18f6097b04fd8371c104e0b270ff3822dc170e0a670b0b820dc3ff617970f9b87a1410166dd527ea82414160a16ef0bfb85ab48ee14fd58bff87ffcf7aa162d23b8944a2f7ab1fff06bf91dc4115a16ad250a54f562f460863040f8d584191d5dd5865687ac2dbab55d513bd8b442ebab54010600557563ffe0dad2cea835faf3ab178304795675615e647710bbe858b415161e8b216a98b54daaa1edf060a87ebc16fe08ff0b7f828fc177e0d1f0f928957c155a7108b16acbcfc2df942d58b7e827b42bda406505ea8590c3ee64f6106e185fe4104a5b551f249c356deaa0a7ea86ac2fbc153e160f0fcc9ffa449356f55851f87fbc3e1e1e9f0f3a87e64ffd23f1aadaac3004155a08b1043a85c0410616355b2ec9c414a8aa695516885b556caaa097f061f859741b7d6555acaa87cfc173a0c7eacaac21747ab56955b72a9c95292ab0a150bff858b4e9e21f5521f89b8241b916e558578832f41b920d070b8382eec18f616970bcb96644e5c172558b7f829fc2f3a0bbea12ac36342d1a1783053a5b1562bfe167f0bce87efaa8ab0a150fff85fb4f00a7fa535f285a243d124695374a87d541afe0af328ca823c41b920b070b8387eec18f60b870b0b85e5cb32a6d950f5e832f41016168b214a5b656180217a90bbe85b04113a0d1d04f690a52b32b0af33e0a9ef942d16080aa8cac2bccd50a64a5040587af497496e958bd39ca1418f608f10b83837228d2b1de705f382eec18f60dbb064385c1c82c20dc8a14acb5ec2d5a08ad0b169d45415e617ff0f098202cc94a1ebd0478837241a0e0b070b8387c1c17761fbb063d859ec104e0b870b6b820dc1b6e17970473826142f52177d05288d8343e3a5e850af182f4c2e1575158be48285415e617f30bf29aa14519208f106e48341c160e170705dd87eec18f61f470b6385b5ce5c2093906d49af2494296a15978d8307a942b77590577822fc19221f0ea10acfe1417dd7c158579920542fe66a850478837242e0e0c7b16889cb84197a6684a40ac2bcc3ffe080b3252823c41b920b070b8387eec18f60b8705f3835fcf7cb43f10f5e8cc8ad7cb0a15057985ffc3c2609c9068382c1c2e0e1f0705dd87eec18f6167b04fd8351c3e8e0dc7041382c9c3d4e1fe7048b8375c170e1e2705338585c106e0db70bd382f9c2f2e08e70faa8b44487e246653c728202cc94a1ebd047885ea42ca20d91307287ab2f1cb0af30bf98262ce5c2169d065e826b2c1cb0c010b7e82bcc101664a50f5e85c0411e217d10bd485b0414a20ac10f1c9e5943d3a5e8504c6826b416060bed06e185b0c3da61ff90f4290aa2f2cb16fd0bff8784c2dea0b0306099d994102a16d9051287a142da61f44bb32c285413ca1ed90ffc51996180216fd057985ffc3c261fd30b458202c3d7a177d048e85c74e0ca08f10bd4859441b2216c10f5682634bd0a2606b832d81942fea57a4b032d9a1480cb0af119ff5fe96116e4ea105dd85a24ef4b0d0704e455e963d7a5ea525d282724160e2bc731d252e9618021689044e91062c74b0c010b7e8341c160e1f0721f882eec3f76167b0456836ec14ce08e70f4087bd4bd0a0b03053a87b0c13195ea58fff82eb415e2175d06e48236c160e1707056587eec18f609bb0b0b85e5c2efa091d0b7f857b42f261ed31fcf831cac94b0c0105799251413920d07058385c1c3e0e0bbb0fdd831ec2cf60dbb047d87d1c1b8e0827059387a9c19ce09170b4b85d5c1bae08b705c38789c14ce09e70b0b820dc1b6e1ffb05f385e5c11ce0cd70f408202cdc4a0cf30f6f85bfc2be67424b712c2bf419e617ff0fff85e8c3f4609ff21f89bf142c5a17f50f7a8344ca40a1e3b05d685d2c2eb6175cba12c7ebc2dfa1fff34629bf143c7e165d0bdf82bc41b7a5cc50581857d414fa099cb7e2c30042dfa17ff0f0987af487e2177d26e285ea415e252050afa87a84160608b11b1496a143d594dc5860085f242dfa17ff0f0982aa4998a1e392d62948142bea1ea105d082c0c18261ff9040a96d443d0a16d30b858290c3e895ac599ff87874b98a78010f6982fb42e1608cd043a573166c520ad305f6533162ffe1e1304a887e443d5944c58bff82f8c12ea17ccb462c2f2415fa16fd067985ffc3ffe17f50f7a94814175a0af106de85d742f520d5b05ad85c443c960d4b066d8266c147a093d06bf88f7cbd0a08ad0b1682c0c117e1e4d04a189e02d28b16b5058152516180217c9057987ffc2d121e812750836ec10f661c1040582eec18f60d0705b38365c3fae09b706e4833c43d520d7f0b7e833cc2ffe1fff0bbe8a3443e3a162d334285fd4115a3f9f2f4282c0c17a6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72bd8be485bf415e617ff0f09934f42cd20a6906349ecf49bba177d06cb82e5c17761fbb06dd87d1c1b8e0dd706538b6ec3c720bf90672820143f8617f306095ecf6142a16fd057985ffc3c261f5524388369c2fe60bbb0fa38b67a9a7b0c010be4828542dfa0af30bff8784c11520c87054385a1c3d0e098705dd87eec18f6167b04bd8301c2c8e162706d385c5c1b2e15fb0f0382f1c134e1e9705eb8309c198e1eb70f1c9df743eaa09e50bf2947b41092080b0bbe85c0415424bf10f058d5c4182617fd06cc5df76142a0af304ca998b4ebaa224d0bbe5af76182a0a150bff8a324f15a1faf2a0e8265495ba60cca6eed0874cc5a2dbb1e4085c5a8bbb0af304f89077442fe7add063d82c2c154e0ce4a0eec5f2411520c87054382eec3f7608a706cb87a5cd4397add8be4859a49d02217ea56ec5f24142a09650fb29ee743de27d5d326e822a442fe0c7b390459376180216fd064385a1c3d0e0bbb063d859ec15f61647056382d9c142e0ad70feb821ec102e0cc70f40836b412720da12f66826343dda0b8306e95f576180217c90579825f419da525d04548321c150e168704c382eec3f760c7b04bd82d9c17ae1637043b821ec67021eb70f408202c1b426f9d04c68362c46e20bb2a92ec30042dfa08890f84885fc3d020c7b06dd85eec2fae0c77124382eec3f760b670b1b9be741b160bb3041188dc413196f9d8b7e85ffc3c260a1311b885f0c13197b9d860085f242dfa17ff0f0999a74cc5a17170f8b8225c192e0bbb0fdd831ec2cf60c870fa38799c2ece0a070f7d8271c13ae08a9049c82024447e1f090f6082704fe39669d860085f242dfa17ff0f099dc742cd21f09390485df418f60d9705cb821ec1ace1f6705dd87eec3d021f470b6385b5c19821ec104e0824e4fe3b16790f7185ff41b06482cbb8ec30042f9216fd057985ffc3c2608a937588321c150e16870f4382eec3f760c7b0b3d8301c158e0d97056b8781c168e172706138331c1012177d0f42824e42e020cc10f6082a2c10921679041287b8c2ffa16d8b50ec2bcc13e20ce50bf9822f44445421d857982c2ccc5a0ce5054b825ec2d4d541d8be482854487e73ed0faa8369c174e17a705dd87eec18f60c870fa385bec2dae08a92968824e494e264ad0b9e9fd349d5a6cccb9f6c5f2414d208a9064382a1c3d0e0bbb0fdd859ec15f60d97056b87a5c198e093928f6923342ef951edae3082bcac3db17c9068382c1c2e0e1f0705dd87eec18f6167b06dd827ec190e0c4706a387d1c1b8e082705938799c3fce0917062b8375c146e08b70fdb82dec2df616c70f138329c2c2e1f1705ab85b5c106e17a70bcb8239c11527b6d0fd79f6b2f6db0c01050a82bcc1912087d0bbe95eb4c95a08bd18dd8202c91427c6d1e9d87a043de21eb537369520416a2096506dc979b4ecda626d3518579b6136647d0b736c8dc42dea098cbb36c5bf415e60b032a4087a641b7208790f2182c34133a626d8f6c8322c2ff17c6d860085bf412721fd10b80938443dea0d510f59826cc153a0b0304c2835b416da096d04c687e0c1b0617450b3c83392af5b0a150579826b4fc62662d05de82a743eaa17f30b7a90eb62bca0db2bed6c28541b5a672d3a56966b4ab5b0be5390087d54cc5a177cacd6c2bcc127278ad3156921c494e2173d068598b34ca5a4ead860a82bf419e617ff0431857fc191e0abf0f7787e2c19224828b156c2bf419e6662d0bbe85ef4a7aa652cba56d82b4f15a70acb256d21c4117a4a70bc56c30542ffe0bdf0fc590852e15b0cf30ef9994b2c15b0a15057982f94e4023d3b0faa85df41616692cb396c3054142a0af30bff82414160a28c90bfb82f94e4023d3b124387d542efa17f33496998b2ca5b0a153d6682654c25a16feb496c3004142a1e810f78970b2c25b0c15050a85ffc3f16462d33169c8243eca4a14b316d3e8415e5462d86008285415e65bcd33e68202c18fa702d1e9d87a04b85b1eb50ef69e0b41ba609650b2282d441b81782d8b7e85ff41706482d85fa82632e05b0bc9067985ffc2c7a093d0ff787c3c9f9b27610ff195f366c0e0b9ab3e6c2bcc12160b0b0af656f36180209f10f7887a143d021f09250a83004142a17ff0f0987d94490e2bfb3904831f417a21ea10b50833b4131a1fc511b882eccc6a15ecd8bff8784c3d6a16b506a887b8c17321678bd66c5f24142a1f550af2835a463766cccb166c3004d7920a79056083542d99b0c150bff85bfc14fe1e9f045f9c9543f162fa7121d52336182a17ff3fa6983362dfe1f8b250a5fd36d792335b06a85bd362f920c150bff82ca4aa6a178b0fc583254152a7b35168885bfc856a63752fba82dfc1a9e0a3f05e4824a419e67c0d2986837241a0e0b070b838221c17761fbb063d825ec13f61f4706e38209c164e1fe7045b8791c3c4e0a670b0b85b5c106e0db70ffd85e9c17ce17970f9b836b4ee1a1793364687a142be6704ca426cf0ec1601704d8be4828542dfa0af32cc6832f413da0b530fa985df417aa72e1040582c0c132a09a93b049a1d43d161f7306e185fe4104a5b55386a5d636100249e90422830e417021770acc6c2f2419e60a3d0b1e878f43f5e1edf068f829fc177e6ab91e5090a342c961e4b0f8d87e6c7a161fad0f7085f5465021f0ea146ce66cf96a33311f055b23618020a15057985ffc3c260d650ba98234c3eaa72e1040585af412fa4fc935ac87b8c1272170128045dc362dfa0af3320c85dcc1606687513489afe4758e080aa986c5f242dfa1671047882bc42d52656905818250c17920afd0679828f42c7a1e3d049e87ebc3dbe08ff053f82efcd5723ca105fe830d410da1f9b062d8792c2e96164b0b2d8366c74c222210f875f0362f9216fd05799fe94dd2a61f50b38823c419e21ea9057885aa415526569330282c0c196664190fb99cdc42f26160b04e185fcca40a5a7905dd941e42c8e0ac7055682e641af25df585e4833cc2ffe0a3d0f1e824f415de0bbf045f85d8c2faa166d1ffa83132c3eb0a150579837241a0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd71392982f2419e6163d0f1e821bc13be177f067f828fc3d3e0c1d28d087f4c14660c7b30d085bfae4a70bc9050a833cc2c7a1e3d068f87a7c183a0ba5051985bfac8a7080105e48285415fa09b106d882ec42f621fb10b3b8363c2c9e1f4f1213857dc109e1f2b045582aac3c960d4b046585fac2cb60cdb042d831accd261fa104f08793c2d5a4e930bc787c14733e08fd067e85ef42e7a6193860e831b410da1633054182ff29d270c150b7287e64bd016693857e8991c1072165905fe92a4e2d061e83053654a4e100216610fb082c02f92716fd057982acc1166749385818354c10156493ac49820bc14ba0dbeac49c5e7412ba0c2ea449c25c416017093860a87da444521748a049c228c2dfd7f1385799f024177a17f30f059d84aae2717c9050a8adfc47620c7b043d8281c2e0e1e3706e48272475fe5be3060085f2415e648f13309832245b7608890b348202411fa0cc105cb87eec194e56130bf98242cec2764190bd95584e7f7e0ce4b309c5f2415e608a9064382a1c17761fbb06cb87a5c11fa089d0545859f2d82760c338f1858b447620c7b043d85c1c1b9209c933f185f24142a17ff04ca829a487c608a90f9685cb462e21fdeb3f1c5f24142a4be32df1c7d546bb62b06a5f1cf37c2ffe298b06968243a87c717c9050a85ffc132a0a6904548321c62e20bbb05fd8deec121e0b2d06875c78ec3c616fea8f1ca6ec2f9161e3860a85ffc3f167423237187ebc147e0a7f042e9458a8dc70c010be482bccf00a7fa530e09c58c1a0e170705dd831ec190e0c47048b87edc17ce179711d8822a41912087d18dd85df416d208bd37b18202abec72a890f1d5bd8ef6c65a010f68834c43d021ef139b15ed8e2dfa1eb306c585f0c133973638b7e82c0c2f6a5480a1b1c2cfc10ba1e7eaeb1c24fc10ba167ea6b1c321c2d0e0bbb063d8341c1b9209f10f788ce04143d716399b083002a2c70bc9060a85ffcb24638bb068287b7c1a520bc90be48285419e60a3d0b1e878f4127a1f7706a782dfc147e4ba32fd1822a4ff4664ad04b28347cfe120cbb0f5d8792c1196164b066d831acf9697fa38f9e9ba8abf470c01064385a1c17760c7b0683821ec1b9209c904f89828a974717c905779c68cff861f3d0f879ba8c3dc208a9064382eec1a0e0dc904f88347c3c3233893f845c68e942a08bf25919ca0283471eab048d8b51abd4751ed0faa5ba8e142a0af310bf929c4f5ba0c7b04ca82724118e17c70bcb85f5ce4120d07058385df412160bbb0fdd821f4e4021fe70b0b829fc1b5a1fef0f7682f546e7560a3868f87bc418127f090f408ce04197616890f4f8792c14fe165b05198307296470c150bff824142ec62fa70449859cc2c764d3106a58266c44416523850a9c82416ca4a70ac91c305415fa0cf30efe82a4c2d2616f7056782cfc10e60cbb0f5d8792c1196164b063582a6c194a0801060a85ffc1a0a4ce11ccd820e416020d210f065d08e19e60d4f0af98e2ec3f5e55c336aa87b7c14fe57c33fe182dfce2117fc3855688ec49902230d11449ab82af870bc9057e833cc147e0a3d0b1e878f43eee0b7f05df822fc794217d51bcc9370e17fa0b7515ea5570e180217c9336182eec1a0e0dc904e4859c419121689045485a1c18f6087b0f4085bc4cd0a6d08b361c5f24190e0c470454830042dfa0c89043e82724fc620d0705dd8799c3fce0917051b826b4153a0823246187a843be948c3850a82da45b2243acb061c2f242fea162929a157d0e2f9216ad28d088c3499020c7b043d85c1c6f763cdf05fd8d76c676153438679857ccfa854343ad4193e02fa870c010be482854990623b1063d821ec140e09070b838599c1ace1f670b2b8372413920c092cc19da0c451237bb2d418ce043d0208090f8485a241b420aa106c2822a42d1a0a870f438c5c43f76167b04ca82f1c198e27c91f2487ebcc706738320218e2ecff054043a70485ffaff070c150bff87e2c1a5a170f05878303c3fee0a330bce85b943f32369ab9c1c5ffc1a5a0a0eb1c1c5bfc71766d831205951f2db070c15053f87a7ce4aa1fef0b7287e6463355983860085f243de2217f0f40822a41b420c870b4682eec19da31c6bb41d6a0cad070c010b7e87a041b424254ad41c30042e0209c113ad85a3417ea0c890f4490584570e3c5aa641c30042f92162d045685ab4c3da0dc904e4859c418125c0306449fe942d121e8904548321c2d0e0bbb063d82b1c2e2e0d97043d87a043de20cc10f6085bc47f3e3e49210185bfc182a17ff0fc587b7c3f5e0b7f050a85ffc177e08bf250a8347c3d3e2fa70fb28314c1af20c7304b1830cc11260a3b0b1d8792c1a960cdb04cd9e61284070af305de8f5eab8070c1535ee9e6f4fdfa53fd2dfe8f9245a1a5003065283054124a179ea801c5bfcdffa5ffd0fd79b332bffb65fd056f5bff62cfe22f506cf9b1543c760a3315865eff6c66217c8adfec5f24142a088904f28aea2a7fb0a1504b2830542ffe3f9f0b7f87e2cabf975fd97d39fc22abfb72553684597f610020afd066a85b542dbe0a9f0bce828cc48763dd5050e5fbf6180217c9050a82bcc13e21ef12dbe859a414d208890f84831a4c95a217f105d87a042cca1f65063d85eec3cf6080b0be3831dc3f76097b05a38255c7f3e3e49393e85bf4aefa1de3040982c0c2e064fbcabbec5bf4180a0d8b061187b62b6fb0c010be4828542dfa0af304548321c150e168704c382eec3f760c7b04bd8369c1b2e0bc70f4b821ec2cae1eb70f40996f43eaa2c7b0b3287d943bc63f9f04058204c16061703393e8f9249f79727d840082bf42bd21de90bf487cbc670e0b851e3d87eaaa8fb0bc9060a833cc2ffe0865063287d7c12be0c9f0fc5828cc3e260dc518c4828ea9f7b1edf0b7f82f24182a0afd067985ffc3f161f13051d8792c17360cdb05bf82ff42c7a093d053f956f611ea17ccb2dec2854d57a0af2bcdec5f24142a0af3395e91774c95a08a9064382a1c130e0bbb0fdd825ec1b4e0d970f4b87adc3eaa6abd8bf2947b46975) (ReplayFast.packedGroup 6 0xccb041c830e41126466b058082464d4d61f62a335c200414420d210fe65a9ae10020941062082932a4d7086b1c7a88d2284d7446b0bff5f1ae142a17ff044287c1415de1fef34d5911ae16c60d1917d8561ae142a17ff0f708e66c3e1e164b0665822143e0a1e4b056582bbc3fde0a3b04ed8224c3e260b631d8852eae12ea44c50f068e6d4173543ab84008336c13b61e4b056585eac3e360ccb041c9e6ae3c1a4ce11fc55a6ae15fa17ff1d8882ff43e260c592fb15faae898a0bfcaf55c7dccdd574cab047953aae3ee644ab047955aae4ec22161129451aae2ffe1763064887932d5571707059b827243ee60c090fe983072f95717ff0bb183132d9570af13425532ae2dfa0af30f99832cce92544ab8b7e82bcc3ea60b53058185ccc101550ab8400831343c9a0a410b4857cae2efa087d0fde822a41016277b05a98ea22f65716fd0b2b82cdc3ee608f306598b042c6570d9d0f6e829fc3cea081d0ff6878241265552b8b049224aca5709710436514ae14761e3b0f2585d2c19b6086b3e5a544ae2eca1f54b095c285415e60cbd067e8365c172e0bbb0fdd822dc1b6e080b047282d4cbcb23f50b915c8bec15e5522b9d6f88c32c45717c90579822a41012098704bd87adc10160b53045e87bb2f0575fcb050a560ae126e1f3705dd825ec1b760c87044391382ff977fa5150057f2eaa960be5124353f2e184e092704c283512cf970afd29499ef2e10724bcb137f5af2e2cd2167ca5e5c2004107238f525d958f2e10020bc505618248416116dcb850a82d94cb9575cb8f258358c65f565cb8b7e82bccf00a7fa52e988202c13921753068382c1c110e0bbb0fdd825ec104e1e270f9b8261411e66419145d83512959744cb06e45cb2e15fa0a3b0f1d8792c2e96164b066d821ac73360bfd0b2c820e2899742d10be45e32e2f92217f0578822a291970a1504f296ff43eaa09c9187885e9abe97538b063d85c1c166e6b8aaba5c57a43bd217d8a3a5c5acc8f017b4b8fb487922b6970af33fd298704e2c6080b0b83822f49d017d4b8629831caba9717070fb399e2a9a9708170f0b9b92aaa9717c9057985a1c2f2e0ab704548b0342ef9714b868382c1c17761fbb0ff38585cdc970dad0ef65392e2e420b68bb25c5f2475ea28d1043e87af411515a4b8be48285411120a8904549bd341aca0b9518055712e16720af8b625c30541292089505a45512e2f92770b05795112ede9a7fc2bc25c2b2c2d36090cb425c22a43e121e80b825c5bf4d6a67f8b34a282e32ff170c0113ad9ad4c3d6a0d8d2bc5c27d43d01678bad458372413920af12cc15ae2e1b920af11d7f5ce2ed6a608f2a9c5c5f2415e616870bcb82adc51a208fd045e832f4ce15658bad459e62a8b173721060e5e62e2f9234eb1cb59122c1b9209c9063d85a1c2f2e28d1047e87aa42cd208a8ab45c5bd43dea0b0304da87a02b517748b06005aa2e2f920b670fb382eec18f60c870bcb8a34411fa16bd18a25d22e17c208110f405922e18f6448b8b2b82cdcdea5588b8be482bcc18ae165705dd831ec1b2e1687055b8a34411fa770b8b5e82af4ce1735d1045451c2e2ffe0d1905b18260ad61732df064352c2e10020bc9060a8285415fa70b30b4a824542e2a0b7f2d39826c41b620bb10bd887ec42cee0d8f0b278233c2d9e15f70427965cc3f4209e10f2785ab493e6580b063d85e5ca34208fd0f8285ef42f1e4e930ff58306c1a960acb056d8256c17fa1633060e5602e15fa1f670b2b82cdce7e60bfd0b2c87b142fd60c1b0f2582b2c1976095b121d9fa04139e167535a983632e7e70a15066d82b6c3c960d4b04f5832ec3fd6243b2f408273c13b26f53182382e943f1d49f38b7e85c0ca9e625812879831ec19b60adb0fb38595c166e1e4b06a582c0c3f360cbb0ff589d6c48760dc505ea8273c3fa60a6d35a985e4c1ae554f3850a87c147c36178f068c87e649d262b8919c3543ce15fa16fd12c0831ec3ece1657059b82c0c4eb60bd531b987b142fd61e4b0bd587e6cf4e63386b1b9c28543f32178f1ccf833f42e7a4a731bcc87e3c139e0ba537a9565ce15fa261b05a4859643e5608ab05558792c1a9608cb066d8216c18d60bfd2549830e2f4e716830536569ce179209292a39529cef8e60a5305f5879b415960a5abe39c2bf42cb209d905fe8294c1089547385e4834a488e75ab30f4f961ce3c127fb305e4833cc147a163d0f1e9cecaff670801066d8276c3c960acb0f9585eac19960b49041c825c497670a5905805cece10020afd3f598792c2c96165b060e858cc17fa61b30580829641072262b0fd5835c42e320a53281c586ce12e279811c7a5face15fa17ab0fcd820e41872165905fe85a0c3d061facad59c2f2415fa0cf32949829242c92164b04a58332c147a163d0f1e87a7c3c960d4b056587e6c3cb609db30c95c2ce19e664530ef99bccc11ee0b4f2a195bcce10020bc9060a82854e8661e9f0f04944cc2c221e110f148f26c14ee1f0504bb87e642dca0cf90475833ac1a96174b0b758206c680e4e930f0c82a12a2670bc9050a833cca526164b04a587d2c3c960d4b046587cac3fd61eeb06a4835c4b8660c65050793a4c3e0a1deeae19c2854150a4e9317155d0ce40567032aa19c2f24fba61fa104949c0cab0670c011b55920ce3bc25032b819d80cc3d3d50338ff087a02c0670801057e878242e921f2b05558792c1196164b066d831ac10720a590b2c8ca2ae7a7080105e482bf4bba60cf2bee9dc34c9da55dd384328319416ee0c9f0f0485d243e560aab0f258232c2c9617eb066d831ac1b8a5e810b198296465154ed3b56987a7aeda7080106b887d244c8e1f2b058c88322d5a7080105e482bf43c1217490f9582aac3c9608cb0b258336c18d60839052c8596417fa38f5049482c02e1a716610fb0827843e1e0bc9049492d4adea716fd35a99868411e60d8d05c68208c2c860b02b5a9cf62c2df94b53840082c042c96094b0f258352c3e561e5b2ca9878243d3d5553857e859cc3ce608331e065654e1a92))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a87851d878ec3c96174b066d821ac6d164ca0be43d48ecf5d55c87850a835545402230d04e48cb7c116d44878be482bcc2d0e17971488834f4167a0d7cb043d47ec678e390733bd8a37ade0f08010fcc85f64bd421781171051c1eff4a65070b44832243d022d7b04548321c150e0bbb0fdd8341c3c0e09672d4183722ca0f0af304e48ebd41a0e17070fde82eec18f6080b06439d92afc0f0c010b7e82e34ad160d8cbb03ca36c738d5607860085bf44eb609c30f6182ad49f021e9cb903c2bf4eff668073c0385eac3f561e4b06a58336c2bd60bfd0b8c85e12f00f0839052c9b762d00f0afd0bff8592c19961e4b056585eac147609db1035830e2eff73beb06308592c93d21e4b04f585e12d7f71f3d067e8365c17760c573a1d50fee2f920a15062882214bbaa441b38fd557ee2c361e1b0f2585d2c2c960cab043595b6ae3f75efb1144547ee720e3a471d6f88a22fdf71f0510cf57bee16523adf16d453bee13920dc90604859c485f60a7f392a957f451021e9f121d828ccd2b542fba1a183002f9f70c0104e483724711208510bc887a0410120da13dfe85a3417761f4d18e3543ee180209c91c4485a2466895f7b8b5595b6adef716b10f5087a02eef71e4b0b25888a2cef716bd067e51dee18820a21058056dee2f4639aab5bdc31ec96f70ab72abd5cdeefe76523b1500822dc156e0bbb063d82d9c2cae443aaabdca804f7b5657b850a8292ce0f60d5f050a85bf4acf60903068187bdc3d9e1ebf0497822b42dd251baab3dd19ec115a08bea33dc5dfc13be0a15393d85ba4145d727bb1dd821bc11ee647aa13dc5bf42cae0b3730d09ad4c1566358b0479591ee142a42bb2c459ad4cfe766fdb05175c1ee2f920a150579834f4167a0cf70ba7831bc2bbe1f7f057f832fc2c5e08ad0bd2835f41b2e5cbb0bcb58eee180217c9050a82a042d020871063885ca4199e1ecf04a78263c115a17a51a7587b22a37717a513bf824dc166e0bbb063d836ec2f2e5a8b335dc33f42d7a2b7ebd5dc371c178e0bbb0fdd8365c150e0cb7337550aee3f9e7cbb8bd29276ab9770bbb063d836ecb51640baaa5dc5f2415e617f3055e9af2c2ef968bb8b7e82bcc3ea60b531c91582ee1302603aa05dc7d9c89157f3b84569622cf7b6523b063d87d9c8875673bb91d87d228e7716fd057987f9c122e0c57045b826b416064cab0b4e8354c51196d3b8579823cc3ee60b531b86594ee2f920af30fde821f4101608a905a98eb1aa2770db50f76584ee1b76087b0f3d9ad8417760c7b04bd824dc156e095737555e8ee3e7a08b50f765a8ee19fa245104e65c8ee78f608aaa91dc21ec530a0c7b0b4382adca89628d0a61dd90ec1429743b845a8a36c8701643b86d292b2a88770c010b7e82e341b1a0cb5055a95e2c1605603b8f7a87a0280770c1505528357478f16fdbad45822b410f60c7b3ded59f6e2f921687370d5ef6e2d0e1797055b91bac51a173dbb76d83344780e0b9aa1edc5ab4a4565f42aeedc5ffc13c20ca312fc9676aabb70af30bcb82adc697579dba41983002b3b7326b0bff5a76ee45623b0a4edcdaaccb1571db86cb85e5c17760c7b064397b6e2e0e499ab76dc5ffc19a21fe3041655b6ea5260839386d830e2f5b70afd0bff831643fc62d4105fe54b6e2d5a741ab16dc36ec10f61e7b05dd831ec12f60937055b8255cd6a655a10479912ac9956769ab86dc20042e921f490f108590416015f5b857e85ffc2ec60d192d4055d6e1002574b057e51d6e3dbe1faf35ad56d6e63121f2ab5adc2f2419e60a3d0b1e824f41a9e755b24ad9b56e15fa5e5b1ccd5d56e3faa39f917308f67c3d35795b9254828eab2b70a990fec5a56e8b160cbaa4adc2bf4ca361f1b0f2582e6c19b67eaaaf2dc252c19960d4b056585e6c13b67eaaa32dc341c130e499aad2dc2bf417ba09dd05df829fc79424dc2a12dc200415fa164b066d9026a98b72ae90b255d16e12621e31044888c2a88b70afd05ba91ba4e235685b857e85ffc3e360c9b054d8792c2e9608cb066d878ec3d760bfd179487c4a8f37359d15005ee6e197a2a86adcdc2fec3ff60bbb063d8321c2e0e4a1aa1cdc285c2c2e1e1705dd87eec18f60dbb064382c1c174e0b97044b9466a93370bdd250d5c66e788a0bfaa8cdc30042f9209c906e491184d9556e9b845e82d4c17d9769b8be4828542d0e08c70be385e9c112e09970bcb85f5cc9366c9b045482f94e4016c9b8be482854165217652f515926e142a0af33c1585df42fe617e5289582ef2a1370be70f5694e2a81370bfd0fba82c02be37162105805bc6e2f920af30f9e97caaae37080104868783414822a4cad8dd2c6c15f96b1b90949746a9637094b06658352c1596179b04ed9546aba370801048692a043c19751b85cd87f32aa37611b05fe5946e10020afd0486878343faa0835208d5c46e1002212924265846ef43617fea08dc35d4bc357e1bb7a69b04abc37097513105b86ee41208a8a70dc28543f7a17e50f998362a8c371e090ba45e86e17c6097504165a86ee4360a14a50dde32c1b91721b8bd29e62aa4376f4d30615886e2ffe0b63068c8e81ab8370c7b043d9ebaa983717dd3a0dd60cc72d6648b12c05106e18020a150bb287d9447a22cb1063d9dfaac0370c01055b8e09c18f61fe10ef08a262efd7087b055887ac42e425032bdf5c28546a6216bd067e8365c172e1f97042b82eec3f76167b04bd87d1c2d8e08070433831e415625dc90faa527ae15fa17ff37758224c5bf21e3b0f4189a12ddd70afd04418320c6552090cb375c33f48dd7544b047e5ebae180215e136755abae1aea08d10fe65cbae19a61f3d04f88cd441b6a2404ae75ca93410016ceb8bf087a0299d70afd051d9edac649164eba33582c0289d71e810ba087b22b1d70dc33475c334c7e0d48eb85e482bf419e617ff051e824f43eee0d4f047f85bccdad60bfd3d009edae10020a3b0f1d8792c2e96164b0435820e418721e5914455b5ae100217ff066d82b6c13b61e4b06a582b2c2f561e9b041d828ec2f36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65230faa992b4fb6248710af287f94a56e6dcb06839fc4c17760a36af5bc20043e561f1b0fa482434cf0e3128a35bc33cc3be61fff3e5b835fa956f17ff04899712aa56f17c904e49bd34f28d7cb7850a87ba4e96e0aad2f9b5d2deae6e5f36aa5bc5f241892083d37a693204461a3b812b89831ec14d2087b3585822a2be6f17ff0fbb822fc165a6b5aab9bc30042f921f8d29ab87894a46e0a810b40821c418e20a710b9487ca4199e1ecf060a8285415e60ca50452824941b9e098f06278292c107a1ec9068385c1c110e0bbb063d825ec164e08b7146887cdcccb20abd1b5693d82a46f0d5f0bbf83054142a16fd05799ff5c12060d030ff987bdcc06e0a4b381b82294125d7037841e9b05c4efd6037860a8329417fd7fd7860a82854a3ae0b5505258212c18965bd7065285f7ab7af0c010be482bcc93ae080b055b831ec10f675d7048883444ae8d75d7860a9a75cf6020c153d758329412dd69d784379815a93af0c15065287bfaa3af17c9060a82bcc99ae0d3d059e833dc18de15df0fbe8365c17760dbb396b822942c5d72d7860a9ebac2e4a0ca5049287bfc107a37f4a66bddd5c182a172506528249411ee09df043785bfcc1ae083d3e435835e10de16ff0f4f8347c107a6b7b14405dd5e66160a2eababc5f241b2e1f9705dd859ec190e08072d23822a2a6af0bc90494823dc169e4d56aeabc28542f4a1ec8a6abc30542ffe0d05061e9315a8aaf3f7f0f405e55e15fa17ff24f582ff417c6097512385855e180208510b5e833f43f2e71a70b3d82304100e1e810b9082ac2b4af1773046c9a3aa94af16fd0fde87ccc193a1f7304e191e02b8af083913258f5e298af0a1521cb82e2c16aa0a4b23cb87e841abe086f17008277cc0af17c9045b87adc618a0bbb04bd82fec130e4046b3cbc2bc42f51479786a785bfc15fa17ff049691d9c875649eb05fe50e5e17920c15067985ffc147a163d0f1e824f41a9e086f06af8277c2efe0cff04149ea5c8dce0a2f041e82f742dfe0bbf0fc592424125a5a5abd4bc5ffca476092d318b87e84182a0a15057e85ffc19c2399b0b258252c19961e4b06a582b2c13960d6b051d85e6c13b61e91226282ff48e2e08852c3582bbc3e2a0d19168051c5e2ffe608737f387fbc18a21fe3163582bbac62f0c15050a82bf4975643ab05fe927acddd61695250b87fbc3e0a60873d75828bcec2e164b0f2585eac3e360c390f4182432ec2f5d1b054d85a6c11960acb2d0bc2aac14d656daa50bc5ffc3fc638db29355885e182a17ff0b7f87e2c51e96c17849b82cdc17760c7b06dd85e5cf5d666baac0bca7a42e916817841c830e441220c593c335805e3c1a5d1b35405ff9e4d222e891fa85bf9e3d623b5532235df9e2e760952abf3c2fc4176a0beca3f3c365c3f2e0bbb0b3d8201cd74d73e78fbb9d11c117d63e784008336c13b61e4b056585eac19963548aaf3c200419761ebb20f38792c11960b01066d831ac15366a46a0f3c2bf419761ebb0f258232c19b60c6b3ba382ff28dcf0bc9060a833cc2ffe70670fd28319416ee0a4f065787e7c16be175f0f798297ce2ce1f5f0fc582bf42ffe092d04f092d9c3c96164b066d91d9c17fa5d1b1b3c82a6cd24e2df8a3b3c2bf43dfa0975342d8783296cf08010bff827ac3e360a3b059d832ec121a1e0d33c387c4c3ce6367910b483734179a5b1b05805c59e2ffe1edd04af824b43cea09e1060a82bf42ffe1e0d0f8d8326c1536169b0f2585d2c11960acb0b258336c3c760aab053595b6c107216950f89927ac4ad57867840082bf412320d1913105c19e3f5e0b7f20335819ef2b61712a033c2f24125267a6afd3c30543cca1e19061c8dd8c197167a78679857cc884e48a7051f5ae9e2d621eb10bc882144c74f0c011baf85f22fb4f08e50bd45769e180217c90bc8823042e8254a738d387df410fa1fbd30d3822a2e34f0d97194c82e5ac34f0a15057992a9c17760ce7045b85e3410160acd04728579c2f52167b0fc352a9e142a0af306c387b9cdf0e17a90b73823942cf616b704055529e190e1e8705dd859ec3dce16e71a245229e17920c15067985ffc2c7a093d06a787b7c2de609f30b7f87e2ca24e74473e9382efc2ffe092d25d58bb24186a3358be93c2bf42ffe0add053f824b43cea1e0d14da82a6cd0b66927846587c0c46b57127947a87fbaa24f0afd0bff884a42c960ccb0f2582b2c14760b3b065d8276c2ce61e733e13829fcaaa6232704a987c0c6e517c27857e85ffc15ba0bbf0fc982ff41a862928a213c2f243f661ddd0f6e858a417920cf3051e858f43c7a093d0f6f827cc147e0bbf053f97b1cdb8e212904a58352c2f361e5b045d85ffc125a44c531955b71e2ffe51c72663820043e36089b0f258352c2c96085b3a6382c02a38f16090bba85d249e8e081caf63d931c8d8e16090bba82074ef0e165aa363c20042ffe5cc70f258592c160274c7042d8352c11364cc6ae63c5ffc3e364cc784968f42ae98f0971051a821b2c98f16490524884a42c96094b0f258352c3f361e5b043687fd410395f47850a8279410494f479b9087caaee8f1e59041c55d1e142a0b5515009c66c15615b479ccf8274419fa7b9b0b5854d1efc8e39c6b1a3c7cf419fa0d970bcb82eec18f60dbb062b87d9cf3b6743abca3c29a4115159478f5182a32d28f0c010b7e85ffc3c260cb7195b9806afc8f09e72f23cfc4419f96e478aee9ef6ca4760c7b3ced9191e3ece6bfabd23d84ac11515a478428832c2d48f0801057e8e3d41872083905fe825041986160cb623c79c416322646ba23c5ffc165a475ab223c5f2419fa239906cb87e5c1776167b06438201c808f16b10f5887b444e516f878b5e85e34589977878f2587c6ccf0f17ff049694702f70f17c9057987b745f0d4b878f408f20419f55387857e85ffc670e165905fe8358c3c6a7a80bac3c5bc419e27bfd05dd8319c16ce5682b4c3cefacf00d4987ae4390f6ae30f0a1505aa83154f9f54187857e8592c19961e4b056585eac13b60c39041c85c644dfd) (ReplayFast.packedGroup 6 0x4b5fbaaf8347cdade0bbf29c587d4c16a60c7b28af98682eabf0a15046985d4ca2be61a1063d9a57eb0de17051d0287fbaa2bf16fd05798f48c3d3e6033053f832cc3e663922ab2fc5bf4b1164b7b35a9831ece6f60d67059b9868411e65c6f0f4f980cc14fe0cb33d9582c0c177e08d336b78347ab0bf0afd39f390eac121a1e0d25bd8a5e418f64d9f0b81830d43d063f5105df830e44c8e0cd30bd5821ac1a3e1e4b0ba59b6bc2c96082b330f85d229b3f0afd05fe9096c19863664a2cfc30542ffe16ff0fc582a9415c20afd18c59b27c117e4faf0f39859cce53e6a9f0b418d9e41872366317305aa7e15fa6d6b05fe5ca7e15fa17ff06a18230cbec61f12ae4fd7cdc147d6c9f8fc682bf49f5e71ef0f39859cc2f26409f051f927ac121a1e0d0fa18cd62813f0afd258f82eb4608a1671132387d242d0608ab36b58352cdb5e77e6a58fc2bf42ffe0bbf0fc99b5acc1420bfcae8fc2f24182a0cf30bff87e9410ca0c6505328293c10be0b5f0baf8283c2f9e0b050fb49a87c3ebe1f8b0552957ec3d29661f8400824c43c6208411a225a87e182a0afd0bff90bbc14be1f2d0b709d11c2cbe588b25bd831ec166e08a521d593bbce3de090d0f068a5e4f7de1fd304b9917bc7ea20c9f0b8182ff41986322b04e25efbe15fa177323c085e4c12860bfd0f41830d418721e5f0fd58334c1a96161f0af585e128bdf09730b598fd4412be1703222d5c7be3e360a9b0b4d8792c11960acb0b259685a9ddf16fd047987dcc3fa6566f0559822cc160668bb04698797cdade161ea177c3054114a0ae139c1995bc18f616870bcb82adc51a24b7b2c379ee1c2e7a165f04af9ddbcfedf0cdb17d58792c2c122206bbb7c285415fa636f0ef785c1416de243d150587a0c99d65f5ab1b7c5ffcbaee1fe33d6d9715adadf0d710fa487cac44926daeb2b7c595c166e61a135a9823cc3fa617932b37909ec156608b30b0f9a2ec3cbe0d7135db559be2dfa0c9f39e992edc12be0a093d95832cc3cbe0b033b698234c2c3d5c6f860085bf4156616b305818590c151a0ca105fa561be2f4e17971468823f42f920a1505799a76c4762098b17bd53ebe19761ebb04dd8792c11960acb0b25831acbef54baf852097c6ae75f0a1504f2858943eaa27d10593576be96f62bdcb6d7c7cac15561e4b04658592c18d67334bcd7c30c49f6e086f06a7823fc13be0c15050a85ffcb91e1e250f2a828fc2d5a578f05bf9ef3c1a0a44af051785e9418220da50b7f946841a3e0c7b043d87d9cdf1e428f045f512be182a0a150624974bc2dfe658f04d2824542e2a472f043d8ba1c18f60a7f29c592c2c177d472fbced9468418f61f670b2b9ad4ce0967e0705df951cc14fd5d2f850a85ffc3f664a2f0f4f85a941a3e562f3ced946846dce0c7b06b387d9cdf1e08bf0f168be9c3ce60c533be7558be10f62e87063d94e2c177e0d712afe528be182a08c53c179e76c8d1e087b1743824542e2a0c7b053f911cc885f538b05df5e0be2ffe51a11b73831ec10f60d670fb39be3c117e1e2d17d39533cef9f0bbf2e2799f3e3fde47cfaebb8b842f79f0bc9067987e9410ca634f064f83054142a0afd0bff83414ae9e51a11b73831ec10f60d670fb38595cdf1e165f0f168be9c959e0c490bd28369483461f5f0b0f8232c3ce61673042987b6c590d4acf8be79e33cb89e1e5f2a6787d7cd6a6738f3f03951cc12bd54cf8f39859cc186658cebc67d893c2ffd58cf857e87e4c17fa0cdb04ed8792c159617ab066594a4cff6616c5041c55d3ef3b60c11043d8ba1c2f9e0c7b04af92c2ca7161e5eb1a7c3054142a17ff04d287a942d4a1f5f0be78587c1a0a414f3ced821ec18f6538b0f2f835c49611414f8bff946846dce0c7b043d8359c3ece6f8f0b2f878b45f4e1e7306298797cb89e624f8ef78902cbaee1f12ae27c300415e6399f2da3833f411fa1e81045e87ad4436a080b13ad87ef417e9604fbde582bf2809f0a150b4f87a943f9d6f8f86009bf9ce8ee6446abc7c305419e617ff0fc582a542d2a1df332c75ce3ea3420c7b043d87d9c2cae6b5338259f81c3cbe70b304af5963e142a16ff0bd282694145e1e9f23479468418f6087b0fb38595cd6a6704b3f0382efce1660a7ea347c7e84f3b660331743829fa951f0839061c829642cb249e8a147c5ffc3c5a75fcae47c30542ffe58770682828542ffe450f05bf828fc4ff252db1cb59276c961e1f050442828bc89161fef0577975dc18f64b7b3fdb822fab61f1f3d2ed35ac3e1966613aa587c5ab4b065730f851d878ec3c96174b066d821ac5d156d0f8f4485acc8fa259813f185943e84d64ceaa287c28fc10020bc9060a8285419e617ff0b56828f42c7a1e3d049e82fcc16fe16ff0fc59203c145e0c11290d87c14110a72770ff782bbc117e1fe30bb1878b490520b130548828ec3c96164b05cd8f882901f5f770fc69622ca476634725bd9e76c177e0c7b39bd90fec124e1f67040b82c5c15de09ad31fb931dc3fdd63f78be48285415fa16fd0bff9885cbaee1fe3294987d843e260b130b258252c19960b630f258352c159617ab068d87e6c197608eb04ed82cd43ce616732aa982ff410da1793062987f4c14fe0943062c830cc2ce20d1f05818ce1c3d3e1f83255b965dc3e8a0ae5043e831541aca2506afbbc5ffc117e67772ebb878b45c216777850a87fbc3e0a4b773ced931da96ef0a15043d831ecd3b623b10bf28b3eabaef0a3b0f1d8792c2e96164b066d821aca5262e8aacbbc5bf411fa169d064e8365c172e0b8906c48270c1a1a0bbb0fdd8e43416060ce704f389122b4ef538b063d821ecba957277a91d98d1c96f60c7b050385c1c3ece7186a63bdfbec142974778b5e87d342f22228937bd85a32b0ef0c150452832942dfe27f905179276c147d7fb78ff185d8c3c5a1712a7dbc5fd411fe46b6abdbc2ab496f567b78b7e85acc8e9626bd3d955aedece761f84a5dbc5d24b6b60dc4a9dbc2ab4a4766086a1dbc5accb4ae474aaedbc2ab418a26fe6a6dbc285412ca))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4f041492ead37820c950b4a90ead1702bb810f258592d8502333132ff66f0610020c15057e93ffcad56f5c14a0082ff4f2ae1f1b0b4d82254124a1e4b056592ffc1b560a6b050087c651b8317590fec7d706182a0cdb21d58792c112a8cc0d2e0cf925c6821fa105bf87c3c182ab4c10f1282254192a0d4f70e083294147ebf410b7f787062fea744727ffa33043c960bc9060a833cc194a1725051e878f4105216f32e4f85bfc1a3e72eb05dfbab04121a1e0d37b0830d484b5eac1857e85ffc11360c9b06a585d2c3c56085b061d85cec3c7608934e608220c3e061facce60c7d8c3ca6750105b8831b3198317cb0f8daad0369830d4f05e483054142a17ff0414b7d04147e5a8b37ed821ec5d0e08bf063d94e2d7e8216ff366687e2c3d4a4a156820961bc2e0a1feedfa0df2ec1429df41860a9d11c875679570b4aa2e0577021e4b0b25b0a0410d60a6b0ba582b2c1056169b55a076d06182a17ff0fc5a2d035683090d49408783316830afd21d593ffc93d655e75aa078d06142a0cf378a0878943caa17a50f52836943be61f0f060a85ffc4a1a9540daa0c2ff4e53e1672caa0c33cc17e60d4f0b7f87a7c1a3e7f09065d87aec3c9608cb0b25831acd30df14185e48305419e6c5810b1e878f41a9e0b7f041487c3d6c820ca5049285c942dfe60d732c59727b6c830c150bffbc9043f1616950b7f9962cbe960a3f2e4f82efc3dc243ab45c087e35af01f241e620822fc96f60c7b048385c1c1ace1f6706e4a5605d882b581051f7b106d4364efb0b7f73106142a17ff0fc69727c942a6a1b290d85c143fded0411df58592c19961e4b0565828ec13b608930f898358c7621d041d020828ec49525a86d020c5ffc11261f1306b18ec4419b663e70f25822442f9617ab051887de41071d781ddc08792c2c96c2817ec0829ac146a784addc0c272c2f9617ab0f8d824c499c20990c5c0ca6adfb02164b0f2585eac3e360c390f06834649b3dfd818400b0a041602086b053585d2c1596082b0b4d8b0eb6b031ee121d59e55b2b031f3d3c658ae1c19f9c5818be4836ec6ab6298505dd859a4ef49e98186008285413e21f3d0f6487c843d023f7f2bf382d043e8208c106d68274cd4761e891744825944401ce81850a83694b4ee0dc93ac3827232d030c010b7e85ffc3c261ed504ea8200c2c065947066f7aa06142a08890af287f1315030951050a85af42eca17a8c940c200412624baf0f1870a0610020c39041cab2041056174b064d9e6ab59030801049891dec3c61f48186a585d2c18761e3b0fb18224b49030c010f408ce04151208a10fe276206142a17a50f52836943bfe0b9f0f8f829cc19761ebb0f258232c2c96808186359e01bfe038a010f12823fc7c92cf015780cc62c3e1dcf01860a82bf419e617ff558085e8c3f461f4f0647878bc2e26c2010fb4828ec49527efed580c200417920c15050a833cd0a02086506328293c141e17cf0fb4a9404b9fe09a505d28327c2c3e0ae120c39b11c16020a09052c8b06b4a03161b3bbd99bfb0a030d4f4c8087c3b72037f3b0456b240332030a2f060a87da51201c901ac459ad4b12030c150bff82b8542021f8b7d0085bfb42030bc90679828f42c7a093d0b79827cdf40216ff6500822fc5f4e16736b00c5ffce53e6a9f34038358cfdfe0892fd00c2854134a0ba50f4f8347cd88e473ee500d6dfcd93d8a01a8ef858b5e802d201851782b843e1de201857e8b69c2ffdc201860a82bf419e617ff0bd187e8c191e1e2f05829819c4451f401860a85ffc1a0ae400ca00d805c15f9e40185e4858a419e698010af997ffb7003252906688ed2330030c15057e833cc2ffe17a30fd18323c3c5e17130fb4828ec3c96164b04529fbfabfff09df3bab9b7fa9fff17ff0b258332c3c960acb0f8d828ec13b66948a5ffc2004cbfe0b010f8d823441aea1e4b3a8d5b7fe10de55ff0f875d7fed61e55a0aaffd47fc145d65ff857e95c6cba361e0d0498825d4649217caa8ffc30543ed274fea0ffdd16c10017eff8f1d834ec2e960acb0655828ac85fd66ff8b0d8786c12361e4b0ba58232c2c960cab061590bfe2e92661f0fa4573fe17920cf304328a06ae9ff0bc9060a833cc2ffe0a3d0b1e824f42de6657f0b7f87e2cb6fe08bf17d3859cce53e6a9f1b3c99dfe1ac62e6123448224ab6ff0afd0fc6822b4147e5d7f25d5900ec6cf20bfcaebfc336c13b61e4b05658332cbd6d657f857e9c7bcdcfe0a3f21d5824343c1a297926cf87a0cd6364c5b061c5b9fe2f920a150b7e82bcc115a08bf1a358e81415de1fef0b82928fcc3420c7b0b4385e1c118e17c70bd38225c2f2e17d7055b82edc18ee5abf375f82d4c3ea60cd304058347c2fca6c470faa91cfc2eca1e9f045499f6ce4020d6d06c58204c16060c57052b8795c17761fbb0b3d824dc2e4e0d17051387dcc3d0a0b0d06128327418120a7f0ba49fdbcdb5d6ebf857982efcc936769b36b787ef4966a0d1ead5fc28542ee60937069b85cdc17761fbb0b3d8209c164e1fe7048b8315c3c4e0a6704739ad4c9a7e0bbf359f8347c3d0a6c47239f87a7cbe8e09e5061285e6418125816a39fc2004830e3b6b11355acfe2f920a1504b287d5417ca09e50454826143be20b44a69fc30042f920a150b7e82eb4dade09ad324d9da6c1a3e097d043e82594e5c2170b04548338c7e863d83058187bd414ea5f690f9082632947f0a150b7e82bccabbe7b5f063d85e9c156e0bb711b387a7cc0660a7f065987ccc1016782b0fb2825f4123a170b067182c0c18ae1e5705dd859ec2c4e0a17049b8289c11e609850f8687bb4177e6d6f068f82d141a8a16710b0c8991aabbf49df068f9b5bc177e1f5305a99457a93bf08d30ba99457aa3bf0bc9060a833cc2ffe086f2e8f828f42c7a093d06a78277c16fe08ff0b79827cc3e1e0a2f058287da48b3e0ae1246f976bc2e5a1f2d063d822fc147e1f6704529597a91bf0c1504529c7bcb0be0a3f1cb59597c117e346b057792d7cd6be0c7b3dafc595c166e738ab5afda57c1429) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0ef6a8c30042dfa087b0b838599c1ace1f670b2b9ed7cc3420dc904e49ad4d92a21e8106d0826342c860a74e4a8c30042dfa170104e08263410460bf4f0a8d56b41429a1518fd98f92534a18151860a87da44452f420ef28d3f342ffd9e518be483054142a16870bd385e5c156e1f5513bd8599411521e950fd4821f43dca1f0b2aed6694619e61df30bffb9f85df220a8f3ac285ab42d76174b0f1da81443e2608930be482bcc2ffe1fe3060f8ab2c736e53b71ccf9806ca34216bf067e823f418f61763043d8359c3ece09ef2e2789a1c10fe0bfb0bce82eec3cfe0c8713c3681462ffebf910f16bac442d7dbf91850a82d5568c22a00f7c8c28541a9e939106aa82d54540208b7055b87adc17760c7b04bd8341c10f6098755c8858b558c1ab918f87ba6842d5a601b0517b76443fdd9391fd88b0e442d5a1f0ee1c8c7c3dcb220a5d04aea7643bb2347cf0bff676462ffe0bbf053f94e2c5d0e0c7b06b387d9d562267cef2c8c28542ffeb69105d694e2cdc8e0c7b043d85c1c1ace1f675588bda44145e1fef6db087f8cb4ee1f130f52828ec3c761e9f0f2585d2c3ed60cdb0435a9843ed23f3110fe76da46142afa116d48821ec5d0e0c7b3249946843caaee60ed48c3054142a0cf30bff82fcc117e0a2f392a82efc5f4eaf116308879543d4a0da51b7387a7c1a3e7d4b0619aa2443fde1fe30b7287c4c1476163b0f1d8792c1a96174b066d8c31c1bb6086b29c36a2462f920af31ccf833f411fa087d0fde8202c3d7a08a9064382eec17f626870f5885c44eeb1af11850a82d9c3ece08e705dd831ec2cf60c8728d087c1c3caa44e0fd88c58b47bba1f0f045fbac46dc8efa10d588c28543e0a601b2e277cc46142a17ff0fff83124b4eece810f2a9013c123e36e72e2785fbc3fc61f99570885d741466de1154888336c15b609db0f258352c159617ab04758332cde0e0838d488c2bf417fa08f5056182f6c2fb61fdb0f258352c2e9617ab04a5833ad4c21de118b8c8214c47123386d708c356c3eb61e4b04658592c3ed60cdb0635a9846de0e604ee308c30048e0e17c8fd08c3004142a16fd25bd9cdeca476588b063d85dec140e1f67040b82c5cdf1e09ad062a879543e0a72773249ba0441606275b0f618270c156a1e9d0f408262415425757067e82af42d7a1f4d1658832c3d0230c010b7e82bcc17060d830bc187e0c2d1a1ef50f4085e44d4760dc1055e85af459621ff1065893f2c429a087d2cbb823f413662944f3f0c30c507c2162d04568353db7c1bbe1bda583053b7c30bc9067985ffc147a163d049e823fc2de608bf250a834e5b6c23beb719060f8617920cf30bff828f42c7a1e3d049e8353c11fe16f3069682bf42dfa17ff5a709c954177e2e8704ae828bd19c296e11df58592c19961e4b0565828ec13b61f13710082f8c117e0bfd25bd9cdecb1166a8b0b81831ec16060817058b826b4ac0d96e18bffb1b85a64208bee370c3004142a16fd25bd9cdecb1166a8b063d8241c2e0e0d67040b82c5c9df609ad0f5283694ac0e1e9f068f82c0c2e0617835cb0982ec2d198ce1850a83554ff95b4e1860ab7d843ed20ae170708a804116e0ab70b5b82eec18f6167b05b387b9c2cae16e70bc6bd0853cc208bef070d4e2c18f61f670b2b9d0ede84208beefb0c2854145ea36129c5969dc18f61ea506d287d9c2cae1e9f068f9d0ec117ef3615db0cefadb6c3164b06658792c15960a3b04edb8803e6c341873c0385eac3c960cdb66b068d86142a0d551500822dc156e1eb705dd831ec12f6465ae6b0c2854a7165a77063d87a943ece16570f4f9d0ec117e3deb41906e58610020afd20c39e01c160217ab20f38792cfa960cdb1643645863c96174b04658592c10d60c2b2650ab20418719e61845a9d81bdcc3087b23cdb16039cc30a155f5082e2c3f2a0d5505aa8a8041496084b045b82adc3d6e0bbb063d825ec1a0e0b670fab821ec130ea4610b168c62df8c21e0f27dba5a03f8c3086f563087c3c9f6e79db051f6b1862ffe1f0f302bbd1863c5a08beda30c5ffc151e60570f1685afb48c30cf30af98353c17920c15067985ffc147a163d049e821bc13be0b7f0b7985bfdef421f0f27db89fe4147e69473cedbfa843fde0a2f0f02832948f9df7a1860a85ffc160aeda1051f9727c3f1aeba174d0828bc2dc24fff45d07ae86182a1fa10652b6d0317430c150bff82a943ed2403b50d0a33046cf21f1304498792cd0b60cdb25807b686182a8da12d45ad6831b430c1574d0ad686145e0aa50fb4b96869f5e0ae10b39879cdac021793045f822b4813de9a1860a83724ff4a52d124cd930ec2ce255fd059287a7b43430c150552888a4fdfdfea18b569261b7d4379af7f808312411feaf0104ef821bc19e6a5c10ef9a5a867c920bc90679b00841a9e0a3d0b1e878f4127a0829051485bcc3e1e0a3f0456822fc182a0a15057e85ffd56421fa11df5831842c96094b06658792c1a960acb0b1585eac13d61e9b051d82cac3fd6179b0bed8276c8d562761710082bbc3fde1f8b068a87c54192a17050b7f85e94de9a972105fe82f8c2f9a0cc3047a87d0cc7960a7f0f4f82794da1d9721857e87bf45cc21e3505419d634177e0d1f04f8a60841b91ab21860a85ffdea421695044ab4c86942a0d397190e0c8419b675cb36b560c8615fae201051d858ec3c761e4b06a585d2c2c96de20fa90c3054142a0afd0bffbd08468d6ec211d0287e2c192a0aef0ff785bfc2e0a17a5316d96a2cde9ab6210f258592c83fe1fcb04158352c2e96de2184d58266c10d60c39399a9a9ada4420a98db10c2bf42f9617ab0f4d907fc3c620839061c8252c11a20d4b059582eac3cb692210b2c82ff5a4431e83173064886142a0afd0f4f85d641a1209e536878230c183a0a7ef610c336c5f561e4b04688b01be84384210f2585f2c14761e317100823445f5584218b258336c83fe37f97100660862f920d07058385c1c17761fbb063d8321c3e2e17a726db822a380431f0f0f709d11c17920c150679858f4127a) (ReplayFast.packedGroup 6 0xac898be48361c1b2ed888fa44c5f241a0e0b070b8382eec3f760c7b064382e1c2f2ed889e6048c5142ef9e889860085f253e1290890bbe821f5ec1208a8c844c5f24172e17970fdd831ec170e17076604b77c33e130c010be485d0411920af10454821f42efa0d9705cb82eec3f760dbb048b836dc3d020ca10b9082a75181238510fb68ea2366130bc90679858f4127a0a3f0ff7ad9c56361fd098600830542ffec7b16f0485a1d68120c7b0b3885d0413e2087b6738ad9c43d020d1f354f82f04dbb2452b0b8c8214cdff2086b05358224c3e2608450ba582b2c2e2a082b0b4daab443c61de09860085f253412087d045482bc5ec13cc0906c382e1c2f0e0bbb0fdd831ec1b760b070f0bba0243d919a09860085f24142a177d06cb82e5c2f2e0bbb0fdd831ec1b760c4705c385c1d981208a9064482f947a7644eae604c2bc515018c09850a85d952011b40986008321c2d0e0bbb063d8341c142e0d97043d87b242efae8098b44834748aadc809860085f2412a21e51119d822a320131f651c287802618624fb75bf8a77c3001325b50bbe7ffc62f920a15057985fcc117a55db043e822a411ca6796dbf8c30556be2a7f0cbf8c22244b6a09ecd3f8c5dfc1a9e0bc9060a833cc2ffe0a3d0b1e824f410de08290b79828bc2dfe7aeb0fc5821ec18f657b70496be9c4117dddf1b56087b233be3086f341485dfc182a17ff7af8c943575e1b5f1865285bfbabe30d5d235b657c62d0e1797055b9ee1b8be316fd057985ffc3c260817058b8235c166e1f7305c18268c140609c30f4e82674135a1fbd05a9835b47289bef1b0e09c58bbde35e470b0b67bc6114617fef778c30042f920dbb06439a12bede30919068c9079c160196f18600821ec2e0e1e810f7885b23f5e386b105176ebc61a9edaf1f758ab3c335e317ff20c392a3c8a5617ab06358792c119617eb20d187cb43e26dcf16e688214ce40ddcf1857e9ca7c2e8609c4d678c33cc2be6d0f0c678c300410f6170724cd885fc13920dc9064382a1c130e1ef105dd87eec12f61e8106cb82f1c3d2e1eb778d8743c619e60a3f0ef982f2419e617ff051e858f43c7a093d041485bcc145e092d04008285415fa17ff0fffab1c42dfe0a4b0bd2be9c4117ea6715b38ac6c43fdece71354f909ac15de170537a69112c3e1ed171044987c4c190608830f81830e43f56086b0635829ac1a96174b046582b2c10b6082b0fad85a6c141a1e7505e6835d43eba0a310580ac5c61082166ce8b8c285414761e3b22958792c2e960d1f066d821ac12ca604f246587a7b9ce317ff05f195f348989b67184a59a01c1a96179b2262699c63dc2586b222587c3bf4e30afd0bffb6d847336f5315e38828ec2c761e4b06a582e6c19b60dcb04cd913150642278128556f1c62ffe089371008358cdad5ac71850a87ecc10ba6685053fa8d85c0e2db611ccdac6c5ea621fef057785c14fc361ea506d287a7c1a3e4a8f229585eac4492e200f038c22fd5f621f0f055694e2c5d0e8eb1063d85c1db361afb1850a87b85bca21fef63d89f86c2e0ae7b18577909ac91d5c7b1840083054142a17ff0f52836943d3e0d1f25479061c3f56086b0535914ac1a96174b05658224c3e260dcb0af5830ec1056169b5cd882f8c2e3208532135a56c755a21e31051885c541322084104226e6c691d61f62ecd8c285418aa1e55287d837252b026d54f8d8d96f458f5b1b1b987894a3a36317c90b438231c2f8e17a7044b85e5c2faee151045467ac62ea208b0f758c23fd4d6209e1051f63ac615e636e723f39911c11fa0abd144669ac7f5620a3f4358c35742dfdfab185e48285419e60a4b5c9887e9410ca0b5f052f8797418ba1e5f04afa2cc4141ecb310b1682ab4f19e165f6db087c15ea620b6f4058b02c418f617a75858828ec3c76452b0f2585d2c2c3e0cdb043582594c09e1f5504f28327b616317ff044987c4c12c61de37c68702c6166eaf30c058c28542ffe0ba504d28587d2e620c9ed798c5ffcf656eb31064fb53442c3e9731a2958224c3e260d6305f1b734418720839052c927a3d6630a1504f290edb96632e87419862cc6182a17ff0f9687da43d2a161b0f0da4584123583318bff8283d2a62165f0596bd4c416de341b1cc39e33bea6317ff0bb19943c11259531850a87cf4c88e1f050ef7975dc4a51b93190c5ba4c3b26308e32b40664c6110a5db6f498c28fc182a0afd0f2e8317544620b7f0fb4a98c43dfa0bc90679828f42c7a093d0b7987c3cdad669ab3e3587fbca76e08bf226288585c401a63185e48285419e617ff051e858f4127a16f30f879aa7c84d60aef0442976dc117e1fd533bf688c619e68dd10ef982f24142a0afd067985ffdafa20c39041c828f42c7a093d0b7982efc14fedfd104a185d0c2cb20c590f8987a7c3fde0a3b049d9943c13ca474b0f258232c15de0c7b050d8246c2e0a9e50efe8da01cd53e0801057e8320c3d061f191fc59776bafa317ff0bd587eac10d60a6b0f258352c2e960acb066d82c6c10561e3b0b4d8224c3e26a3d10f879f1ad65a1a3d1840082bf440920931556887bf416860a0d0426829043e698dd185e48285415fa0cf30bff87954174a09a5051e858f4127a0b7f0b798347c3d3e418722958224c3e26c2d10bd587eac10d60a6b0f258352c2e960acb0b358336c16d60b1b061d820ac2d36b2d10f87881241262aad10f7e82d0c2fc60a0d0b1c99304c601aad1857eb734411060bcd05066cb462ffe1fe3710087fbca76e08bee168c2bf4107232c70ba19aa7bb9a30afd0bd5821ac3c96174b066d878ec45ea0bfcea68c28542dfa0cd304b28fd443f064fcafc68c5a1c156e0bb7063b994ec9c36782ae468c5fd542a208ff68686c3463ffee0d0e868c33cc3be6df50f068c337411ba0bad0bf69da6c18f6ed50efa8c3054142a17ff06a785bfc1496b901045f878b41a0a0a1541a8b0d443e1e16ad6ec887fbc3e0a601b54489468414fe0c7b0fce821ec1ace1f672e2782efb86a3db6140a860d46145ebf410b1685ab5b7c2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb063d825ec142e1e07040b8261c10920dad70b46dfa615e60d07058385c1c17761fbb063d87f9c116e161729c5836b41016097d05a9857b3e7d317c90b7e82bc43de209f104548321c2d0e098705dd831ec12f60c0706338285c126e08170f5b9b4ec1b5a622b0bc1821d38bd317c90579bc7a411520c8704c382eec12f60d970f5b8d2ebe3d30cbd057885df473be1ec8f0f4c3004970e0a10e0f4c30042f920a15057982d0411824d4b063d85a1c2f0e0ab729c59576c1152080b04be9f69b8dd31f23673061ba6f5d617e10af0836ec2f76087b053d879ec17761fbb063d859ec12f60d0706338285c1b2e1f57049b8291c168e0bc70b9382f5c2c6e08770b438231c156e538b05138305c12ae0b310f98836b551d2274970046a3a62f9216fd0579b5da411928f690581821d4c832e169374d827b4895679e90405825f43ee60a6911b863da62dfa1f533cea877b3aed317c90b7e85ffc3c265d570578822a586d2177d33ed9b4ec1ad27201063e82d4c12721613320c87bb42f069d68e1b4c2854117a097d39d88265416d19d698be4828542ffe1e130bf085784134608750fb9823cc2f660cd30f42b85a4baae0af10576822a42efa0cfd0af2baa0412d21f31040285b63c2d317c90464a5fc382d31f8d0f9e85ffdd8d2162357348328d60d1ae69860085f252cd20911058889d2518d196698bbf830042dfa17ff793487b5413aa0c5f0aefb29a419460cdee534c22b47ffa0a8cf934c5ffc4e92fc694134858fce0f608a30f7f609a728d20a3efe34c5ffc3d5e657b0451825bbd8d31f77061e823dda8d18c698bbb822d4115a3d30ea34c357d50d194698456833f41b2e179705dd831ec1b760c570fb396a2ce875a869d1d4a2ea560d209df7fd46c1a62dfa0af304c982e4c2e7e7a3b0456b7bc3ff539fa904f4b3ea42d5d9fa98437b5ea411becfa984569bf6c51a20c7b232375ea79cc20c15050a85ffd57521e250bd2828fc2dfe6fdb0fc5b234357530a3f0456969db175316fd05798298c2cc60d3f045694d1b475317f50bbfb36a413d20aaf0b37a36a43bee1ee14e94736a63dbef9a8c6d4c2854155a57b74ae4831ecc88e17070f2aa56041b91f9a9867f8277c10dece6140d4b46a5fd52dd2970048f76c2d1dd1a9850a85e943e1e0aad4ae497d2b03531ee15f547faa686c61dfedf54c33cc2be6bca905e483054142a0cf30579858f4127a0d4f05bf820a414fe1e75042e85bfc2f4a9f29068f85c957152d3c941e485c1530520c7b10bfa33c4dd620c8b040991e0379530bc9060a8285419e6163d06a782dfc10520a7f042e85bfc2f4a9f29068f85c95d252b8a9860a82bbdcf621e190f3285a54187229ab0bd587eac8e7e1e4b06a582bac3c5615eb1f2385dc417099f29850a82bcc13e272eb0669a0ca418f6178704cb85e5c156e0bb70bbeacca4cfb6080b06b285ea415160b4d0bb98ba449e11b329850a82d94a97656812eab83534e2958329840b8785c1b5a15ecee94d758c2bfd9d29840082bf41a0215e90ef48580413fa0baf0fec879d43f560a6b06a582b2c1636169b4c94c7cd4b3b5e9298600b39841a9e0a7f042e85bfd07929829063d821ec2e0e0c270f938205c3c2e1e37059b836b5879286290f408334c3e421721045087a15f4521ec8c314d44ec7ea1fa2985e483054142a0cf30579858f4127a0b7f053f8347c3cea17255414b4f2410166eb10b82822dc196e16b705f2baa0417761fbb0b3d882ec3dce0bc70b73890c47afe0bf90b7682ee41b72280acc14c5e1d981267dad414c200418020c15050a82bf42e0e0c270f938205c3c2e0dad61e487a0417821f21045087b2413e21e85068f85c95a79217e50fe287a7c951e41870bd5829ac16021e4b056582e6c19b6169b226299a04b3b5d3c9860a87fbd6612169539ed70f263de23f7ec1e4c28543eca0b531d44826dc176e0bbb063d87f9c3c2e3f5106d6944eb2b930aad3d759606419f9c5c9fa44b5524190e168704c382eec18f6097b067d8365c136e087b0f5b833f42efa162d0556822b42f7a1fbd68648f9242efe0c15050a82bf419e60af30bffaf325f9921dfd064982a4c2d2616f705678777c167e0a8f04059c58c3dc20ca30fb28ea2416a61e256c40b23243bfdfcc98f6fa932379930a15057985ffc155e166f0b579c58c10160ca30f1285e941816a748d264c277c142a0cf338b1878942f4a0cff1d14877cd1191c8c98fc5ab3c311930c150bff894358091d0c98fd0a35247c92177f067f8285419e60af304058302c3eca3a8905a987b4c74523f9f53a4857cc3dbe8b48d3a4c305415fa17ff0537827f4aeb61e6f0fd5821ac3f16f480c5a4c33cc3be61f7706a7828fc17920c15067985ffc147a093d041487c3c2dfe1f8b7e84acc231a930c010440832041421d549d64482eec1b760c470fa38339c122e0c57045b87edc13be0c010be4828542dfa0af343c4930ece2c61e250f2a8365410aa17a50f52833fdff12177d05cb85e5c3f760c7b05c38791c2d8e09e706dbb302411520c8905b485b252de21ed10b3887bc43d420bd11f2482a742eda1f6d1d449a85558920a630f3187ff417320a78d624c30542dfa0af30bffa9e242f1a080b1d1494354f6c616ff058187e2c15c60ccd0b16b81243bee16af393e85cbc3dc217155c007812619e61df36024c7ddd75e296a0ffc4c30042f92087d045482bc5981216c90bc385a241a3a0c7b0f408785c7efda78984569aa2cd7f58789850aa72243caa0d95042a85e941b4a0ac9066485dfc19fe0c010be482bcd1d129989043e87ef41152080b04a8b30242dc617870fc38211c18f6167b04bd8251c3c2e09c70bdb835e4b98a1f4105cc66626180217c9057985df590120b971bc887eec115209e70b0b820dc7a761e8105da85e343d9a0bed0b0582b8c1ba58e898bbf830042f920939454485df4172e1fbb05c385b1d981208a905b485c843d020b41115862a262f920af3043e87ef41152080b04a8b30242dc61e790fc3859ec138d9c89867f85dfdd111) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa378f3bcc2f2415fa0cf30fff85fb43eba0d5b05ad8792c1a960b9b066d8266c147a163d049e88884fd55a379860ab01e4192a0801060082f242f920cf30b1e878f4127a0a7f045f879d550f26f4d21cda69e413920dc90604859c43de209f177788347c1776d679045485a1c18f6087b19c087a043d3e0bc1055092a3c830e0b01045887eac163208350b88881c3acf317c90b3482224a8121e9f0fe992a3c2c3a37210bd5669e62f920d07058385c1c110e0bbb0fdd831ec12f60c870ff38315c116e1fb70b7d87cdc11520dad28f1992b5c8f21ef1777898e9c57f69eb0f23cc5bf415e68f6933e682c0ccfb6080b0b99825f452e5a879850a85ffc3e0a08850ff782bbcd02e1fe3379085eab80f30c156d7885c94124a4d632f6d831ec1a3e1e9f2d25827c4b30209c90459adfa4abb5a7b9840082bf419e617ff0fff85e8c3f4608630fa782afc2e260a3b0b1d878ec3c960d4b0ba58592c1736099b064d85d6c3eba1e750be6820b4141a17bd0fa8820d42efa0b010b9e82b443c9a3ccb3b406e6e6182a17ff48dc87d3c2bfe1f8b0f91b398563730c150652b6bc3237386b913a4b3985fd72eeb97ccc7fae6182a17ff0f12bd7c33d731f8b6d787bae619e6bef10b83831eca71615f30b7fa5ae6182a17ff0fc583295809186b9860a85ffc4e92e009673082b3c3bfe0ca5646462ae6142a1fa176ccbb365a4720b8b0fca859541aaa2a01045b832dc156e0bbb0fdd831ec1a0e0d570fab85c9c10f60c270b2b9ebac4e928a391fcf87a15e472d5390fc687ebc19e60b7f0af98353d0c72080105e48305415fa0cf30bff820a42de61f0f068f87a7c830e4a8f229585eac3f56086b053587c4c11261e4b06a585d2c1596166b066d8372c16d615eb058d830ec1056169b6e9c87bf416c617190f81a56c3ba730afd05fe8ec443ec60b430b1c8786495829928ea9cc33cc3f5e1df30679822fc2be60d4f04008300417920afd0b7e833cc2ffe1e13051e858f4127a16f30b7f87c3c1a3e1e9f20c39e01c8a560c6b053587c4c112608cb05658258c1ac61ebb0b4da70e4d53d863985e4833cc3f4a0865063287d7c2c3e9af1064f628e613e2dfd8f91cc7a257fb2a480e91cee0e44e9288390fc687cf583b2b7d905bf878958bb19c3984a19ca7c16860b0306d1831ccb3b6179305ea820d43c860b010fa082f05c3d1b839bd75b91642f76087b174387ef57f3188398fd7833cc3be60d4f060a85ffc2dfe1f0f0fc583295b7c1bfd98f7887b23bfb30c010b8387b243e421e8970f487d044401b7d98fc687cf51b52c1d913a4ae7642efa0d9705cb85e5c3f2e0bbb0fdd831ec2cf60dbb064387f9c170e16170b6b85c1c2fce0b7f4eec8fe7d8bb19dd9860085f24142a09f174c087b2419121f210454b87a41aca33a2e2ece87641792163d06796e76619e617bd043e87ef5fdb20c7b0b838785d03b209f11fcf877cd43b31faf7e6c707661a72c5c8c0ecf3d641801fed98be482bcc2d0e17870bcb82adc176e7bdb7444822a41016277b0605bffc42e22174d2b4087b4c10020afd13a48fe7d25b2fcd905f487cbcbf4ea748c96cc2bf419e60c630b8f97e9c3dddfcd9860a85ffc2dfe1f8b73d87b366142a0af3052585e9572b21f3d46d4b5d6410fa1fbd786c831ec2d0e1787055b82edd2be2653b040585d35ffe1f0d9860085f2415e617070f0b82cdcf656ac59040587adc12f60987045482bc59eb31ec9068e87c847efee1e8ebacc2bcc2efa0d9705cb85e5c17761fbb063d8321c188e08b70b0b85b5c1b6e0b373d95ba224ffce8359040587ccd1f318359860085f24142a16fd05a995a047ea2177343148eb1c132a1783058e822a416d26e9b0b9087bc5c3d1b959860085f24142a16fd0579bc165c8b28c19063d821ec3c2e0b373d95a296554b2080b045e82d4c2efa3f5106cb82e5c2f060bbb0fdd9ba6c190e0c4706db82bc43de241612f2c822a5c3d2099527256a9662ffe1e13784c629662f920af30bff8784c10faac590405822dc3d6e0bbb04bd8779c130e1ead3d236b1662dfa08bd05a98fd442ee61783048e87bb3c8b30af33d75836ec10f62e8705dd831ec2e620d870b4382addffe2080af82cc2bcc2fe61f330fdeb3e64f5d617bb043d8ba1d7f331fbb063d82cc4148e2d917f4c73e67ce328f99860085f24142a16fd058b82cdcf6564a5723c085dcc2d8609c30fb6835b4133a177d064487c841b2e0b9770f482eec3f760b4106438b61c170e08a904ca85ea3db331faf050abd6642f4af998faccc5f24142a0af30bff8784c16fe08ff4cccbe6662ffe16ff1288b1ba333330a4b60b4a1ba54a328c994d4c85fcdfd320c7b4f4c82bc41152d31906437fa662f9216870bcba00233d330c01050a8241c2e0e08170f0b82cdc3d920dad0f90ab0651ed2e1e91e91877941182b418cd4cc30058bd255db046487c8418f6e1e904838205c3c2e08c160f4ab0641b5a6e9b345d82acc13dab419065e8851319330c010be482bcc2ffe1e135b8c823243e420a6970f482305613255db063d8785cdd36080b784cf4c64116db0998bff8784da63216fd0ff38315c116e1fb706d6a306418f61e17059b9352d1ed244ab1cb96dc674e325d574b8cc5c1dce330c7b460c69c6618020a150bff8784c3de209f170f4822842e42c3190ff282da4188ed31985dd8779c1b2e1ead047e70c6615e655db063d8309c3e4e1e37059b87a15d502e51905a982bb4101631910bbe79466c832323ed28cc30042f920af30bff8784d6c320c7d06b4859a518320c7b0b838309c3e4e1e37059b87b243de209f170f487a1411421fc51ebf82d4c15da080b6e0c822db6c3317c90b7e82bcc2ffe1e137c0c8262c15168c19063d8241c2e0e0b3723c087dcc2ee60dc306698fc1d58321ec9057882bb411520c876e0cc2eec3bce0d971a286b06618021f210424630662ffe1e13284d6d0662dfa0907059b9352c8f0208492c7587dcbf0330c010579bcfa56fd25d570f90b87a41182c1e905a98202c116e0cb7055b87adc1776) (ReplayFast.packedGroup 6 0x97a5860a8285415fa0895064a82c54124a17250f4f8347c3d1216b31d02b39c43fde163905fe82794c4360aef04b285c14e75e1f550facb87a4e509ada5860a85f55d54ac9a50f4d8266c3c960d4b0b2587f2c1136163b0506973ac112209310b4ab8803934b0801060a82bf5ca0a46ab296082ff5cd4a1e4b0b259096c160259db0f2c8226c2d362cab06a582b2c2e4a09ab05359656bcd4b0c15057e85ffc3e360a3b050682d0c60924d9ef552c2004182a0cdb04ed8792c159617cb0bd587c6c3d360ccb050694b04160216210690878c4112a4ca0e652c5ffc2dfe668563746d296142a0c316c52a229414962a017ccc82adcb8368ce0ec52c5ffc1b3a083d27db87c8c2dfd88a5860a85ffd414a16ff0f9183415c011a0a5850a85ffc3f6617a514c5b049419460c150bff9f2dc1a0ad20505df9aae58e4a2e873d75952db8e4b0aad045f85f55aa4a8b251ccd9b56c2c962a81111062c9610020c15057ea29143c96164b05cd9131417fa222104cd8352c3f56089b0b1d82835c4020d75064a88a2baa4b0801060a8336c13b61e4b05658272c2f561e9b0fcd82cec1996e5050526b8fe4733608417b22859b42e4a1e52e092c28542ffe1605062a822143e0ad205057787fbc177e0ca33e5b9aae5b44a0aad045f87f8c2faa176314909f2abb44b0c01060a85ffc5d0e95f13d75831ecff4a65070b8385a243d1250fb06e487f8c3d021e9f045f859c42de209250bb1977d41a3e171305299cb2bc84b0a150bff83125ef0a1f0f0f74bc0942dfe092d060a85ffc1a0ad024f812c5ffc3e46d5f0e812c28543f660a4b6fa28278410020a1513a49f2dc1b3a0c5d0f2e829fc177e95c50f1282e94134a0d1f0f4f92a3c830e17ab0fd582c043c960d4b05e082964141217eb05cd8336c3e76099b226283004182a0afd0f1982ff4178a22217282834545d0e08bf5c9896c3c3d0195c5840083054114ab1c5066d82b6c13b61e4b06a582b2c2f56179b0665993ac1071b1c58400a9315a58a1e4b0bd587c6c187208390b0cbab141602094b06a585e6c898a0a15057e82ff493d278671110b94141a3e0aef045f8221418a2ea44f562c200415fa0d210f2c828343d060bfce962c200418020afd0b2582e6c16020bc12262835d550f20bfd1110b94145d0e08bf0f4087cf42f225da737f36931610020c150f4d8266c1b361e4b06a585d2c2c9608ab0fd5824ac16027cb5061c820e43cb21f716fe8878842d2a1e48efa2c5ffc130208e1065183004142a0afd3e5b8367418ba1e5d053f82efd7c8a1e250f2a82e94134a0d1f0f4f879c4163241872547914ac2f561fab05358792c1a960acb05cd8336c2d9615eb04cd85cec2d36c945045f82ab4a4768eb10f4085c84c2ae2a87226282ac417fa17110b1a83503928b0c15057e85ffc106ae50505068594c17fa084505a187c543e25be45860aaa91419b61e4b0bd587a6c114af645850a830e42c320919353582c6415de08bf068f8221418a20aad7522c2594f7d5aa45860a82295c4898a45857e87c6c3d360a0d11109aa03c48b0afd7c2282ff41286b445063d95edc117e44c504ba820d4173639b505066d1168e961e9f0b2c820e42f561e4b05cd91313f08b0c01050a85c0c2c6a38f50fd58352c13360ddb1110b9414a7162e87045f831ec3d027b2b1fa885e4c12e6470b62f882bbc3e429930fbc2c2004182a0a150bff82c143e5a1f690b70bd8141b3a0c5d0f2ebebc414fe0bbf052589d25160a0a01040083054114a29ab0577a62155b0a1e4b0be585eac6b55ad858400828542c960d2b05cd8336d4d0a174b0415878ec3c62093175428290410820c410bca8a44418720a870b4387eac18d60a6b0fdd831ec1a9608cb056585c9cf65615eb055585a6d77c20a0d060499edda9a2a705068f69a1610020cab0435830e4cf9616410b84aef83d50b0801057e824c414820891042083104117e0c390fd5821ac14d60d4b0ba582b2c2bd61e3b0b4d82834898aa70505fe8347c2e060cd31fa8831ec2d0e1797055b82edcde359885840082854174a09a5068f87a7c3ce20b1937fc92a3c830e17ab0435829ac8a561e4b0ba582b2c17360cdb041585a6c3c6209310520828354e0b0c15057e85ffc898a0bcd05fe85c4c3e261f030f8a82113160b0c1504528200415fac505045fa94143c9617cb0bd587a6c3c620839061c8288559022fab04a58352c2f367eab7282c7f545cc1a505ec82820038a0b08010fc6ba4143c96d9058b25bb8141601e905840082bf42ffe09cb0be585eac14761e310498820e418720991051087ce4f0ce17430b897b8161aea08d110248d0143f99f605860a822942ffe0ca338f790ead170274470486aee043c9629790b25bf603540b0ad36c9872816890e4b7ac502dfe94f00a582b2f5574816175a1f7706af85ffc2efe8ab951b0bb7e4194697f9640287895080a1faf060a85ffd9cc286b90f70aebc43f16168ec202c305415fa17ff0afe87d3c2bfe9eb96730720173ff2b0050fd7be663600b0cf35f7885c1c18f6538b0af987b843f5e86b94b5c85a3b3ff30c15057e85ffc2bfa1f4f0affb39843f16b1b8cbfcc28542f4a5f4b0fd7b3984101a9bf90f7087c3b37f30c3105568353c73360ce10b258792c13961e9b71fcc2f2419e60a3d049e820a4117e0a4d3e5585a43dbf30a15067987ebd73721fb30bd297d2cb73671db487c89d259cc215f3060a87ffd69f217ed3fd2afbc43eba0d07058385c1c1ab6175b0fad82eec3f760c7b0f2585d2c11960c8706db8592c19b6082b0f1d831ad99f286f9064a8353d25f186f98bff87c4c11261de304b1994ec2efa5b4b7f4c822f43e6651e316c364be6182abaf1061c820e4f96a604f0b4aab204101e0c0f0b599660399f30afd067996dec2ffdb4f9e0b4a5c642ffe1e1304e48372415e21ef13eecbbbc3b1f30afd068f87a7c951e17ab0f2585fac19b626ff05e2643e62ffe0c3105568328d9ef180f986838221c1776097b062b822dc3e6e4eaae7bcc33cd9cc2a7b90af9b9de41a9e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf3549a831ec2f4e08970bcb82adc176ed1b1324d97aac165217650fde825f4126e1f55040582eec13ca16070ff38245c135a99350f4e832cc99566e290581664d618021f210bc46a4d62dfa7b5f30d085e4c3fa616b3065987a7c1606170304698347db1f2473f06b8828255c6b0b192ffc738d6190e168704c382eec18f6097b049b8595c3d6e5eaac31ac28543ffeb7551d028d1add84298550ff782bbc2e0adc3505d682d75c46b0d5b0bad8792c2e96164b0415907fbb86b0bbf626ab10d45222168704c3831ec12f616573daf986843d6e4caae21ac285415fa0af34eea9ad4c161a0c57052b8595c3cae780505dd87eec18f6167b05178369c2e2e0d9704db8345c156ed1b1324d8305c2eca1fbd04be826b43eaa080b04f287a7dc7aa170b04b1acf5417fa1e3562aa8d21414b2473f13156cf562ffe0be30b2c8faabc7ab09730ba987a741a3e0c0906b89b6bc3c919dd5857e85bf42ffe8a056e6aaa75418f61f673daf9868419660b030b818590c17fa098d05f1859d42f99a9d58be4828542dfa0af30bd38225c2f2e0ab705dbb46c4c9365eab059485d943f7a097d049b834dc2e6e1f55040582eec3f76167b04f28581c3fce091705338239c135ab2d50b7a87c741606473b37146cb56180216fd04c697a1416060a75065985c042f121e9cee6ac315c2cae0bbb063d8369c18ce0b670b8b8365c126e09b7055bb235389ab0a1505d2826941a3e1e9f20c39e01c409641fee46ac285415e6d1b1324d823cc3ee617650fde8c2342e3a16b3040597964131a1e9f0ba9829d41a3e0981239f6dd563ffe0ae11df5823747f96164ae3aac2bf43ffe0a7f6eaa82b8477d6164b04a58332c3c960d4b056587a6c1ab6179b04ed833751aaa0bfd0f1a8b983baab0afd7610a61551aaab55505fe635562ffe0be32ade6d557d2aac5550f258234419ea751ae2aac2005d2aa1e4b0b2582c041a6a3484f4aac2bf42f561e9b6910830e3e2ab0a15554a87c3d6caa09550b748a444890e0a2f04c3831ec12f6165730d09ed7c3d6e4cab6bf26d956180216fd5fa0828bd1d2ae6950fd0a8e542fda95f1063d8599c3ece0817058b8595cd6a6bb9504d6b31543f1af315060083285862a1e81066d826043c96e904e62ac2bf42dfa17ff045fbb08560aa16750b7a82c0c2e060bfd05f185f3530ab0b9b0bcd8792c1a9617cb04a5907fb60ab0c01050a82bf42dfa0a8d05ea823043d020a750f9085c0c2c8636df05fe9ed7c3d3e165905d2820e41a3e1fab239f8352c133652c0ddcac28543ffe0bad3d9582d74174a09a50fad8347c3d3e08cb20c3a0203472b0a7f4d0a87e74117e0bbf29c5831ec1ace1f670b2b9ad4c10020c01057e85bf5d842d195054682f54118216b50f4082c0c1782094305fe8b984690a20c90f4d7465618020a150b7e8328417ea1e81041182604c3420ba504d28347c8e7e1e9ec74ac21ec5d0e0c7b053f94e2dcfc9e695f54a829fc3f3a0bbf29c5831ec3ece165738257aa57f92a95f0d54ac28543dd2bf410517bb254177e1f9d053fa8a565d0e95f13cedbf25618f61f670b2b9ad4cfc0dec95a9c5831ec10f61f670b2b9e76ce095d495850aa6795212a1f0f0f7485ab591a279db0608821ec5d0e0a2f063d829fc156e1f9d1700910bb212b0c31520ab234418020c150b7ea3795742a2e872d45828bc3ed2f5e56df087e3496f60c7b0fb38205c162e1657748ab9454177e09ad04ae85bfcd6a6c315798ac2a3411820cb50f4082c0c3e425f68e18ac300415fa16fd0bff859d42dea0ca1058187a042e06098105feba41417c66f20f28ac7cf4116a0cfd0bff90e04e34e09630b8888013d22b17c9050a85ffc14962a010b7f822dc2d6e1eb704ae82eec2cf6097b05df87b9c2dce09870f9e822d46b22087d0bc6822a4199a0acd04b1825441126650f05776e85614fedbe14d0ac30042f920a15291d92decb5160c7b05178281c102e1e17052e87e741b5a16ff05df9e8ec14960cd311a287cf4116a17410bf8833f4155271a6d20ac28542eaa0a5504aa85ba452220a2f064385a1c3d0e098705dd831ec2cf6097b0f738365c126e09b70b2b85b9c3d6e8de553f285bfcc3426b533daf97aadafcb44ab053fb9f963f3a0bbed3f2c2bcc12ba0a5d05df829fd87ca6a9f213582bbdb7c21f3d045a835f43f7a080b0bc685b8c1999c3e58b7e8250c1606dbe1057987cf41afa1fbd55028202b1bcb08ad6df07d79610020cdb04ed9b5ac3c960acb0be585eac19961e311c7a88c2b33cb0a150fd0b23443dd216e969007c796182a17ff06ce8869c3fba17dd0b6e828bc2dfe0a7f055287e2de9ca0d05040082bf42ffe92e5066d82b6c3c960d4b0fcd828ec19761e5b0449879cc3e066d6b6572ecb9416021f8132956cb96100208211cbc64b9615fa17ff2aa985aec2e961e3b0f898224d99ca0bfd04418de6399cb0afd05a18af53e9cb164b06658792c15960cbb04ed9554b89cb0c15050a85ffc2feae425051785ba5694a1f0f058287cb5deca0d9d041e8277417ba16ff053f82efc3f161f2306528d4ebdecb0a15690282efd994a17a5052589d259cc26ab9060a87b855b4a9d65051aae99419b609db0f2582b2c2f9617ab0665a8d94112a0c956b3268d96182a0c39041c8e3d55902169536b56759610020afd74b2b159417fa0adb04ed8352c1596179b0665ad9938acb0c157f32b39c43c960c950b4aba413d2cb0c15057e85ffc186abe657f328792c2f560a3b7482830e42d2a3faaff32e39941001be65860a82254192a08016b328792d1ccb164b05cdad996d5d60b00eb32c5ffc2f961f1b051d878c4141a0bcd0f896e99610020c15057e8280413020a35563282ff43e32b465044a824952f4a3a050b35879ac3c960d4b0bd582ead1b81ac65a262825d4173639b52ced6d19610020c15057e85ffc17fa38f50fd5821ac14d60d4b0ba582b2c10b6082b0f1d85a6c141abfa505e687c4c2e2616950f81ac5c41261bfa584008305415fa17ff0f18828c42d2a0841044987c0c2cd9) (ReplayFast.packedGroup 5 0x8a0db9bdbd183e41b0a150bff85d543dd244870f87831ec2e5a087b0fb38595c887608bef606c2004182a17ff06ce8869c2fba16dd0b7f829fc3f160aa556fa83414114671277a72ba03616f2aff52aa9890ec3ce61673056d87e4c10660d4b6e6882eac3cb608390bac858241a42081cd7fac2004182a0a15055d87aec9f5e0d4b046585da4122a17150fb48216c18d658730f87a87d459021e9f0f828e09c1a3e09e517008be7c12caf6f105777f7d610020c150fb49c24caa561f48d6fae17d419b60adb04ed8792c1a960acb0fcd8796c1996c1f4c2face49de9ca5553065d82aec3c960d4b0b2d8216d83e9f1f58bffb0ed42c4681f50bee9024b43eb0c531bbb707d795ca0800c0fac5ffc81260c15050a85ffc3f660a4b5b7a87c3c160aa4f4db7ac28543dd216ad764aaaa557e820bbf05178f22c19b609db0f2582b2c3e561e9b066594a4d452a0a7f667a9306c961e396b0442ae404171a0aef045f82f54f955ccf5850a82e94134a0d1f0f4f835c43c126c4ad27ac3054142a17ff76ba878943caa095506ca82e94134a17a5068f87a7c145e09231e4582b843ed20cdb056d8276c3c960d4b056585f2c3e5617ab06ad85c6c2f360ccb0f18824c485fe1f516dba85fb5ef69db75840087ffc16ba0d710f24830845f5649e9057a822fc17b208ad3d5d85e643f321fef06028778c2f99ed75860aad5d4112aaab506ecb25d36aeb0c15753a85fb59c6a75ff1488a69d4145e1f6944baae404117e0ae164bafb084791589758fff87e8479160cdb04ed8792c159617cb0f9587e6c1ab60ccb0f18824c485fe0b5d0400bb08411a208bf0580822b5940a08410520831ec2cda17933daf669d6b5168a04f53ac3054142a0a7f583a85da43ed20a2f32bd87e3479160cdb056d8792c1a961e9b06ad85e6c3cb646ab13b082bbc3fde1705316d96a2d61a26aab063d85a1c2f4e08970bcb9da6d01f2519ae43ac21ec5a56f075863d9121b60eb3c8b066d8276c3c960acb0be587cac19963beb0f18824c59f6a41ff32bd73ed7776a29117bdac2005d84208d1045f82c04115a737b0420a68543e91bbb58b438261c18f6097b0b2b9ed7cc3421eb722559f24c177e1e9f0fce9186b876b0c15050abc7947c92f6b5673085da42eaa09550f7485ba452221f0f051785a1c130e0c7b04bd8595c3d6eeeb50b7f9ed7cc3427c930fe9932ac3d3e0a7f069287824183a165b0f2d8792c1a961f2b04a59c24bdd6b0c150bff87e2c154ae5a0fb5ac3055156a1e25044a832556be20a150525a6ad43e1e1ee92c3b66ad7556abb617a106aad6182a08a532bd62ad6182a0a150bff87ffda92a0b8b0fc5834543e2a16950b7fbc5544ff208ad0f87822fd8eaa17ed431a87e84111a170d1d028d1ac3fde0aef0b82b88d416ba08dd05d68312410020af3626ab38d452229b35062b8595c17760c7b06d385c5c1b2e0937055b9926c11e61f730fde85e4c2d66080b0f4f85d4c1a3e473f06b8828055c699b358be4828542dfa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa78d8f74a5c338f1b0a15052585f74d6a6ce61783a8595bd71b0a150bffbd2343c4a095506aaae6356b1a838d0b7f85f751419838d860a828542ffe1f8b7ac68869c2dba0a7f56fabfa33eb1b8a0d0bff6d636182a17ff06cea3a55cd2a16ff0fc58228d42a1b98d8bff87e85931a0d9d474aa0233931b0c15050a85ffd351a21a70bee85b742dfe0a7f0fc5bfa361a0a08a36f46e3a3448761e730f4f8314db5198e8d860a8285415764faf06a5824542e2a085b2c39a87d43d3eda8d8b528347b351b17ff6730a2a348125ca8d9554976bb151b0a1504d287a7c79160cdb04ed8792c15961f2b0665b3c3414feccf50f0482efce126ec950f877d236182aea0d0fd0a9234114af08cd246c5ffc1b3ae88d0b7f8297414fe8f0d4b867a236142a17ff0525aaa552e19f08d850a85ffdfe1a16ff052585f7590ea808dbceda5c33fe1b0c150bff87e2dae1a0a7f0b6eb3c375e028f0d850a87ba45d0e79daeb86c5fb5ce19970d869687c3bce1b0c150bff83414114671274e8687c3c3ed2172d27d7822fc3ce617937e8682efc434e1f3d045ab39845e0a2910fe86fd395fbea35692aa967436182a0a150f749e76c3e0a601b6730836ec2f76087b17008869c17761fbb063d8369c178e16870463b38343c960cdb2aa982aec3d764faf06a58232c122a1715042d831acb0e6a1f55306820e39c1b0a150bd587e6c1976083950fa890ed4c1b1799068f87a7c13ca340d0faa8c2ec17f1ea0d8bffbb035e41a) (ReplayFast.packedGroup 3 0x7ebc1792162905e483054142a0cf30bff87ffc187a0a3d0b1e878f4127a0bf30fbb823dc169e086f06af87b7c13be0d7f05bf85dfc11fe0cff0414828a42de609f36272828fde3ea162d7926828bc2dd21fdd652685bfc3f16ea4d4f788329542a2ce60f526d6a2c1822ca8ce526c28541496bf40f926c28541892eb8d0b11ae1341b3a3e49462685bfc14966b53554a8595c18f644872ed763136182a0a150bff87ecc3f160aa5052e829fd9e1aa78d4d286e136182a0a150bffb1e342dfe1f8b0552b4134191ae78ce826c3054142a17ff6bc68869c2dba0a7f56fabd3941a0ade8d0400830542ffe0d0574069c49baf1b0a150bffb9e379cc2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 39 ||| neg 45 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 39 ||| neg 45 ||| pos 84 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 41 : Nat) ||| 2 ^ 79 ||| 2 ^ 91 ||| 2 ^ 168 ||| 2 ^ 206).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h91 : (2 ^ 91 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h79, h91, h168, h206]
      rfl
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
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b39 b45 b84 b103

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9329238147) (leaf 10939883651)))) (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022322917507) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 40133852274697))) (.fork (.fork (leaf 79790579942186610048679940) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 14844279480323) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 1155085) (leaf 24740152582149)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (.fork (leaf 1171471) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 43433863536647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)))) (.fork (.fork (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (leaf 82209907429028706310520840))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 114908697059469)))))) (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 114908697043081)) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467916))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (leaf 30238247673863)))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (leaf 118209782145159))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (.fork (leaf 18143619768341) (leaf 18143619768329)) (.fork (leaf 18143619751945) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (leaf 154))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (leaf 6107160603)))) (.fork (.fork (.fork (leaf 6107127827) (leaf 6107127819)) (.fork (leaf 6107389979) (leaf 10671595675))) (.fork (.fork (leaf 10537361547) (leaf 10671579275)) (.fork (leaf 12550627475) (.fork (leaf 1015176725534081272640691126410) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29139809902597)))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 30239724216359) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 1417261))) (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783081)) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987412501) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 99517816152213)) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424633258023) (leaf 65424633258007))) (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 100617327796375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 192) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953526449)) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 124807791796355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950)) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430)))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 44535120437257) (.fork (leaf 48933166948361) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 128107132035271) (leaf 128107132035209)) (.fork (leaf 128107668906121) (leaf 137825513366366805143617672)))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274))) (.fork (.fork (leaf 1679437) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 121510062301381) (leaf 130306155323589))) (.fork (.fork (leaf 114912724033677) (leaf 121510062301325)) (.fork (leaf 130306155323533) (leaf 121509793800333)))) (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (leaf 62127843434573))) (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135043605)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 119311307415701))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 122609976631495)) (.fork (leaf 135804653068499) (leaf 122609976631447))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 123709622509781) (leaf 123709622509769)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 140202833862871) (leaf 123710025162911))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))) (.fork (.fork (leaf 123710025212113) (leaf 141302345474257)) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15504007331)) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 57731139264581)))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (leaf 65427854876743))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 136904835915977) (leaf 136904835915945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004481728715)) (.fork (leaf 1941613) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (leaf 62129856897103))) (.fork (.fork (leaf 62129856897071) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 70926084202601) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 112434676557187077582389300)) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108))) (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (leaf 65427854778423))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)))) (.fork (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8389615707)) (.fork (leaf 8389615675) (leaf 8523833435))) (.fork (.fork (leaf 8523833403) (leaf 8255332443)) (.fork (leaf 8255266907) (leaf 8255135803)))) (.fork (.fork (.fork (leaf 17114833147) (leaf 17114816755)) (.fork (leaf 16846315739) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 140204578889951)) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358772929)) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (leaf 4210959))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4227365))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4358445)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4325683) (leaf 4227381))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4211007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409)))))) (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4227413)) (.fork (leaf 4243797) (leaf 4276565))) (.fork (.fork (leaf 4325717) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4325719) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4260185) (leaf 4276569)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4309349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4309351)) (.fork (leaf 4260207) (leaf 4227441))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (leaf 4276599))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (leaf 4407687))) (.fork (.fork (leaf 4407695) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4473237))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (leaf 4538777))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (leaf 4456863))) (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4473257) (leaf 4506025))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (leaf 4440501))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (leaf 4424125)))) (.fork (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4407743) (leaf 4456895))) (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (leaf 4424145))) (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (leaf 4456919))) (.fork (.fork (leaf 4424157) (leaf 4489693)) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (.fork (leaf 4489695) (leaf 4522463)) (.fork (leaf 4424161) (leaf 4456929))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4407783) (leaf 4473321))) (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (leaf 4407799))) (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 10201686040) (leaf 1335435))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1597579) (.fork (leaf 13691347020) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1990795) (leaf 16644137080))) (.fork (.fork (leaf 10939924496) (leaf 95667175669776)) (.fork (leaf 9664159760) (.fork (leaf 13087408144) (leaf 109960827043856))))) (.fork (.fork (.fork (leaf 112159850332176) (leaf 113259361976336)) (.fork (leaf 117657408552976) (leaf 9664421904))) (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 136349106503696) (leaf 10201751576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 483347)) (.fork (leaf 1597587) (leaf 13691412556))) (.fork (.fork (leaf 745491) (leaf 1204315)) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (.fork (leaf 1925267) (leaf 1990803)) (.fork (leaf 10939990040) (leaf 13087473688))) (.fork (.fork (leaf 112160387203096) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 16308699160)) (.fork (leaf 136349643374616) (leaf 483363))) (.fork (.fork (leaf 1531939) (leaf 1532067)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 14362001443)) (.fork (leaf 745507) (leaf 1335387))) (.fork (.fork (leaf 1794211) (leaf 876579)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 11677425710) (leaf 13087653934))) (.fork (.fork (leaf 11677687854) (leaf 100067638165556)) (.fork (leaf 12080078900) (leaf 12080341044)))) (.fork (.fork (.fork (leaf 12080537652) (leaf 12214296630)) (.fork (leaf 12214558774) (leaf 12214755382))) (.fork (.fork (leaf 548923) (leaf 1531971)) (.fork (leaf 13422362683) (.fork (leaf 13690830907) (leaf 13825065019)))))) (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 1531995)) (.fork (leaf 876603) (leaf 1532011))) (.fork (.fork (leaf 942139) (leaf 1532019)) (.fork (leaf 16644530296) (.fork (leaf 13423370312) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1597531) (leaf 1794243))) (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 15772221512) (leaf 16309092424))) (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691150412)) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (.fork (leaf 13825171534) (leaf 123159127523406)) (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724)))))) (.fork (.fork (.fork (.fork (leaf 123159530176596) (leaf 136353669906516)) (.fork (leaf 14362042454) (leaf 136353804124246))) (.fork (.fork (leaf 15033172059) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 942171))))) (.fork (.fork (.fork (leaf 1990747) (leaf 1990875)) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (.fork (leaf 15033262176) (leaf 136354475212896)) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d986d5835ea4db30c95054a85ffc110a3d49133483b74197a09bd05de85ef414fe1fbf0fef82bfc11560de312b48a56412a608f304fa82e8c1b3a0c07063585dea52b30c0104c185ffc2f060afb077d837ec17f60dab0bd5831ac1cd60edb059d831ec1c0e175b0bdd82dec15b60a6b118c8ac6441320b6d059f8bda41a8e0947065382b9c1c723a990be0837d41d020b9d076082c242f913a998400830041c02230904c083cd4153e0e81060e821243ee217c8904cc200451d20e01079a8307417020e4c958cc84641a8e3518918cc5ffc14da35690be94d4662ffe281917b487f4c16da0b3e908cc3004128e0ca7117485f041bea0e8105ce82c242f921f710ff88287411660f1e940cc5ffc1b260801060085ffc167e2f6906a38251c194e22e90be0837d451d20e8105ce8334c16120e21067c85f241df20db90fb887fc45c020f1e9174c200418020e011184826044b020a9e9474c20041bea0b9d0410829325ed317ff0fe38383c1ae209711c0087d4413a239811ab4c354c137d25698bff82ccc166a081d04bd831ac3ff6099306e1499a62ffe3ca9053682bb41dda09bf059f87f7c1aa63ba91cd4882241d2609e3075d8374c2f5609069dd4c5ffc15c60af505d682eec1b5635a987038364c1ba539a984008260c71e21783077d82fec2f560e6b0bdd829ac10da1fd107004f2a618020e291de88351c128e0ca7047382b9c10ee082906148bf247c520ba11ba483a042fb208c106f885e241ae217a905e3884a6188e09a69f14c20041802098306c183ce41c72082307608250c1d020f230be08e3c4505317831814c380417f60e6b05354bf2610020c01064a8260c1b0617ff05c18350c71e209431ba48cf441e720e39054f8238c10261fe3076087f7c15fe0e810455832942f820c490700829fc135617dd0579836ac130e0a8a9ba4c30041b060bd9063183a041d8208b89ea4c200418020c9504c18360c1cb23731054f820541ab20b5911848e3c41c0209ab05d5821ac14d60dab0bd5831ac1cd60abb04c382f6c15b60bfb0bc18350c41123bd106a38251c194e17670573821dc7fe20829061483ce41c720943058483b043fc60e81052c82bfc18920d850652829fc190a0af30be2482262ffe0a6d057683bb4167e1fdf049a8cc261d260bcc9184c2004192a09830bff83b74197a0bbd0bde829fc3fbe0aff0579822ac194a0de305458261c1b0e0dab0bd5826ac15f60a7b07008d3842f053ff18600832541b0617ff04a38329c15ce08770414830a41e720e3904a183b0411c60e99040987f8c1d020f1f0fef82bfc18920f25045583ccc14fe17dd07454e3c618020e2904c08a9c477a20d4704a38329c1d020829061483a841712097105e38209c188e0f4704d38303c1b6e17a91c00899c618d20e829d38c204c1e712a7184c185ffc14da0aed0776826fc167e1fdf06a9834d45b620abb075d836ac2f560afb048385e0c13c60e9306e94b6c6180209830bff85f34179a1791074985e0c1df617ab0bdd821b4175a09d1067a829c414fe0bc70fe38e2c6188e0d4704238329c7e630e810624820a26e630cc515988f14276630e930bc14acc6192a17ff04728e0c41dba09bd05de85ef43f7e1fdf057f822ac1d4a0de3045983a2c130e0d8706d585eac11b609db054287e1270630801106889f04124217591ce88cf441a8e3bd187078e00454a133d186008329c15ce3e51061483b041c7139d184c185ffc14da0aed04df82cfc1aa6086d06c982eec2f760dab0bd582aec1c0e0efb05e68374c1e8617829068c5ffc13023e5106a387f1c1c1e3be11c008a94414da0aed059f8364c105a0e7906dd839ac1ab53e5186008251c194e0e810424820a254a31fc705d3826dc53213c5184008260c2ffe0f1f17b082804622209a304a98368c1146219113a08351c3f8e0ba704db8383c77c238011d888a6461ae2209104b84864610020edd065e826f4177a0a7f0fdf87f7c1b3a0f3506bd836ac16760c7b06268c24617020c1c9048c38a415060e830574839a42f513b118bff829b415da09bf059f82eb41b26082d1c88c2eec52230dab055d4c446130617ff046c8366c17360dab0bd58396c18f60e07077d85e0c132634e113a08351c3f8e0ba706cb8383c70023de11df0c5e4414a20d71057682cfa7bc30e29064a82a542ffe0e79063c87d9410aa09bf06bc85f5417a60e150536839b42f520d710fa882cfa69c30edd04de85ef43f7e0aff055a8fd861666081c97b0c20044f8217c1061082484164208a10bac89e84130617ff076e832f4137a0bbd0bde829fc3f7e1fdf057f82e741bc60d7b05bd836ac2f560c1b059d831ec1df60ef1062685e0c15860a1c93d0c30041c520a9513a08351c1b8e1fc705d38365c1c1e38011f1085e44714237210fb285f541c2a17a905f88254418520e8107938311c108d38a18bff8396c1b560bbb04df8354c18d9372184c185ffc54020e7906bc8264c1b261783059f83bec15da1f510bd585eec73013e21871485ffc1ae20a71053682bb4196209bf059f83aa42f5a0d5306c98d50417760f3906d58238c1c0e0dd293e0c200413060d83070082eac2f56091b05cd82dec1d1208d907918268c1b46085d053f832f414920829079382a9c188e0f470bdb83b9c12860f390411838e241830c950bff8269417c60a3893a0c3004128e0ca70414830a410922d418ff883a026a830e29067383b9c188e0f4704d382a9c2f521789041449906192a17ff060287de264830c950bff830143ef20e9517004910618020d8304a382b9c182e0917043b838e411720c6304a185f0c118a0d450ff8826144b0309d907404e6061c5217ff0fe382e9c136e09710bd482ba4150609bf05de821b412da1fde9640c30041c520d8305cc85e64128617b7043b831dc188e0d47066382f1c174e08c704b88b4062f520e31074049406130617ff077c8254c2f060993073c4b806192a081504ca82a142f092a01864a85ffc140a1fb89e00c7ef418be0b7f047f8e006152a084b065582aac1d95) (ReplayFast.packedGroup 6 0x89904e48322411b1264d84c183b0c77292a4d84c182a2c1d160ec31ac6836ac1dd60d9b049d8ee542f561f9b079d8241c14720c4d104a830c4181a1f790579823626b1b0e5b043c4963616b60dab0703882543f3d218d8400828041ac2208d05ad87d6c1b561fab059d8261c2fb60e87062682a2c1bea3fc50bf94823610022db5062683cec197617ab06358286c19361787074583ccc166637f49c86c2004130627f5056182cd4138608b507458261c1b0e1f8706d585eac1cd609ab05ad8286c13b60a9b1d8a838043f0a37f584f88a3d24feb080104c185ffc5c6a0dab058d83b6c14760e0707838261c6b2a1fd3074585e0c171a0efb05fd85eac1cd6175b05358fdd41c0209b50ff68a3d613920e21059087de27eeb080104a0835041e6a178505594add6100217ff18ea8c0d45c6a0dab067582c6c1d36179b072d828ec16760e0704c38825415160e8b1cda8254c418a0cd3077d82fec2f560e6b0bad834ec14d63b1505268b6d41c020c0d04a08267413912db584008348411421f789cdac2004130617ff0be982e34696a1783174a83bec2f5609eb0bad830c4124208f89a5ac2004130608f306798268c187208f90bad87d6c2f561fab05d58346c526a0a010728826d4540208b3054c4a4d610020e0106c48250413912e3584c183bac16b60afb0bc18831415f208f90bac8268c18620a8b167288252606b0983136a836ac13560b5b057d8ec5443aa178310628313411f20cbb04d1831ac2f0e0a8a98eac264c2ffd21d584c185e0c418a0da3047c49b56100209830bff82cec1c0e0987104a82a2c1d1608c312aa83a8c2f060efb05fd85eac1cd609eb05358ec541c9a0cd3174a83484186125558bff831343f1a0d611d8a8334c175617ab04f585d6c18620af8992ac2b1415092255860e82aca78ab0c4705e34b1561d9a0cac9a2ac82541861245586d5833ac1cb60e51053c481561b8a08d89fcac351c128d2f95844282a526f2b17ab1dca49e56173a17f29dcac256c10f12b958514833e411f2176906184b6561b5609aa9acac260c2ffe0e0704c38274c432b0ca305454fa561e6609f0974ac260c2ffe0af905ad85d6c1b5617ab07038261c1df609d307458230c2f0530958fa885ea2412b17ff06a9825b42fa5371584a0838024e2b0f2106264ec5610020d61067083802462b0d8305118ff925a2b0801053085d841c013915864a85ffc17d21f6d0770837241c9a2615864d831ac19752a1584c1830f41c9a0b3b065d836ac18d60afb0bc385e0c16660e8a9ff2c248c3f952fe58fc8838026fcb0c9510f285ffa77cb0c59042c85f9267cb0e6b040d48f961b0608b90631838e26bcb17ff0fb683b8471ca3765072648796180a090506a74bb9615f617829b72c360c12ea1f99075682f0c117122e58bc1836ac15f52ce59ed282e1a69cb08f30bc1493961d9a0aac9c72c32542ffe0be9077087db41b612f6593b28226a6ecb08bb13b2c7eac3fd53b6591b28361a56cb1f6d19b2c25b4199d23658bd5829ea7acb084b0bff8234c4b8925658fc987f2a72cb08271e5283d1c19fa3e6586db83a0a5ccb0d4705d385ea24ccb0d4706534e996154209709532c2a54109609a70bd38311c198e0997055b8243c2faa0e830541833f4564937a5852689e961a0e1fab045d4ae961d020e3105f0825c27b4b1fab06834b696425217a89ad2c38a4152a084b05d38365c136e0e0f169285ea415060ee9040185f542f960eca9e52c38a410960bc704138311c1e8e09a70607836dc2f520ecb040182a0a764b0d470fe34ac9612560eca9992c311c132d232586a3826da7a4b080307654b496136e0e0f1292ce0041d05392586c1821dc2fee09431f12c362c3f46178a9b12c3004152a0d83050c83a3c105e0d6f04f782abc110a08911de8838e4404b0d4705734ff16100208a1079082f124f8b0c95040a822942f8933c585f0838441d013dc5966282a525b8b0c0f1ae2c311c156d25c584e58214a738b0c01055b8c6e4188e1fe106888c3126d8b0d8305e18308c2f152ac584c185e0c181a2cf9077d4b3163f1234c5878a827a2498b080104b08ff62518b0e47075b4c316108e0e809062c260c3f1617ff07898254c2f053b458fff825fa568b09dd053f4cd1615fe17dd053f4f5161c520a950bf487fa42f51394584d382e9c188e0d4706fb821dc708a178a9322c7e4417613a4587938329c188e0d470607826dc688b3801054149116176609429c22c360c14261fe304a14811613261fd29fc2c360c156e09b706238351c2f6e17f704a187f8c2f152d85840083bec17f617ab073582dec14d628e907004ba16192a09830bff823843f223b05125c85e0c15f60dab05f58396c1c0e0eb105d8835543f2a17d305bc8a802760b0c9504c185ffc167608bb06d587eac15f61feb068385e0c1762099306aa87f4a6c0b3d791a7c8a01449720b3b06d582eec580b09bf1a02c5ffc1aa617d104364a0162ffe099317fc48016175617ab0bdd4bfe610020c950bff8bde46df20b3b045d836ac3f5609ab0ff58341c1c021fd306e8825841aaa0db09b7cc20041c9a1f8d04b083804181a0bab167cc5eac1a7534f984c18330c5ef209be947cc20a418520c491fbcc20241d012f798bff8354c2fa20dd304368cde61c0e237986d582eea7af30801064a8260c2ffe1783057d83bec17f60dab0bd5839ac17d60b3b070385d6c1a760a6b15dc838041ba209610758836c4149a0d5506ca822843fa60bb913204aee610020a01047083934149a0a41060685f441d6129b9998485ffa63730d83055b826dc188e0d47042385edc194e0ae704a1830a43fc63749079c492e611c208b507264a2e610020b35149c838041bea28e906ce82e7416760f3b0544836ac2f560c87053d8fd841be52939840083254130617ff0470839341e7608bb0bd587eac14f61feb068382074183a08c3042087f4c1aaa0bb09fecc23841c012fd9857d83bec17f60dab0bd5839ac16760c7b05bd829ac413125d98bff8254c11e609f50be9836741c0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xefb06fd82fec1b5617ab0635839ac16360b3b070383c1c130e0bdb069d82a1c15b60a6b06268825415160e8b1a998d28c1e4234bd0bf9827247f8a2d3385c2832126a673bcd0400494ce192a09830bff8254c59a62dd305458261c170e17870fc3836ac3f560c6b073583bac1c360b5b0683832ec153620950626830c413ea0da3077c83654102a0d8906e44b74e192a0983067983a8c13460c4d059d822ec4a3a0dab0fd5836541dd60b5b06838d1541df12cd385fa8eb0a69a717ff1cf18254c68a630d385fa85d646ea623dd19a94dd4e15160ba304c3836ac100d33538479829fc60ba0dab05ad8e94c3ee2215319de4c54e17320bc090a9c34cc3fda1fbf0bbe82cf465853a53840083254179209c906ca838841df1345384008b64c1c0209ab06d5833ac16360a3b04c38d6541ca209b50745826e43fda371296c9c20042ffe09410520835046e260b1b078d8226c15360dab0bd587eac1cd608db04ed8221c1a0e1f8704e982a2c1d160db9067982a147ee93713864a85ffc179209c906ca87e5468260a8b04c382e1c1b561fab07758386c16b60d7b0683882542fa60c31054683be478270d9d05ac83622682709830679823cc13460d89070d8246c1a360dab0bd587eac1cb60e07077d837ac3eb6209506188940273c70801064a8260c2f060afb06fd82fec1b560c6b073582c6c1db60f0704c382b6c14d60a8b07458cd8c1c02094105e4827243f2a3f75076282a1266c7080105008e9f27ac70c9504c18c18c15860b3504e18330c116a0e8b06c387e1c2f560e6b05758286c12b60a9b0728839e43f2a08e504f882f2260c70c01054a8c754724617c11a51829fc55461fbf0bbe82cf479462d2506ea8351c1d060947055b83adc1d020c47072382d444b852aa3859983a2c76ca081c9e51c5df4167a20a29a51c37d411120c4d05ce8c28e6db20b3a9051c30045a4a0d4704a383a0416a20d7105e38209c188e0f470607836dc4a49392384008c1741b5609ab070083264744623dd15114e88e5bba0a8a9511cf08c2f560907102e4f08e152a095b0bfd8370c1a660b330fdf85df4110a0c9514e187e541cf217911df082f1c2f8e0c4707238970e3eae0ad712724a70e1b920bc90fb88cb0c167a0a7f04ce8eb0e189a35dd045d4cb0e5a4a0a9d06a3830da59870e4906a38930e128e0e809c61c5ffc477a3bbd16a18ec54171a09ab0535836ac1cd60e0705fd883142fa52d439c018a60c10020c9504c185e0c15f60efb06fd82fec1b5617ab0635839ac16360edb070383c1c130e09eb0bad82b6c14d62095054583a2c1c020c3104a0835041e6a0bc9055987e542f0a325519204a60e10020c9504c185ffc1706095318818250414820d41079a8f40c17920b1b078d82a6c1b5617ab07358236c5c6a09db044387e1c1d2a2e01055983a2a7a070c9506ca87e545c6a0dab072d8a8026207080104c18380413560dab067583a6c1cb60a3b04c383944136a0a8b04d18cbf270070801064a85ffc14023bbd1d3e8254c2eb2397d0bd582bac1336095b071d83944136a32fd04c387e1c1b560e6b05ad8b8d41536367d067c4abf61c420dc8997ec2a2c1d1608b30ff68325456fa0b1b064d836ac18d62e35042d83a5418720a9915004adf6192a0bc906ca87e545c6a34b506d585e6a72fb0801064a83c6c2eb60cf9047c8d9f61c42267d86ca8372274fb09830bc182bec1df60dab0bd582c6c147609870543826d415160e8b0ff6827244f7b0f09131e4eef613060ac319decb7741d1523bd84008260c7f3a0b83122e8c754747a0a011a5e88234431a0b5b0bad836ac2f560987066d83a2c1e660c849a5ec2004192a0d95040a8d4f4189a0f2106fa8372416360a9b06d5839ac190e1f870bf982a2a6a7b0b3b065d836ac18d60c87064d85e1c1b920a8b131ec22242fe53a3d840088b741b5609ab05ad83804130633dd062683cec197617ab06358256c19361787074583b0c4ab933dd9eee88f766bba089a9eeece7745bbb0b871aeec7eac1a0e205c9ceec260c15160e8b076189b742f56095b12ae49b763f360907051c882545cb922dd84008260c1636179b072d82cec1c0e098706268825415160e8b046183b0c1472255d070082eac2f56175b172e4957610020c95063c821e410821f9505e44b976192a09eb05cd834ec18620c0d05798f9b411b20d950fbc49176762a09ab142ec36ac60bb0e07102ec8254137d3f9d84c18aa741ac23b1504d582eac14d60dab0bd5839ac1c0e098704f585d6c17f620950545830c42f0620c504d1833e2553b0c9504c18a7b4606a0d95040a8a8747cda17ab077d85e0c418a251d062683a8c1b460af505458261c1b560eeb05ad8ae524a3b0b3b065d836ac18d60e1b064d85e1c1b920a8b047983622543b080104c18afb4189a0b3b065d836ac18d60b5b057d8326c2f0620c506e485d641c420cf895f6c200413060bf5079085e0c1b9225ed857d836ac163529ed84008325478da0d95040a8fdb459da0afb06d582c6c1676271506e44b3b6130617ff0bc18831417ea09d313d2831327edb09830bff8f9b42f560efb0bc1883146b2a09d306d58341c1c361fab044d822ec170e3a6c9f36c246c1e360f3b06c38e9b61b920c4d0545826741b113c6d84008260c5c6a0dab058d85e6c16760e0704c38d654189a2095054585e0c1df60bfb0bd5839ac13d60b9b0bad829ac5b6a2ac506188380415e6099d0fbc8272411b20e41051c4f2b610020a2904c187e2c12ca0d6505b285d94131e0c2f07378267c14be095f049482ca41496094b050f8add4721a35cd171a836ac16360b3b070383c1c130e3595104a82a2c1d161783077d82fec2f560e6b0bad834ec14d63b1506268b6d4779b0c0d04ce83804479b09c91ee6c33c411e20ab29ae6c260c1706218d1b6683384762a245504d54bb36404a1fc69b66c20044b1a2a4d04c38361c170e17870fc3836ac2f561fab0635839ac13560eeb06cd824ec2ff60d07065d82a6c1c0220950626830c4181a1f7913268370c1c82) (ReplayFast.packedGroup 6 0xea304d1823cc19e60d33053f82a7c49ce0dab058d8381c1e0e0dc904e485f4c1b2a1f711ee683be41c0208850bd282eac2f5609eb0618839b4412a0b3f0fef83cf4152230eb1de887efc1a8e08b30573821dc1e3e09430bcc8384c117124e78400832542ffe1fff04d583bac11b60bbb0700836e4150a098106c982ee413720b3f143383be418da0d9506e483c6c113617ab0fd5835ac13b60887043d8341c7b9a17d305a08fdd411d92867860082a542ffe0c3105d6825b43fbe0f3d1f53827241e3617ab06b582d04146a088505488ef4459863e9a9f53c7dc419e230eb0fdf49a9e10020c95054a8260c2ffe098706c387e1c1b5617ab0735826ac11b60ddb06bd82bec12b60a9b0700836e41b9209c904c08364c177209b906ca833c4128208f1059f87efc1e3e0c850bbe87e94110a2bc704d1823cc19e62dd31280829fc153e1fdf0548836d479460e491f4d4af1e18020d8313e285e74153e0a7f059e8b4941a8e09470573821dc1d02094305f0827642f320e389963c2004192a09831d23823e413460a8b04c38361c3f0e0dab0bd5839ac1356095b054d838041b9209c90fca8b0ea6a8f080105ad85d6c1b5617ab058d83c1c130e0bab1e5d82722748f0e29064a82a5413060d830bff87f941b2a081506e482a7c1636089b054d836ac3f560e6b077582d6c1a0e1f870be982a2c134608f3067c8ae5414fe09d104b6839b4110a17a50fef82cfc15220f3d04b88ef44178e17c704138351c188e0e4707a3821dc3eae0c0f056b82e5c12860ecd1c0085f54176a0cad04b48e592620f17ff05848e81c5c0f0d93059f4d81e11e60cf306c44e81e10020a9504c18273459760db91c3d8cbec151609a30479833cc1b120e1b048d8346c63760dab0bd587eac1192096b05d587d6c1c020ef905dc826e4110a0b411a09828d43fbe0a911f4d4cbee10020c95054a8260c2ffe1fff04c38361c170e1f8706d585eac3f560e6b04d582d6c17760d6b061d821ec1a0e0a9b070082d542fa60bb904dc8232416820a351b89822143fbe08ed05488fa6c1df20da306364e1ee192a17ff0fff83654102a097918dd8362411e60a8b1ba982e1c2fea09f50fd5821ec1a0e08ed0be94c6ee10020e1b048d836ac2f560b1b07838261c17560bc91e5dce4ec1d152cbb84008325448760e9506ca8205452760a8b0745823cc1b120e1b048d836ac2f560b1b078382eac1792393b9ee6838025277080104c38361c3f0e0dab0bd5839ac1356095b054d8380417922c3b8720821045401243b95ed82a2c130e0dab070d82d6c1af60afb047c8875478252bdb84c18268c11e60cf3047c836243eb61fab068d4a76e10020c9504c185e0c15f60efb06fd82fec1b5617ab0635839ac12d60b1b0bcd820ec16761fbb063d8381c1e0e098704f582e6c2eb60bdb05bd82a1c15b60a6b054583a2c7a360e011ee682f2413920de905f48365416120ecf118c8816c59160dc5046c828e41e320d41112a4816e152a17ff05dc8364c13720b41059f828e4146a39e30fef8221415223e9b04df8354c40aa0ef89f4dc38a4152a084b04e8825c4178e17c706238391c134e0a670fab8303c15ae0ecd1c0083ab4195a1f51067e8f2942f520ecb07018d3127a370801064a85ffc3ffe2deb14f5836e41b260b5519b182fa44f7a241b180d82de43fa20d210be98313411d9241b8400822841ab22794980dc5ffc6ad20ef89ff5c3004181e0e0f06238351c178e094706b88f7ae16a20e8096f5c32541b2a0815131e8372253d72db51d7582724173a17f306ac8b4cc17893aeb840082c841c4226409175c204c12853ceb86238303a59d70e2107004d3ae3fa6379504834e3ae3f960eca9475cf1541ae130eb86da85df450953f6b86a38bdae174e3d449bb5c211c128e0c4706a382adc1c1e34449eb5c3b3c5ad7324b04df4d5ae18020d83055e82a4477a20d4704a382b9c10ee0e8104a182e6447c9326b854a87ffc1302097f060c828a43f162fab043e829f47f572aa30fdf4beae63aa3e4b06998aeaa775717ab05434aeae10020a290fc585ffc3f7a087d073e8213c1a5e0eef062f82b7c16fe08ff0fef82af479560db51c5548aae10260ccc9e55c20042ffe352b0bbe8e2ae167e332b05e482104185a0ebb0bd58241c3fa60e6d04df4ccae1e3617ab075d829441859352b86008360c5a4a0d4704a382d5c17ae0c37043b83a041e3a09430bf082fb41a1a0f4c9615c28a4192a1f8b0fff87e3c3f7a087d053e839f4109e0d2f062f825fc16fe08ff069487f7c1d9e2aa305f487efc157a38cb136582cfc63aa3aca9365c214465953acb86da85df4569532cb8bff85db453720bb11a65c3aec2f5617ea9c65c20041c0209ab06d58306c1636098705e48fa541d152b4b84c18f92c1a660ec3142587dc417920f1b0bd5835ac3f220b409f25c20041d162f8b0fc3839041cd6318a9925c5ffc1aa617d106b6836c410da237905f54a12e153a32c30feb884a47a892f8b87458370c1b0e17ab0bfd4ae2e1cd60b0699c5ccf94160d238b8fff825fc1dda1fde9ac5caa2c137d258b8bff839344f4a1fd298c5c2a6c1791218b8bff82db41c9a29b9079d8ea2e2f560eba9545c5ffc12da209513d283932591717ff0fbc823e41aa60c309445c28a4152a1f8b0bff87ffc3f7a0c7d053e83d2c15de0c5f04bf835fc16fe08ff069483ca418960e4b1cf18306412a630d311054e82e50ba0b5b11ee8e94a4417345314c14f02e1b560e069605c22241739340b84008250414820bc917b282ec2401709830bff82b0c19860e8b167287f4a57e70a3b04c3826d43fda0e8a96f9c28a4192a1f8b0bff8e4546bca0e4d05b482cec11760cbb06d587eac18d61fdb0ff5830ec1a0e178705d885f4c3fa60a8b041585ee416aa0d6504e285de4182933738400828a4152a09830fc587ffc1d9e3cad0fde821f418fa0a7d0fc78213c125e0d2f057783bbc18be0cdf056f825fc1afe0b7f0fbf823fc1a520f2906258392c123e0c191c61891747ac634d3129985e0c15f6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe29054a8d6941a8e0ca70414833a411d20a830bea8effe176e0cc70bcb4cffe172e0f4704134f7fe15e61f9c96ffc360c159a29ff05e18250a53ff0d8307a68218c15993eff8bc383a2a5dff0bdf06ee85f7a4dff0e2904238251c188e0d47079382adc174e0c291f6f83a0a51ff0c2913328b49241ff0c0105de830a410520a8304e082d241aba0f4c91bfc38a4109609471bb58351c2ffa0ba707078b494745e17a8973fc200415c239de933fc322415e60dc91ac782a2a44ff0801073087d841c01347f9c228b9ba48ff0f27065383a9c188e0d47066385edc181e09b704078d57a577f291f04004cefe1aae0b570bab8311c1a8e0f470bdb8303c136e1ff71aaf4fafe18020e2906c185ea4134e0ba706238351c184e0a1704a383a0414320d191277835143f660908979fc394c2f05373f8bff831441b260bb11a65820b2467f0b6f0489894fa5a7f0cc7063b8e1124a7f0c0106c1828641c320b6f059c836f419ce0ae707738311c1a8e0f470607826dc5a4a1ff7176f4e0fe10020afb05fd836ac1cd60beb053582ec410a20e0095efc360c118e36df06638304c2fc60c7704a14e77e16c20e0094efc26ac1b56176a90efc210417913edf863485ea25dbf2e6f05414db7e108e09471bb58311c1a8e0df707078b9bc5a4934df8bd485ff4745d38df840083bec1bf60bfb0bd5831ac1cd60bdb056d829ac1c020c85078482f125abf0d6d06ef4d57e1b060dbd074182a0c5cde215f8bf18304c12852e5f8bff8d97e66ca1f4e932fc39ac17f61782952fc33c41e6a2b6e912fc2a542faa099705cb8311c1e8e33af0413835c240bf0801072682934513e0f3506fa8c0a2573f0cc3055185e0a473f080104c18bf64513e0b3b079d836ac2f5609ab06bd829ec110e249f0bc1832cc13ea081d05ce83cd411120e00924fc260c170628b8944fc260c1c9a0a4d059a827d42f05371f84c185ffc13c60ae30bc14cc7e10020afb05fd836ac1cd60beb05358a47e1b620bb106e88bf927c3f0a29064a87e2c18fa0e7d07678247c137e0be907708c92a683f0ecd06d64907e18020d83050c838641c71201f87658ffbe1dfa27ee97f7c35a412a231ee93f7c280c11053bef84258211c128e0c4706a38343c1c1e38ea92f7c23f4120629ef86f685d7263df17ff0469835a415a209ec9b77cf3ac1aad26ef8bff88bbc119e0d6d069f48bbe2ffe0e6d1f674b3be1a8e0e0e9a77c303c1d9524ef86008360c14320d1904a2483be2ffe0b6d06c9838d44b15276f864a828142ffd2b6f8726898541791236f877a838027adf175306fc4b5be2f520d3104b8495be3ea20aac9cb7cef441e9a316f86a382d5a42df17fd07654f9be1b261fd29737c212c2f160b8b06e58a9be18560eca9937c2a542faa084506124b1be152a084b04b8827a4104e080307a383b2c172e0ee50bea49ebe185226651de84aebe198e0c7699d7c30041c52084704d38d6be1d0209510bd44e6be128a0b450bcc839ca435f0c0105238385c1d020cc1046082512555f0e2906c185ea4134e0da706238391c1e4e0ce7058b85f241c720f3906228b2043f4609249597c360c12e20bc70fe38311c1a8e0ec7052b82b9c10c20f39043182c325c5f0c7305c987f2a4c5f0b330bc14e8be1dfa0eca9517c7eac11761f8c9117c38a4152a0d31050a890be2f520ae50bea4a0be18020d830bff8234c128e0ca705738245c1cee0e8105cc87fc4117223e5071c85f241a261fc50be183d127d9f176d06674bb3e1e4e0c47068b49b3e47ca09429d67c28a4192a1f8b0bff87ffc3f7a087d063e829f41cfa1f8f0427834bc15de0eef062f8337c15be097f06bf82dfc11fe0d2907948312c1c963bb71dc7829b43fa60e0704838341c1b5617ab0fd582eec15f60ebb05c382a2c409e2089178b4813e13061783106283a8c4f1f0bad04df4ee3e2ffe356913474ce3e10020dc905e489ef47275358f8fc38963e1cd60a9a9cc7c23f42f51298f86d582cea631f17ff1bd287f4a7d1f08b911f28384c1285268f840083254130617ff04e98381c120e0d0706d585eac3f5609ab070d82d6c12760bbb06bd82bec190e0a1b04ad8226c11760b87054583a2c1a662df7075185e0c1a860b33076182b0c1e662bf71ffb838046b16326b040687e54133a09c90420839e27fef0801050083c84483609f11d294afde2ffe0ecf183b87db41c992df7864a8260c4f6e337705c1823cc14fe2f170bff82ac469ee1fdf05268313416da0a35144582cfa69ef08010bff83cf4137e0bad0636839b43fa20b3f1b03838047d4e09c899bbc2a5413060d830bc18350c16660ac3079987efc189a0f1f0fef87e94157a30770548822146ad63bd106a382d5c10ee0943048688aaa60ef0c9507678b0ac17d227bd06e449ede736e0a949ddbc2a542ffe0a9318ea8a76c1e4609531b5b8e6de1bd20c191eb54c6de11e60a8b06ce8db64130d36b7840085ffc4b2e17c1050085d644fae0f2104448388414fe2f37053685f4c666e0e06979bc32545e2e25370fef8f4dc666f0dab17eb48cde1e8e0db69e9bc2cec149a3a571d05494de18020a9506c185ffc1e7a2fd706d58381c2fa6088505488ef44137e0d4707368251c16ae0877059f83a04128617b5132b4bf5e17760c6d04df49f5e10020c95122b8bb5c1516375304c387e1c1a420dab073582d6c1536267d077c4bb5e13060ea30479829fc79ae0b1b06d58895a79af0c01064a82a541b0617ff06e48272417d20ecf112b836ac16760e070be98221474ae1fdf079e82a4477a20d4704a382d5c10ee0e8104a1831d44caf0e1305664e95e2ffe0b6d15f98313244af0b6b065087f44137d3457857e8e59248af0c9504c185ffc14da17d3068387eac113608bb05c38372415160be9075183b3c149a238a92cbc20042ffe2097053685f4c1c0e09070683836ac2f561fab04d58386c110e089b05c38380415160e8b1b0388f32412f0c95138b8bc5e1d9e0be916b549c5e10020c95054a8260c1b0617ff05588c41c6a8e32c7135382a2c1d16) (ReplayFast.packedGroup 6 0xc1b0bcd8396c1db60a3b059d831ec1c0e0f0704c3827ac12360b9b05ed834ec2f760a07052d82b6c14d61fd30be983a2c1a664c51070085f04a2a20f1f064282acc1de20c1d2aa883ad41b9a4d5107679714413620eb106ca8308410420bc4a6a8c300447164950aaa8c3004cca20e35076782cfc15da4951b4a08b5044f5d51518400822cc3f7e6a510fef826fc1dea17ad0fe082932cca309611ebc829341dea0b52b528c5ffca4a22e06b928d6e441c5152518600833b461d669411fbc5714617a20dd105a95314610020c01071482804130209893c489124419721f5905a98247ccd2208b30fdf926443fbe080d0bd6827449b220e812dc8c211c128e0c4706a383c9c174e0c29041485fc43f1217a8a6c8c2b6418920e0d0414821841e4e0c4707635a64610a217cca4c8c2004192a5e910726836042f025690af48c2004192a0a4106a095a4611ca1fb8b348c2004192a0c85055982f141d2a0d95364885eb4101a3f7518488a852d9230801041887e443f72178105d8512466ad217febc48c2004a1220f1906a08390444a95091841c8830412b2227f173f820c416a6080d0bd655c4618920e80b388c244c1999471186148b49418d235a4b588c360c10ee17f72988c250c171617c306c55f44612860c470bdb5b4462efa0db5074182adc1d6e0c47072387d5c15ae2c54a488c7ecc18120d8b06148203c198e0ea6af08c311c1e4d6e1186c19fe84708a0d230bc559846464a0882a308c2004192a0ef5067a838041e6a0ab3064583a2c194a17f2ae08d17842fa56c11952889ebc1a8e17f104a38329ce2827da0ac08ca9444cca0828a408c20042ffe17d30703836ac13560bbb070087f043f5977e1860082a541b060c2907938229c194e0c4707238351c108e17b705638225c1b2e0e8104a185f5477ca0bc0a2f0c260c1c9a2b9f05265a78613060beb051d82cec17620e4d06618373413696ee18fc882ec417d61feb06d587eac15f608bb04008260c2ffe0e4d0526892e41482178305d882a8c10362b8b0be959386100235e507108e452b1c317ff04699dd84110570e187148360c2ffe08d3040182ba4dc820ab935205dd862efa09ecabb0c5fe41bf209a107985ed861b060943052c88f9296c30c0106c183274113a09233ab0835a41582092d05ba5d586152a084b05e582b9412e57961863282a52b2c30e29393085ea4134e17a706238331c156e090f074182a0ce742084aab30c5df41cea089ca330c360cd8c2084aad30c38a41bee746116d25c986180209470653820a418520b891fbc5b18614660e3306c55d1861c5217f704078351c198e09b7075382a0c19d20828a830c362c171617c305b95fe86708a08b8afd0c99c418516fa1871487ea41cd20c29074188c94194d7ba1854a92e8418ca0a6ea5d0c2994152973a18fbe82c741d960c2b06c55f686c5020828aed0c5ef46c496da1871487ea4ee8175a1871482a5410960bc704138311c1e8e09a7060782e5c8c8217a8a0d0c38a44f5e0829043498a04ed43084b04138f2941e8e17cb1f3256a86108e09a7168052a8618020d8305e387f1c188e0d47042385edc15ce0f39045c836641332094305ec83a02d1432ecd06b852286100217ff06c9838d441de1fd307038241c1a0e0dab0bd587eac18b6095b0fb5822ece4421f8d0bc08288413c1432184c185ffc1b2644410fe983b0c45ca0e06b290c28a4192a09830fc585ffc1156087d063e829f43f1e092f066f835fc3efe0a7f04df82cfc5fb20cf5071a8c6dc55461782b910c200414520e79043c8264419715c21854a9c1042faa225f05cb824c41e8e4f40bc10c3a0c68fe0a82b410c28a43f160a7d0bd782bc414394021860082a541b0617ff046987d541956380105079ab041c8e0e19048c8310c2fce17771eb750f0616e60d8abee0c2a5410960a15060599902eb8309830bff8261c170e0dab0fd582bec1a0e71c18fe985f4c1d262f3ea0e0c7f7c157a1fbeaf60c260ccd820e8b054583ccc69c966c184c185ffc1dc60ce30bc15ab06181e0e0f04878311c1a8e0cc705e38251c2f4e7a80a660c339c483d74c1872382c3aa9830ab706db8311c1e8e09a704139ea0291830db50bbe832b2a1830ab7074158306152a0be53f205fd063f8e568137a0c7d441ae14f418413825c2ee830c693c40835c2ce830a290fc5821f418fa0a7d073e87e3c125e0d29079489b62fa8342410be38e5941c8e0afd0fa897602ca830a83074187ff469bd59419ae28269ad283237f0ffe8ddaae28308271e5283d1c3efa3e64bf20c3bf43f955e4199e283002dc830a9504258365c1c1e6641b7c085f528c830ecb078a85f52b4832da504cb5a9062ff209f904b185d4aa4830b1b15f982f2284836c4106005f1062ffe0d9322205b10612e20d7104988f7aaa8833c0b0be9591063f460942a220cd3ac2ffd784185f5836c2b0830d830573821dc7d1d7041854a834541a6217d519ff825c2bf0317ab078d5be061bca0ecaa7c0c30041a221fe1074059e061c1e47819d178b492f7030e29054a8211c128e0c4706a38265c5a4a7d8184b485f52bb03086706b45b6061c520a950425825a417ca216f04415e6061802084b065e88dfc1d020df106148a3fc1e4e3a45077e8311c2ffa34eeab40c38a43f8e0ba716b75ea0618020e2904b8835c412620d311ad758a061802097106b883a8411820e80a640c25b4137d7481854a833941d322440a240c23441ae17881841388cdc1d0568818600820a418520b8916a0582061c520a950425823a41e2a082907938329c188e0d470607826dcd6030ecb0fbe8220ae6030e070683836ac3f5609ab045d96802da030a9504258365c136e17d50be58320af2030de3057f5640619ea6401104a5240656ca17feb880c260cc4020a8b0745823cc166617832700c2bec17f60dab073582cec14d65a0192628817ad4030df5052652806192a0ca5057982a2ac40309870bc3836ac18d609ab057d832ec498a289eb200ca8bc1a0d440185b98e492f0031f4f0bee82b3ad003)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca706238391c1a8e084707638271c102e0b370bdb8303c10ce0e17041b833dc161e0d9704db85f54c6d20c55057f825fc87920a6d064a82a5413061f8b042585ffc194a0ea533b4835a4110648710bc882ff4125649e90419830cc1d3e089f064582854170e61e90fd5832fc1a0e3e6ea4f4c7e2c15de0b4b3574587a618020d83057682b445c5e08b1050183a0412860c4904ec8343410c16ae9851482a541b061f8b043e839f43f1e092f066f82a7c1e3e0a15048f9bda4167e0aed06768b8bc1d9e0a030fef8250c1d3a0f231b025bda62ffe0d930fe990ca410596769854a8212c1dfa08fd076582454130a39af068f58da615de0aff26b48ed12bad30dcf06b6836fa9ad30c950bff90f2414da0a05066f87e2c1a960a290fc585ffceb52087d073e87e3c125e0d7f3a34823f415fa1fbf059f8364c3fa60907068385eac3f560ebb05c382f3415160cb528a45d1a62ffe0d69243885e4480d20b3f3e9482a2ca292200b07499cca280d317ff067682bb4165a1fdf076787f2c1a660e8b04c382e1c2f0e0dab0fd5831ac13560afb0683832ec498a4da9ae0887f4aeb530a290fc585ffc12ca176504c7830bc14be7f2906b4921c42f2258a90bcf833b415da0b2d05cf82d3c3f960d3307458261c1b0e0b870bc3836ac2f561fab0635826ac15f6095b0683832ec498a5c11053c562a69c520e8b0699974a4163e08c5058c9f102fe530a95042583bf415fa0ecb0bcf824549c520c9f074582a2c19e64320b994c5ffc3fa61fcd2194cea2c120d7d29bae0826faba53098306c185ffc1a6608b3079987f2c10be0a93054e87f4c462a0e0704a1836ac1e462ee4af14c7eac1a0e2044a714dd7043f3d7629874582a2c1e665148a314c5ffc3ffe0b6d0fb6822fcde820dcea914c7dc417e217f126145f0a62ffe1fff04b6836fa98530aff2214832541d4a0f1ea214c28a43f16087d053e87efc1e3e08b307458ed9414397fc9859a8aa8abf931f8f049787efc1d9e0a7f388087f7a8f936da10be7835b4177d6bc9870988baa9793084b04db8383c7a4a0882a1e4c212c1e4e0ca71d228311c1a8e092b060791e028b930e2906cb85e5c1a8e0cc7065382edcbf4161c98714821a412d228feaf64c38a4c5920d472438831a411fa0c29045383a9c1c8e0cc7067b8203c878162c9865382bdc2fee0c2931248362a99930e29054a943241a8e0ca70414823a419d217d51dff8220aa1930e29054a8365c136e17d507748220a9e930e29358896ec41a8e0c290634921c2b693084b07658303cd4920a0ea9a4c38a41bee17f704078311c1a8e0cc704238269c166e09b70753830a410520c6938a4d5ac44fdd51498bb99e58416fe4248bf24c38a410520f2706238269c1bae0a370bd4837b43ffa08dcb524c311c1c8e0ab7079b89fbac49317f105b95092614520a9504c187e2c3ffe65890fde821f418fa0a7d0fc783bbc12fe3c0107558303c1c1e090f057f8311c1a8e0cc738f883c9c2f4e0a9f3ec482ef4197a09bd0fef829fcb5121fbebec4c30a4eb120828b6c4da20417e217a8bac4c38a4ed623e50b2c4c23fcd5120a2904c187e2c3ffe087d063e829f43f1e097f05de832f4137a17bd0fef829fc3f7e0aff2d44cbf6469c96a898fde83bbcb911728987658303c188e4cc0a144c20a45d9e0924ae44c7ffc91e2097f05148260c3f1617ff30f885e0c15f60efb05fd836ac2f560e6b059d8381c12360b7b0543829ac3fa617d304159542415fe71f10bf9831f414fa0f290fef8a3a41d120b9d067a826faaa135409041483c9c194e0c4706a38205c1a2e0b3706078365c136e49f10bf983a742ffe0a9f2d048d69419da2e06ad04c38a4152a084b0754930241d960915071285f5415ca0e84a604c212c11963feeaa04c2c248fe249f10bf983a741c520a9f0bc49cbc47ca20d4705d38365c116e09b72378973c47fde17a8a3f8c30a41e4e0c470423927c42fe61f8f04008300414521f8b063e829f4153e0b9d042483a0413020e010ffa826fa93e30aff38f8c3254194a6fd0b0f8c260c2ffe0ca3075185f4c1c0e0dab05dd913c2cde31f99074051bc610960ba706cb8383cb9e20ecab978c30041c520ec106f88b994b0815cf1871482a542f1209150bd4821a42fa944f1851487e2c18fa0e7d13c7523c6145209830fc585ffc3ffe088b22d8821f418fa0a7d073e87e3c12fe0e4b0fef915c41e460ca30751989c4b76217d32698820a41c0e0b0906d5835ec1739457184c185ffc2f064431057d827ec5fb20dab0fd587efc1cb60b3b07038296c92222d850fe983c7c93220cb91c78826e45d0a0eceb138c3c8c1de66b113ed896ec414fe0d470614820a4174e56b0bc38c351c128e6280b438ce1141e714871854a8212c1b2e09b7070785f54564a0882b7d8c2f1c95420c470bdb8e112cf630c292b58820a2f763384505c556ec61b060f2707538311c198e17b7040794c42fb630d8304238231c188e0cc706fb831dca62145b18fff9d8c492620d4705d38365c1a6e08b704db9e2c4185208293d58825faed631789321855ac618020e2906249d0c2f5630c01071482a54109659310676942c41d020b89062485ea499630c6904348220c2faa44b184958280af1630ea735988331c2fc6080f05c5542c61c520a950425830a41052080906f885ea411d20ce90bea8220cb66317cb06fe5acc61b060f2707538311c198e17b704078250c18260b8aa698c260c2ffe443105f98328ca8820c86ac98c38a448fe4710a498c360c108e08c706238331c1bee0c7710af82e2a9c630eed1de85d8c62fee6b110bf182e2a8c630c0107148303c1c1e090f06238351c198e0f2704a385e9c185208293a18c3a043f12643186f885ea2886309830fc585ffc2f066031057d820aca881603184c185e0c13e63bab077d5bf4610020a29064a8260c3f1617ff0fff87dcc19e60af30bc1829fc15f60efb04fd837ec17f61fbd043e831f414fa0e7d0fc783bbc12fe0b7f047f834a41e520c4b065e836ac2f561fab0635839ac17d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd83042583b2cb38a0efd0480837c41e620d6905608334419820ab92d9283374ec0a08cd06f68250c153a0c630bd1829cc17f20e853fac56c96129a08b8b592c30041b06084b0bff8234c14560ecb077e8220c14ba095d3092837c41ad20ad104a882b0413da08cd3b0299102c24b42253e029f8962fe24b60af12c30041b06084b07659671413fa0d6929c2833044d9d6a258607918c4188e0c493112c3c9c10514225877e92f14a84a082904539d304f049542586008312416ba72b8bc12c30041b060f27045382a9c87920c47072383d1c19da0847042b85d5c1d020e0d3b028250c3eea1fa3046652f161b0617f106148229c154e0e4707a3820dc161e0ee729c28250c3f460b63079c567161802084b3c42820a41e4e08a7065382a9c188e0e4706a383d1c108e09e705f38205c152e1f57051b82cdc16ee0c0f043382d9c1c2e0857056b820dc161e1fc704eb83b9c2eae0e81076597d143f160cdf057f8352c9a895f4584c187e2c2ffe1fff058983c4c13fe43c92f22829b4191a0e0d07699d3e41a0e17ed0fd5833ec1a794d4585778360c3ffe45852f22830fc187a087f0bf8827f4a70a094306868300c15b95e4586008360c2ffe08d3077e90f24b88a0d690bf89d3e41a1a0da104a1829c4462a4c0504f65711618020e2906c185ffc11a61fa93ec282ae48f0a74f90686836843f4209430ba982fe4112a42890742831cc3f960e23046251e16a70a7b61053982a743f9608ad05ba54e16462a0873054e50e1614e60b44bec2c5ffc11a60ed10ba8827b2eb0b17ff072982bd41759458585148260c1b061f8b0bff87ffc191a0e0d3a7c85fb42fe209fd069e835a43ef608fb0bc8836ac2f560afb075d821f41cfa097f37d09d81419da0a6d04a182cfc105a0f231d98512163f6a0942bc42c30041c520d83042587ffc18920a490740918c4108e0a4704a39c9441d960c4707238351c1e4e0ce70fcb8355c156e0d0f074b830a4112a0c692082837fc10fe0c3d061f9841412860e13045c8388c1a461fcab082c3b6474e1410584418b4941aba7c05067696812ec0b0d83118a823342f860bc3306056816e40a2315070982332e40b0d8304a187dd4102608ccbe02c2bfc3f7e0c3d0fef530161726341eba02c212c14565804b202c3004132e38b106cb56016152a084b25fc820a41e4e0ca706238351c1bae0a3706cb826dc2faa092b046e837b4768a08fd044152fe618020e290fff831241d02084739288311cd3f20f27055b8357418520c690441825fad3f30c01054a8212ce9f20c4707938265c105217d50624824ac1d020a4705a39c9441c8e0f47071b85f5c53dd52f98600837dc101e0c4706638211c1d4e3f30ba7cc3004108e0dd7051b83a041bda0c49066e523e61b060a0b2dac9ede4128540f98bdb821dc18ee0c4706a38331c1e4e0ba7046399ec2f6f30eb33eec8362ad6f30d830425828ac12565bb105c58218c15b95d7986c1820a4aa727d110793555e6568a1fbeb2bcdf8648af33b45060082a54ab72090106f8830a41e4e08a7065383a9c188e0e4706a38331c138e0b370bdb8303c10ce0b0f0fe38365c13ae09b7040785f54879258793ddc5d1e614521f8b043e839f4ded20b3eac3cc38a4152a084b0465907643fe60b1524389e2c41cd20afd33dc832c414e167b98bff8234c13d97bb986c18212c1d960efd06b48cebcfb726db904a15f6e61d6636c50fe55b6e698120a0b3c588c7baab73084b3dec946e4119641d90ff997b2417e27318a8dcd50e4fd725538a0dcdb4e42f397eb984259eae47ca20a4906a3822dc136e0e0f100f5eae6ae7240b9077e90ae295733e2506c15cae61d020883315ccd714108d42b9a25c83124738a1fe33e1c8220c1e8e0cb70501512e618020e812c5cc211c118e0c4706638339c1bee40d8a05cc212cc2b20ecb0bf88303cbc220c28ab9cc212c17e20c2907938229c188e0e47040b8303c1c2e09850765836cc16896d3986bd836ac18f57539932f829aaaa730c010425820a41e4e0ca707538311c1a8e0cc704238375c146e0b370607826dc101e0e81076583bf411060a030505988e41b1609b306f6588e614160d0d066e5f0e618020b47077383a0417b20f38aa1cc360c12867a590bdb87edc10ee0c77077e8311c1c8e0d47066383c9c156e0f3705d38231c1852714904145ef661b061f8320ec9e9641d660efd3eec94d241b157dd9adac8db143f963bef068782c3c1e1e0c4707238351c134e0ef704539f6248eb20c28a0ecc38a4152a084b046593d2414560c2b0bea8365c2f2e0d4706638329c176e0c2906348220a85b30e29054a917242faa43c90614831a45a4a44d986a39e36615ce087733ac5a366132e0d9706238351c2f6e5758a06cc31dcca317f59a14482252beb30aa7075383d1c198e7518abacc2b9cceb317f7328c51d66105256b1078556d6618020df704078311c198e0847077b83a9c1d0208290624821241e15555985c587fdc1e8e0ee7079c565662fc60b8b0fb1837dc188e0a76b0acc360c10960ecb3d2c8303c1c1e1f8306238351c11ee4400bd2cc300410960ecb06078283c1c1e0c4707238351c1e4e09f704a38f944cb326b10b22cc7ffc14da6e99242c9f0a4187d485986c18212cef3217e33ccc828ac1ac60ecb1b7783332ef330c0106c18212c12860c133ccc828ac1d960c0f05078383c188e0e4706a383c9c13ee09471f28996661052571107855e666180278b105c5924c410521ff7074085e841e8e175706665ba6618020d830fff9f0a4187e5c99068782c3c188e0e47042382fdc1d025119278c8250ab9330c0106c194264128617e3278c83a04108e493106238358c1aae0ccca84cc304ca23223150ffb82b341e8e1756a78cc5ffc3ffe090d0bf18333416ae0d470fe392c661ae25d68b98cc30a4a6330f27055383a9c188e0f47066385edcea330ee70407994661b063845370882e2c1e720b6304a15c46615821f74a88cc3acc1826178aa08cc358c11997e19864a82a543ffe5229061483c9c114e) (ReplayFast.packedGroup 6 0x17ff04c385e1c1b560c6b057d823ac19761f8d0526834d4126a09e10bc18308411e60e531ba950936971a4f15066f829fc909a644d06bf97f22c89b0aed1ad2960444f5e39653c3852136145209830fc587f7c10fa0c7d053e87e3c1afe1fbf059f8bf641c6a2aa32dc6c5e0c13ea31b6a5c6c30041c52718d062383c9c185208290fb887e24189217a905d38351c128e0e810ff89f0148851718d87148269c14ce490d0bd45fa36192a0c5507528329415de0c01071482a5410961f8f066f835fc3fbe1fbf3e0283c7c153e274106a382e9c12ce0d97069b8383c6b4a17a9248685e241c2a0a7f041485f541e4e08a707728311c1c8e0ecb25e48211c1a2e0ac704019bdd4f21a09e90576834b4145a0ecf04df8c54ce6022095074082cc4123d790d86008c9bc3fe22580a486c30041b061f890ffe820a4fc920f2706238295c1bae0a37077b837b43eba0d633906836841e19720d854a827a47b8a7f74a106c2414f2c97c0daf7a8d6941a8e0947071382c9c194e0c5704ab82d5c185208293dfa9403618020e2904049c9841d0217a90bd08269c1e9a0c47068e94302f7eb0c0107149b7d48bea0e81068482e242f522a65052296102dbeb45f506008360c1d0217a13f0a517d61802090104e08a7fc1e9a088d0fc482924ad625941107f57bd614da0ced077697dd2edeb5115221455bd62fea0bacb37ac212c181262f53930913d41a8e17cb064b85f92c5eb0e290bd48269c1b4e0c47072383c5c156e0f37347a513d61c520ce933089c982d1eb084b060485f9411961f7d13f7503d68962084abfbac385416155f7593b799dd2deeb5b31042553dd6680a0d532a2082eeaceeb0c950bff82bfc11567964b5bac38a4192a17ff0754951541e5608ab04aa9fd54768a7175057f555d61c52086904b4829a49969597586c182f0c1c4608b8b8bad0b54c66a5f3506bf824bc3fbe0a29065492ed4f4ea5f590614519d6d4020e00bd3ac38a41b061f7106f885fc410d27bd904a183c8cb8eb0a2904c187e2c10fa0c7d053e839f415de0cdf0fbf829fc3f7e557917ec85e0c166a0c1d063d839ec1b561fab04d5835ec137628b9104483b3a976b0e2906c19a894dbca48b5054a8212c18520f2704538329c1d4e0c4707238351c198e084704e3828dc10ce0b0f0fe38275c136e080f36c085f54956a0efd07659ade418925878a55ac3004109608832438824acfb7270652b88975e2996b0c2904538329c1c8e0d470433826dcdb020d68a45ac37c410d27bd9297c8250c14167bb0af9ac38a4152a084b0bdb87edc81f20c47072383c9c132e0ab7079b932c4185163358676978d42f6e1fb7043b831dc188e0e4706a38331c1e4e0997049b82adc1e6e0ba70463830a4f5620828af1ac2a54f7aa0f2704538329c154e0ea73c588311c1c8e0d4707a38331c166e0c0f04338215c1b2e09b70bab8203cd06a17d53e6a837c4ffa96835871482a541096096905f28a9bc11057fd587148212c18d208690441921c4185648f926045ef561c520d830614820a41be20c690bf8821a4f7b209430bf19a754188e1f9706ab837dc3eea411905c55a7561802084b04238269c166e56b1074082e842f427ad504418280c1c560c2b2cac5eb561d6e09b707238351c10ae0b570fba8233285ab61c9216c5f35618020a9506c18212c2eaa0a2b07659446412864ab906b185f8c13660dcb04669c4641ad17f558fff829b498aa0dff24aa830fce6320c01071482a541be20c69043487ea4d1b217d5322c85edc18ee0c47066383c9c1aae08c7041483a042f426710a4aac38a4152a17ff0fff82db43eda7a95045f8373c178e1fc7041387d44188e0d4707a385edc194e0b970614837c418d20869322c85f5298ab61c9216c9cc52a8ab0e29064a82a54109617ff204a821a412d20ae505f2829a418520f2704538329c154e0ea706238391c1a8e0f4706638375c2f6e0c0f04338215c106e0cf70fe3826dc1dce080f07659ba54140a17ff0fff9865414da61c9258c586563ffe097f270a98722bd2b0d9317bc5ba56ad2a6d811da25da56aec20c00ab4ac7ffc17da5a9504bf5ea5614da4628ad4ac212cc39208830536830acc12a5095278a8337c192a0aef06bf87dfc15fe1fdf0fdf83c7c1d4a6521057697f22a12b506106c158256ca327e24a04ad95e48af25615258a8ed129e2b4715073f85f7c187a17bea38adac54127e09dd063f5ac562fba2efea58ad3454a2297315854a85ffc14da45c90bea90f248f920c28a68ac5fc411fa0c2907938329c188e0d47059b826dc98124870a88ac2bfc14fe0ddd0fdf5f856199a0f4d0fe187dd29c2b0ced3b0ac3bb4f2c95615854a87ffc1d3a40f935129819418920a4922f29b7942faa097f042594f941be20c2904538329c1c8e0d470433820dc136e5be537f283bf411fa0ecb051590792dfcb0c0106b48220c15820b5d072e8227483c95be5842592594e0ca0a2b076554f96109674052ce283b2c1dfa5424b6f2c365cc80a0d4706f88329c185145e5876b8275c188e0d4704238269c194e56b1061450796f3020ced37b28212c2ffe08d30765967141dfa0df1061483c9c114e0ca705538311c1c8e0d4707a38205c10ce0977067b82c3c136e175704c2835a411060cd110d783574ec0a0c5306b987f2adecb0a9504258232c162a740506f8830a41e4e0ca705538311c1a8e0f470fb38375c146e48710773897bc141a094d0bec83ce2f2cb7479059f831441d9d49658425999941196740506f8830a4194e0d471da2921c411fa7c04b332c212c3ffe0ecb2ce2837c4185208a7065382a9c1c8e0d4707a38219c106e0b0f04eb83b9ce0ca0dff061f97894187a087eb832d0f241dfa2feeb032c2a54109617ff0469820a41e4e08a7065382a9c188e0e4706a383d1c138e09e705f38205c152e0dd7051b8219c10ae0837067b82c3c1b2e09d704db83b9c2eae17d51da290f24d64a5aa50765967141dfa0df106b482b4412a242a504f656a96109608cb0495921c411ba08fd06f650a961802))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a7d857a85e0ab4fb3b15353eca44413554a7da5e485ea2e4fb3845275e549f61c520a950468839c41a620ecd0bd48279415fa0d690741826b4155a1793070e85dd2e0fb6b753bd6541f6df624480b03ec360cd63a0e13059182b32df7b0e53057a87eb2ef7b549d061455ef6d6ea7c0cb3dec351c128e43bcbddec30041c1e6ac106a3824442fc224c2b1ded5874150543bd86008378414220e80b6dec394c137d4dbd857a9d614149a298f05dd516f6b73a17a8bcdec260c2ffe0cf518c78293413260b3b06d582eec15f66ebdbac285e0a9d7b0b8b3b5ed00f42f1556bd85c595f742f1546bd9a028cde441295abd854a85ffc11c60de305718dc7c15fe0afb077d82fec1d560a6506d585eac1cd60beb055d831ec1c0e17bb05bd82a1c14d64bdd0bd7820642f7a633d0442834141d9e7b3d96028247ab67b17ff06c9831441059733d8bff8364c1799633d8600838a49fba0d4705d38383cc47a4f81298c820a418520b090fb895ac414fe7e3d360e955e2827b17f13a0e5f8f61002179d05ce85dcc131a0df505c5830741c021ff70fdf826041e8e7c39350e588f6108e08c706238331c1bee0c7705c585e2c2ee657dd069987efc807a0a7f2abc83674131a081ca01ec360c1096080b050596db29fbb094727c09e362afbb0d83042582ecc136609430ff983b2a97bb3b152cee5cf7611061ffd0bfe85ea41d966d8104d9895929bbb0d83043b85fdc1716178b050589112b3bb0a950bff83ae4f1ba4cdd076783064f5ba0b3f06c991d7417a61fbf052983af4e6b97add8576826fcf6ba4add876e822f414fe0cf505ce8367419120df2b66ec2224fad94cdd84008e394aeba64dd870082f44137d78dd854a822141a0a0ecf35ae8247aa1bb0cf1060e58376192a0c8906e4827241b2a0cf105788e37aaebb0c9505f4899128ebb0e3505e65ed766dbe5e412a2e5ad76192a0be915df5cd76152a084b0bff82f34105a098d071a85e4418a21fbf076783064110a425d2f208211c148e09471b6f8311c1c8e0d470438837dc2fce0de70707826fc2f160ab906a9826cc123e0ecb058a85fe284bb78d906a387f1c14e209d10bd6826faa8bb44d91de859176ed2a09e5055c5e1762e9e0eed0baf5a176152a084b346c85f5417ca0ecb060798a741c1d6f9d96e283a0a9f3b756d079c5de7615ce4c9cabcec2b641db2796ca3cec2f24bf020a7aadced9e0410956b9d871482a542ffe08d305d387f9c3eee17a90ba9834541bf1759d871482a54174e1fe70bd4834541a6217f8a4cec37dc101e0c4706638211c134e0ea733d85ba76d44a3800a74ec231c575e0942ab4edbec41aa20a70a34ec360c12863845076c95562953b0ce905015ca76134e0ba7314ec311c1a8e5c9cbe4edd27418515c9d8673837dc993b0877328c5d276db120e28aa4ec38a4e4c217f10bd45e2768fda0d47065385fdcefd9709d84859ac42a13b0d4704a393e02813b0e290fbe8220c3ffa17a90bf8955d4a709671d865382d5cffd97b1d844e839743f916b1d86008360c128e0ae705ab821dc128629ff040983334121a17630740837041671791d864a83b2414aa09c8a48ec5ffc1636089b064d836ac3f560c6b057d8341c19764da8ab0ec38a499da084aa30ec2214d6ea644cad0ec3a44bbd96a1d8600838a4d6225bb106a3820a418520ba7360ec5fc41012741d8bd482e241d01641d86c19fdb4d03a448505665a076180229ff3fb6821d4199a401d848683a02ffdb6eed0614820a42fe2500cbbf6c30a42fe25960b3f6dfdb42f1547ed87148212c174e09b707078b49415061f7d047e953b2fbdb6eed2ef6c38a448fe33bf2b76830a410520d4705d3826dc5a4a0a830634833a42f5161ed85068383412860c7507405bbb618020811058883a02addb08770bfb9e3b28ddb09433d76c38a4109617b7043b8311c1a8e0ab705d38383c5a4a0a832676c2bf419fa54ed9e9285ea2c9db17e1048883a02f1db0d833fb69d8c42f160ccd05668358c12460942bfb6c857c1b055f6d84c182a2c1d1608f3131755db61b06084b07058302cb6db0943075983b2a96db636d06d7820f42f7d636d86ee838f4175d7d6d867883802badb0c9505f48b4541b91756d86008360c1bb209d93cb6d9bc41285596dbe0693eb414da35a506a38251c194e0c290414949b41c520a950bff85d5411d2646d0bd487db42eda2a6504ef549b61c520a95363685f54d0025a40b636d06842ffe490116af87d3ac8db0e29054a85ffc2eaa08e90bd48269c54ca0c4705e398a043e9e0b6d046753eb615fe77ad864a85ffc1156654d29d682bbc3fbe0a7f0bee952b2a75b0c0107148212c81f26a2539289d2b41e4e0ca706238351c134e0a67051b8223c13ae09b71ad285ea43f121ffd30408220c13d21f7d076594ab4b1c20e310fd883a0410125caca956c360c1a160d2b073182b72b95b0d8304a1835d4efc174ad947c83002a95b1f7f2e6687f7c19be0a2905548300414520e29064a82a543f1617ff043e831f414fa0e7d0497835fc9f9a644d0bbe83b3c120a7fcd271685ea4134e0da705d38311c1c8e0d4707938265c156e0f3704a3830a410520883040483a04189266f53716d03d42fa94e2d854a8212ce4c24cc9227a8351c2eaa082906f387f9c136e1f7725e483c9c114e088305e58311c1c8e09bf0ffe9c3841bae0837053f82fb4123e0f1d051a96402ff9b0e29054a9ef34e5994fcd864a85ffc167e41cd210683b3af79b0c0104d382e9c188e0d4707938251ce9020c29041483c7c10120b093b1483a047ca20987062482a7c1b560a7f06bd82bcc2f3941cdb608826fc192a17ff05028364ceb821fd305458241ca29217ab075d88222e59b17a93930933241a8e0de525e457336192a0c5507528329419be092f0514838a4152a1f8b042582a7c10fa0c7d073e87e3c1afe0f1f13a08351c174e096706cb8383c2f521789070a85f541dca0ecb25e48200c2efa09e93cb2888bc4cd2091eb2a6c7e2c125e0d4b3f4682bbc8499494d867a820041306) (ReplayFast.packedGroup 6 0x5c53a629833b4167d4c5385bf83004152a0d8327c987f54106a0b8f051787d7c1d5e081939318351c16ae0e9107a653e4e152a4b93040c87f3c155e09af054792a4c7a894b93b6499a04c18020e29054a8360c109674130bc783404160209a906d497c4c151d5993871482a541096097d06be8313c165e09ef076f85dfc19fe0f3f0fd7833b41cca0b03055b9ff8c136d4a9384d382e9c188e0d4706ab8251cb927087738b15b24e18020e29054a8320415020b710bb882ea4115e0caf071787f3c19da0e65123f87f22be270e6519df891fc1d2209132d71820a418526ae306668351c116e09b707078b49415060cfd1737835741d960df705fb87fdc81ea0c2b06238391c1e8e0927068b8295c144e0ee705a4822341a121763059c8311414497a138732919841bee17f706238351c108e09b7377683a0c15fa5a60a609c399480c57413854a9e04c135e0e652d0e5e04ef5da7f6d21f15a04e152a1f6f0557833b41cca0e91119f5ff8e188e0d4704239bbb4b5c577e3a7ee9a364e53a7d7d2c5c8351c10520c29069b822dc136e7ab0a1f1d758cb9c57de3860082a541b060ca7047382b9c10ee17f73bce9ac44105209430bc5834141a460b3905d0820942fb16ee386ea8e004181e0e0f3371c311c1a8e0d57223156b8e16ae56ecb571c5df41b6a0e8305668c5bc136d42e38bfe87ff48b795ce386769ebb4e4c66d6306a382d5c82c544e3842585e2c171609b315375238e1c52084b0bfe87ff41d9617a904d998302dec70a75078e53d8e108e094704639f6c4188e0d470663837dc1c1e0c773b5e54d8e2efa6f9d3cbe50d8e2efa0db5078e5758eccc66d6384a38ddac1a8e0ba70707958745a497963a4b182a52b2c70db516ff9b44292c708653e4e5c58e1b06666335e49058e18020d83056683334176a17b52b31d007412856663a431830028cc70c9506d2824f45be56a63871482e9c94f9726385d3826dc1c1e63bd16925f18e109609b707079ac0298c73bd13a31c351ca8c70b5722315918ec9da0c00a231d81f4b08178638bff8364c18a21fcca431c30441e220e80a831d3bf49f016063adce8d69280c72bdf3ef65fe8e156e09b706238351c134e57a386539780acf470cdf05779768af74709a705d385e9c188e0d470663837dc10ee090f3cbe5768e3ffe097f26d1c28a4192a1f8b0bff87ef410fa0c7d053e839f41e96084f0497834bc1dde0c5f056f82dfc11fe0d2906259b48c165608ab057f91c8cc0460a9506309528ce1460819060c85ebc1dc20eceaa51c2a54f146088507675e28e498a58a384d5836ac15765b3cb851c2a54de460ee10bd785ef41cca49fcb791c260ccf860a950bd783994ea054723854a824d443166b4321e1831841d9e17af060c83994110a7502b691c32542ffe4a23351183814c2460e93049a8862c3fa62e7f2891cb6541c0d612384c185ffcc0462e7f04d5829ac1b560e6b070382fec2fa66dbd0bc15a88e81866822a511c3254152a17ff06f482064183217af076790f0c120a0ee13ae1924741b4a0aa53ce15a08ee18617af21e195f0cc04709833be182cec1b560bbb057d94f0aef876d7d04df55f0e130667c39d8a82eac14d617ab073585eec17f653c38bc19d614137d43c38bff83a4c126a218b2d3e82f32eb870c950bff8241417d24382bce1c5ffcd5860e35069a9bb0c149a6b8306d58381cd3c21fd2b761c2cec11760dab0fd59ae0c3fd6318f06e682ec2d587080107268d79416760f3b06d585eac13560a1b075d829ec110e6991065983804103a0e2104f89e472e1870a9507a483194de8540c3854a82014110a7964b7a1c32542ffe7d43055890832ce87081d11b283ceaf6870f270bd39780ad68717ff0749824d443160bcd353e89312fa870c950bff83b3c11227503057f9b90c1d26093510c582f341d7617ab079d99c0c180a0c552f818feaadc870c9504c19310c18aa17950752832941e3e0a9f3041826f4197a1fbf053f8bf642f0625d924505310eef06707d1c008303c1c1e090f35128311c1a8e0cc704df829fc1e4e17a724a69f62494020a9ebbc1c260c137a0cbd0fdf829fc5fb25b8cb5c1c2004130609ab057d91bf2c70721df05d850e0e10026183059d822ec19760dab0fd5831ac13561feb064d8e39417620dc904288b3aac30709830bff83934149a6d7d28be838d41a6a2bed04d598a0c558a0dab05518381cd3c20dd2b141c260c13ea753924be5720e130617ff059d822ec19760dab0fd5831ac15f60d070bc385e0c432a17d2b041dc1f44e822cef1c0057c0e152a09bd383e82aac9c055703a77e97902ce0708010fc69cca41b020a21308152c0e1d7a545cb981c30041c520d7104b8838c41d4217a90fd485f22ea070a95075585ef49fba68d9394e962e4bffa4afcb881c3004af3a0d82b081c200413c229df07005780e137a77bcb701cf3ac178d4e038600838a41b06380106078383c121e0c4706a38331c178e0f27067387f5c11ee17a706148907c2fe2549d060485ea43faa0c3504218387c1a62097304b88340c1e395ffd87148212c12fa0d7d0627827bc1dbe177f067f8273c11060ab704db8311c1a8e08472f209e362dbfb0c010714820a4185250b1209e517f614e23b253c6c567f610ee384526ee527f69fba58b9394e9abf2c3fb0d153870507f61c520a95075482794dc594efd84a38b3bca9f956fd84eb827b48fd946fd8bc182fd41c015afd869083802d5fb68d9257ec351c1a6e09b70600838a49f027d7d35ba820a4a162741caa7ec211c118e0c470663837dc18ee797ca47ec37dc18ee727ca87ec38a41096177d39ee5fdf610020e4d05268290446dd777d84c182eac14d617ab073585eec17f65d7ca5bec20041c9a0a4d045a88dba86fb0bbb0bd65f5f62f7a5318aebedd9f42f056d7d84008260c1c9a0a4d049a834d4acf9797d875e8e114ad79697dabee82e2a92fb08011d8a919d2a2fb08011d8a83934149a0935069a8afb41c01767db7de85ffaacfb0ef5233e599f6d6ea596ca33ec2bd45051)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1eafb5c5ebc192a0da5045282a945f2a756b39b582b7c15fe0eef22995cdae18020e290780822041b220b9107279d32c1ce1756b842782bfc1e3e0ebd045e82b7c1dde726b3995969ac1c225e413b958211c148e0afd06238391c156e0f37207a8320ab4d7507d25d99bc2cee55726b871482a54e0d6446b2f208211c128e0c4706a38265c174e242ea235c38a4a0fa4bb337859f8ac2f51706b871483aa4af5669b3283e87da4976672ab1475914aaaf570a95042583844bc82084705238251c188e0e4706a382f1c3f4e0ce704cb87e5c19ae0ab706fb82c5c2eee0c8f070785f541dca0ce52fe59c4ac1d960e710401834c4153e0d830bff8234c18160d2b06928258c3ea572ab871482a54ee567e2b319585ea419d21f6934d997904108e094706238351c178e1fa706738265c3f2e0cd7055b837dcda025fcb0bea5dcae18020a950baa9ccac7d7e0be134d982684f8e5732b854a83854153d632b871482a54fc5617a922958311c132e17d507729c4aa8a57084705338303ca2165e4116375c4ae178e0d670673837dca4557e2b854a8269c174e0c4706a38359c19ce099706fb8251c10ee17d52f20940aaa4570c0115d28212c148e094704638391c1a8e0cc707338383c18ee0ecb0401827a42f62502bac399fe84708a67b3164057f2e1802084b29e583a04148e094707238351c1a4e0e0f04a490f2c1d9553cb860083a8474c943cb8600838a42ffe08d3067487da412e20aa107408291c128e08c707238351c198e0d27073385f9c2eee0c8f05d38379c11ae0c7706a494ccc708a0c0b04c5834ac1c8a1f5306ec824e2f9970a2906548213c1a5e60caba65c2f1c3f8e082706238351c1e8e17b7060785fdc1b6e7820b065c32542ffe0a050fde828a415520a953a2582cac1daa0dd50755832ac1556714b06308317cd2963c01056f9b52e1c520c0f04878ffac188e0cc705e385e9cec65694b85f79ed4a929717f106b45c52e125e0eef062f82b7c16fe08ff1e0082bfc181e0e0f04878311c1a8e0cc705e383c9c128e17a72f20900847fd6091f39818eb3c2f5d744b8514832543f1617ff043e831f414fa092f07778317c15be0b7f047f92e2cfa1617af0bde826f415fe1fbf04559ff2499027782a5c5c3004192a0a950bff9b58c99a67aed06a38329c15ce7a8b06308221492667fd33f8582bf41e5a0b511cb283a0412e209a1075093ecce5a60aff0bd7822ac66e57a8b860082a54110a5e4124999ff4cfe160afd048f82d4472ca0e8104b883a84134272d327d985ebc192a17ff057f822ac759d608b852692df4f4f97f0b86b88d15c92656f0b8fa8835c4178e17c706238391c3eae0857056b83b341b060afd0fa892ccc4add7d0b851482aa415de0d7f2a855d42ea2460dd2aa85c28a419521f8b06a59fbcc82161fdea485c2d443ea2510b860096a841c51410b8514832543f1617ff063e839f4125e0cdf06258392c15fe08ab27f9907cca8161fbf04df85ffc12da4dbd150a82cd473c5540b84c185ffc167a0a7f04df825b419ea0a4d18c7832ecb9060c6b04618fbfadfe73acf048f53fce130617ff1d8a826ac14d60dab07358381c1e0e098705fd82a2c1d1645f3053f97db4bd820ab30461932043fa545f384c185ffc167a1fbf059985e0c19464c810be9507ce139a5932bf79c28a411160ebd045e822a414521f8b043e831f414fa0e7d066f8392c3fbe1fbf053f94dcce1e63b1505d585eac2f760b7b05439e3ce137e17ff04b69d61495b970f38bff96dccbee66e72a079c33c48f3a4e72afb9c200416760f3b06d585eac13560a7b273983802b6e7088906fa83724af660b9ca9b9d59cccae6088906fa82e741af60dab059d948cc137d6573840085ffcfce60dab04d5838049ce60a7b0bd583cecdce57e738bff82cecdce74c81102f539ce19e20f35060e559ce15920cc91d8a826ac17560dab0bd5831ec16f60c1d06c682e72f8e70e29283e961cc188e09a70bdb85ea49f661f513450561ce178e0d670673835c41c720f390fa88284c3fc62c81052c53ece152a0a65343855ece6db20b1ab3d9c360c3f060b63052c8391413154bb385a8835c4178e17c70fe38311c1c8e0d470fab85edc15ae0977057383b3491667fa0b4d9c30041b060971283e82f1c2f8e1fc706238391c1a8e08470fab85edc112e0ad704bb82b9c1d9a38453fd083ce491660e8105ec8250c2f325975059183ab4195a1f51067e85f94eb4148b3860085ffc11a60b511b7283704155a0ead067e8214aee670a9504898299417154733854a8375470026e03073852cce2eea0a2304d654ccea4fa0d31055c827a413f20cd906a4534ce91820ad72a99ca3141d0565338bfb94d8a8a677aed1c229ed72b26717ff05b699e8a92670e2907418828c156e0db7062383d1c134e08273b19c25c41ae20e31184a518ce128e0ae7043b9fe84708a7103079c548ce2ffe096d077a82932f8670801053c8310410f14c3387148212c117a6540b219c2a4416dd443387148212c174e09b71ea2825f41afa0b02b019c2a5418ca7cd2bfe9def4ca982424121699da82efa70c0106c182b34c3da0cccbde9d0904fa826da11cb252f4e152a6dd304ea8375419aa735305bf91d4adba70b7f071482a5410965ed304be835f4a3a67353078183b54b9a551d3854a82f5415aa5cd3058157b4e152a56d3056a95d4c7a8956d3854a8360c8ea654d3076a8204c1c2646ecb969c2a5410320c65041450b4e15fa0e82be69d794caf795cd3ba31826dad9a70b572e495334e1c1e7752ba69d3a741d0154d3ae719b58c70020c0f07078311c1a8e0d57043b9058ac1a70f4d06ab82d5c188e0d4706079dd4e70027262aba9c269ccdc60ba6a3a9db58ce2a57b538425835bc13de1fef39445cd4e1c52084b04be835f413de177f067f83cfc11060ced055b826dc188e0d47042385edcfca57153af299c98cf5da0d473f29c2d5ce2c55e53b77182a52dca70a9507559664c18be0a9506c19714c14860e430527832bc157e0c6f067682064f425) (ReplayFast.packedGroup 6 0x52c70ba78253c6cbe22ef38b18233aa58f17ff06b687db4152a0c65046f823bcfe8d74c7860082a541b06779d07828e114fbc60b8b0fc182d8c16720ec1052c5fd1ede8e6eed06ef5bd1e1bbe475313775dd1e10020bb12cad836c28e8f1f8b3f4382c941a960c950bff95a1cfa8e4347bbad83b3afa8f0c9504c187e2c2ffe4147058983c4c1e5e0bcf04378374cc10e0be907038b654e7f5414784979391c1d9d5e47ae71833b48c8d4e478bd78325417d27a4704df5191ef5da7f6cbd23c32542ffe73872923822acbb355247851482a5413061f8b063e839f41dde0adf25d082bfc970e0b3f3ae082a2c1d1617a50fd282a7c1e3e0cf3079985e0c15f60bfb1c1f836ac1cd60f09058d829acbad94b87b37d9536ae70f0c61168a83b8413560a6b06d5839ac1c0e0bfb24c383bbc15be1fdf059f9a61e19da56d2a4c3c3254152a17ff3843822acdb357e87a85d829b4fa0e092f31435da1ecd0e0a94ab43c24141d9d668786829e364d1b26dfb06a39dccc1bce0e0f3d8358a1e2f5e0a290fc5821f41cfa0ecf168a83b8413561fdf06d5833b415764887ad9e82cfae10f098338e085ffac10f0c9504c187e2c2ffe0b13078982f3c10de09053a858b452f60f0a95066c82854fb820c0b070582ae4d0ba6b9cbe83c32542ffe0a053a835341ec1160982ba83c28a41152650786bf87dfc15be0c953403829541caa6106a883d681c2ffd6107851487e2c2ffe0c7d073e83b3c880e1fdf04df9bb84f80e5a0784d5829ac1b560e6b059d8381c17f64da8be03c2004c00e0e01059d82f441dea0dab21be5101e19da7964bc03c2dbc19da1f6eb403c3bbca00e0eceb803d366c92615007abfd85ebac00f09833fbe92df4149a0bb1057a88b9417d557fb864a82fa4d3f547fb840082ec41b62085105e883802e7f70d07058387eac1cd6089b040d9e7eadbf70df70ffb8311c1e8e17b707739d46af3f70dc933ad82f22d3f70a29064a87e2c2ffe087d063e829f41cfa62fb057f822acf2ca66fb84c1833b4137e1fdf295d936f48cc6200b0bc158bee18020e29054a8260c1b06707b1ca29576c19da09bf0fef94aec7c3e4dbd0bc1834141a8672bb1c928fe143f7e0d47277e85df41bce1fe706cb822dc3eee0e0f07878220c90f617a9343d9c9ec1b160df705fb87fdc188e0e4707a38205c2f6e0b67070b83b9c708a0943234e83b6412720f4107408296415420ae507049a56c90e2098521c25c9ee1b06084b341a830ac90e20a030fe58282c14ba0e2d04a183c742f6e0c470feb5a1eea1fa41fca43dd87f41529707bb03d833b4abb5607b860082a5413060d830fef9d36c137e3e1f26de83414a576178306a19caec3f7e177d277e826cc8d760d470573821dc2fee78d904a18e114f2fa0ed905c593774141e0939053187fcc1c8e0f412da485f9c1d020d15059887fe28d770dc706f387f9c136e0e0f365d5caee166a7ddaa95dc2bec17f60dab0735829acd9356cbb854a8212c2efa09b325e48220c90e26a630765838ac2eaa645ca85dc28a4192a1f8b0bff83bbc10fa0c7d053e839f4125e0adf06bf87dfc18960e4b076785ebc120a0be92b6d8222ccbb6613b3f2d85db43eda0d47059f9156c3fbd693b843b85fdccfd9713b84df8c92c123d613b864a9796cdbb61fdf3a6d9ebb499a6384506a385fdc2f160b8b29b1834cc3f7e4c3b045282a94153e239f0485829fa98772a5f3eed82cd4afb60b3b079d822ec19760dab0bd587eac18d609ab053d87fac19365d6d33ad82872afb70d8305268817cd7060a7f06d58282c18f60943341085ecc1e3d7ddb872699384bee56ddb84899998ca9a655db9b9f82cfacbb717ff06308b4541dc209ab0fef836acada6091319df82aec167e0acd0bb6828d4f0c556db864a85ffc15fe08ab06d29b36c18c20ee10fef9ad6cada640c30bb682cfad9b7775b2a6d9e592e9b7491b0fef5536e139a7aed36b19334c1a8e0b5738b187f7c8cc6340b100594904b9060dab35c182932eeb717ff2badc35b4137d675b840082ec41b62084116755ad6ea6b60d4704a39e56aa6b70d9704db8b49415060e29054a8212cc0c635a504959f6028ab7094736695e56eccc65462acadc2904b5f9695b854a828541a4a17d519928345a82b72ceb06e45f96e99a626eeaf2dc231c5a7e36dea72dc2ac4dd360eef06008360cf8b61fd5041a9296ef0ba175f054a822141522396ebe2dc2a54eb360cd50fef83bb4c8b5545ba3f687efac8b70a9106008360c9c620d4704a382b9c16ae08773ecd82b34199a579b06e082c8cacc5579b860096e6c1a721fa1074056e6e1b067d9b0566833341a720c750bb18250afb376bc906c15766e152a6d9b853282bfa9b370a0b27b15d66ec3361fdeaacdc2a54128e0d4730318d694162a7b80a4cdd1fb41a8e0947338e5866e1dda419b854a8221415224c62b74dc7e2c191a0d4b3c4d55a6e15da4cd2b34dc211c128e08c706238351c198e0df70707831dc708a178b2bb682e2ad9370801058d82cec17920e4d29198dc52f1370d7f204d5626e152a088507a485ef41122571b3a815026e3ffe651b04bf57c6e18020d830bcc82e64e9a5571b8600838a4b172729d298c9add4105217a905c487da41d020b5122fe5746e128e6d1b8573821dcea370f393881822e2ca370a95060c9a46c15da491ab48dd046c923717ff0fc782cfc16da4da2a08dc3254139a7ccb0592831541caa1f8f06978317c16fe08ff054a93fac1baa0eab065582aac15be0c0107148212c3f7a0ecb07078351c128e701b06c882e448e65701bb7f582244bc820c95055783694183d6febb4a59b52a9fd71fbd2fb583d243fb2084f064a993ac11160ea5065282b7c11220eef054a91874197a09bd044885ffc137e096d0400828a4152a1f8b0bff8221414fe0cf5063e839f41e96092f054f83c7cf37a42eb14178351cfe82091f06a999d042f024810a175c30041202084904ec9bc2c565e0e311557593aea1d60aff0bde9b58c152a0adf21de91872a1d70c0106c183864bb42))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f8104238251c188e0d47055b8220c3ffa17fd07148212c174e0c6707079c98c2f520ecb0bf898d5c125a4f8104238311c1e4e1fd73d8e5e7de109643bd04238251cd2820c4706a3831c43f4e0ba7070798d5c1d9576f787238351c10e20e671ee293ddab5ef0a952c7b837bc2fde0cef2e7b83aac1cca5062ae7bc2a542ffe081f06f185f7483e6176f2fbb9addab1ef0a95063282a54feee50f78bff82bfc668a5b76bfbbc3aaca0c55f77865582aace6ed4f77871482e9c136e5356b3bbc351c8eef17ff046995bf2b6ef0de32f8b5adde139a177d36bb5cddec6ee0c5f3c4b58dde18be084b0765975dea13a0e0eb6bbc38a41b06084b0bff918dc11c67c7705218390c15960a4f0665980dc1bc60bff3dd0919841bee17f704078311c1a8e0cc7042382cdc136e0ea727c08220c953a0828be3bc213c16fe0adf243b9e1dc88ee7353041f511de946e1fdebc3bc2dbcf00e0e913571521de2ffe0de33dd083bbcfa6e46b736db8363c12de0d9f072f8357c6e3e0afb077d82fec1b5617ab0735831ec2f760b7b0535982dadb6f0aff3dd19418caf460d4704db8383c110644e306fb82fdc101e0c4707238331c1bae0837075382fb4deae6337396951ade1d060ab7075b826dc188e0e4706a38211c134e0dd70bdb8303c16ce0837065382b9c2fee0bed285b9780cac4e697d2fab542de9c6e0b5eb05bc2bb418be0ecf051482a543f16087d063e829f41cfa092f057f826fc680a633d06828247ac66f0c290bf89455afa6f0e290425835f416fa0eff044182adc1d6e09b706238391c1a8e08470bdb82d9c106e0ca7057385fdc9c6f4f812fab830a43f6674c6a31bc7e3c3f7a084f062f950da946f0ced074182adc136e0c4706a38211c2f6e0b5737769658aa86f0c0106c19f75cd7ae60372beb87f54106a72e70baf580de1b06084b0519824cc1c7e436306769c55aafaf0eef054a831943fbe0ced24cd5af5e1b06084b04498324c147e0ced26995f75e191a0b7f05778337c11fe0adf077782a54be2e56d73f6b9075c15da4f570442924ca83af78010be75fb5e152a0e65076782bb49eae789cab6bc2a543f16334507328352c3f160b4b051483254152a1f8b0bff831f41cfa092f04df93bf49f02675706828247c2fa22f79254b8264c1aaa777d12628c92abeaf6f631c925bd5e10125660a7abc2bb4877a62b9074159d5e1c526b75333e9f5f4f7460829227a85ea2a6af398f044158d5e1c520a9504258232c3efa7c630ffe85ea417ca494aa2abc24f4f135795785d3826dc1c1e4c32a4abdc944e9597157aa99820daa2af0c0107148211c134e741caf2bc5ebc127a0afea72bc2ae4eb3976578bc183bd4126a084ca32bc7e2cff2e0d4b06bf83254152a17ff049782bfc1d565e47059f826fc1cda0a05282b9c15c1d9e5857877682a5414ca419ab82bdf25cf52d50578bd79789c14da7614bfcbc32542ffe088b05029de5e8d2e4b9733cbc2a54ada67d9706329066c4ddd4b97b34b8273481867d9707a4980cafb2f0e2934cb8351c174e09b707078e0048fda0a83217192db2d32f0c0106c18251c16ae08773ecd9df4c199a0acd25b687ed410ea5662b34bd2f4c167d4697853693852f52f0c9505f48b454d6cd4a97a7ba85ffae52f0ae7043b96104fb364f9cbe4bc26ac14d60dab07358381c17f67086b24bc2a541daa6e9cbc4bc2a541daa380106078383c121e0c4706a38331cf6855f17854a85ffcadce0b2b076a8375470020eab065582aac181e0e0f04878311c1a8e0cc707938251c2f4e7a17053695d6cd22d4517858d83c1c150e338eb48bdc79cddce5e172f209998c5cbd411784df839b4167d5e17af298b97c2ffe6e9b36a58377c1cda09debd0bc7e2c1a96092f077782b7c1afe0aff360b83b3cdd36759ab60bc32542ffe0ab1048298f9c3fbe50173ef385ebc1dc27017a88397f9aa02f0c61288397f9c9f0217aeaff3c32542ffe0da505f49198cb3ce4127100585f4c3fa60dab2e4182bec8bc163e7b3319101cbca57de7864a830a4d44a7d892f019e58c3ee276f5065282a7ab3cf0c9506d28b454e7f571e786008360c3faa08350ba79ba6c94b56ee784a79ba6cc8667b52ab73d396c8e8e0f490fbf9871c15be0eef21735cb9e3ebe0e9106769834a85cf1f8b389382d2c192a17ff0502828a4152a1f8b0bff9959c18fa0e7d076787f7c137e0ced059f831941d2255673bb3c3414bd2a091eb3b3c2bec707e0dab05e89e102d6cf5d6706d582fac1c0e0db1384382f44707d5d6784d582bec8ff6338b38435559e93fa667cb2b3c32341d9e0801051482a5413061f8b28338318412c208e104978380417560a6b0bd5839ac2f760bfb3cb0831f41cfa0e4b3a6d826fceb0a34050bc18247c1a860d05333e9ca749fba39c506a38379c3fce1f772e935419e83e6092f0400828a4152a1f8b063e829f41cfa0f4b06258392c167e0c6504df936f4a54e5107235e8247c1a0a64a7057f9ea9c15f60efb04fd836ac2f561fab072d82cec1e0e098705438296c1c9a0a4d291992df4197246112f4883802f54f09830bff85e0c9a0e5e29045d54a9e192a0a950bff822ac1aaa0aff19258247c1a0a64a7a7ee8351c174e0de70ff3826dc3eee0e0f2e9393e04108e08c7277e8311c198e1fbf06fb831dc708a178b05c585dcc807a0a7f067a8817c61460d9cae93c38a4d6ea53190bd49cb4c1852487b0fc487dc41106177d2e3a5c49e8b8e5a2706bf9b89a824f0beb059d9189abc4f4c13054a5b89e9f020e9136b19d36aac4f0ebf36b193e028c4f0e4d3ba382932b44f0a950632828a43f165fc7063e839f41afe0ecf064a82a542ffe4027333e82bfc1a0a08ab048f9e594ada61fdf235e826fa804f7ded23e39d36abf8f0e29042389bfc6ed60c470674988928f8f7aed26698351c194e1767057385fdc185274c73cb18269c2f4e0c47066382adc121e7820a2e3c2a54100a37e5063294d6cab360d473b635871e14da7e5b06a38251c16ae087733635db1e9f0278d9333e59b1e2ffe) (ReplayFast.packedGroup 6 0x66630748829949dfa7fdf0bd75dafe2ffe0e532b7a59afe152a54bf056a820647a8a44330bd785e9c1a8e0cc7043b9d8c4d276090f201e980faa97f5e270bd7962fcccc660beac5fc251cd2820d47053f91fb4ffbd60bfb39f829fc17ba1fbf23f68351c16ae0877320e59cfeda7e7956a39fc2a5418325e270bd7994fc3f7e0bdd053f9a504f2ae6463369fc351c16ae08773fb69df4aca7f47ed06a38251c16ae0877323199072e27f0a95391f83b3c18320eed232b9918c1922094734a085ebc1a8e0a7f070782f747802545ab91fc2ac4887e4657333183a442f5e743f0676950fae87f6d632a1fc26fce0ae0b3ea21fc2a5415aa09d51ea282e9c1a8e09472fef580feafba0a7f3fefc2f743f7d5fdfb3319101ca8c54fdf864a82a542ffe090504aa83b3c15220c19232b97c5ae7bf0c95054a85ffc1dba41c105de836f41e7a17af057f829fc1b4a08ab332f98d7c1d9e0c1907768281410020a952faf82bec1df60dab0bd5831ec130e0b7b250083a2c153e08b3078f82e94a9be7cdfa66f838043f0250dca66fc200414422c0aaa6fc2a54dfe60b053dde8285478020a912e1082b94ad020d4704a39ca5abebf09830bff97db4170e1fab068385f4c3fa6735f0bc18330c5545735f84c182a8c636d635f864a8260c2ffe090505f48b454b3ce1fd33f2f83a2c15165f6d0461823cc15f60efb06d585eac8a2d7e5f85c387e1c3f560e6b0ff582a6cf3f5665f84d5829ac1b560e6b04c382fecbed9725f864a82a54130617ff06469447c2f5e08192c4f83b3c120a1f6d3acf83b742f7a0cbd04de82bfc14fe1fbf04558378ce6027101270087f4c14aa09930bc1827d411e60d9d06bd82dec1b5617ab05f582cec175624c523135d67e192a0a9529c79927c1cca0eab394f8238c6e3e0afb077d82fec1b5617ab0735831ec16f60a6b319e893141a0a091f198f83554b579729faf8b955e4f71e4f8104a38b3bc108e08c706238331c91f9649f8bff82bfcf80a5b76ac4fc2a5415626f1f338f83aac700250f7070799ef4c92d6f1f8bff83b742f7a7901374d59c7e2ffe631f057f943dc1bc6651b3e029503cec1d631f854a839945f2a589b04718dc7c15f60efb05fd836ac2f560e6b063d82dec14d6633ca88fc2a542ffe0f49265783b3c18325a1f057f93204192a17ff05029287ab43f17ff06f19155a943f0a95044583aacaade57ef06308ec5413560bab053582994110a0dab0bd5839ac157617bb05bd82a1c17f678f31b8f95174ca360aed0bc69b63aafdf0a9523b79946c1dba1fdd051e829fc3f7e0a65040082a54130608852cfe93bf4ae060d4704df92c0c1bce569b059f98bbccdde0abb075d836ac2f5609ab05dd83cec1c0275853b2b59bbe130617ff3157882241776178306d58394c6b5162ef84008300415f60efb05fd836ac2f560e6b055d85eec14d66d8f070083a342f8217ad05d6909741d0209d10fe88294c12a2569d272b8247a8edf08010bff8dc7c1df60bfb0bd5839ac2f760a6b0700826fc1dea0bad056996af2aadf0a9504c083384b4de08e31b8f82bec14ca088506d582aec18f6666f3dae83b741d7a4e730fdf599be15da0b3f069a9ccf2b4df0a95328d83b743fba0a3d053f87efc14ca4baf057d836ac15760c01054a95c0cf7464efd2cfe82214a8ba0e8106a382bb41c1e0f0f059f834d4179a17cd054985e4491c645fd071893dda975f0c95054a8260c2ffe5703044295174137e0aed059f834d4b55e0dab062d82eecc55e7585075d836ec2f0617ab073583a4c120e0d5b0fe98374c10aa0d53065c9f0cab55f0983059d82aec109a20893d3e58abe152a09832b8182214e31e545ca657c3254152a17ff0558824143eda0be90770950bc1dba1fdd051e9795c14fe1fbf0755830041c520a95042582994f7464efd1ea2967f41a8e0c67045b826dc1aee0e0f07879e55c8eee177d287e8220c7c3e17fd0ffe9238c1a0a0ecb0bd482e4c7aca0b2d05f29c9ec1b160d6906fb82fdc3fee0e0905048311c1c8e0f47074085edc16ce0ee7056c8e11414b20938aa17c3254152a684f057f83aaccd9e0b25072a82294154a0a9f3ae78dc7c15f60bfb06d5839ac17d60c1b058d831ec14d60db136e795d7410020e0104f8838841d916dcf8400939ccc9b975cf84c19246ca89e42cf0fdf88e7cbd9e0a7f0bc1822f41e465f171fb59c272bd9f0983059a8962c1c9a08c333a159b3e152a17ff05329333c819e09e3395d9246c3f7e42cfb02783af4f7463d4532835333e100240f30fdf83af4f7463d452f8b8dc7c15f60dab05f582c6cc70540cf84009ad3c6e3e0afb05fd836ac1cd60beb058d829ac82b60db0b5a7c20041306544f0bc1936f4e29e0dab04d59ae0c1c020a4d045d832ec3f560c6b0ff58326c55fa0db0b8a7c2004192a09830bff82fac16360b3b07039049c1b620bb106e48293417565107071082a8c1b4617ab05ca8374c13d6175b05dc823e41461544f857d82fec1b560e6b05359049ad09f0c950bff822ac1bc67016b027c3af4f746778f1ea28351cf5da6532bbc7d10cc99a5578f9c229b7eacf1f0a950682918caf71f6b8f207c8e112d71f6a25207c926749d79538f8fc78317c16fe420f3c4b9163adb1f0a290fc5821f41cfa733d059f5163e152a0aef254783994ff46618eb8c7c26fc41126ebcb0c7c2a549dfa7ba32bd18351c1b2e0d3707079683ce95a6b7736fe822148c1d4a8fb70782a5418ca7fa3054a9783cbe2e667d046a8341415fe17dd053f9a89481f24957392883c9c114e0ca706238391c1a8e0ec704e38269c10ce0857041b833dc161e09d723f691ddc18020e2906c18212c2efa08830ffe85ff42f5208b1076585fc4fc4a31ef204e8397418ba0e8104a182f6410c15e0fbc8085ffadc1f17ff3c809d83e152a0c650442999f28c1f7ba333bb95e8ab41f0f2707538311c198e17b704079e5f2841f5af73607975dc70016c0f854a83194c01e480eaa07d0ef4f3ee0a4704a39a5042ffa76f6a407d3e041122677704a35803e2efa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xf18140c083c7bd08317ff067382b9c188e0d4704df87f1c1cda0d7104b89242c167d8041864a82a54ebfe08e35f4083b7483820bbd06de83cf42f5e0aff053f83694cd820afb077d82fec1b5617ab073582fac16360c7b0bdd82dec14d6fe8140c083c7c3f4abd81076782a455b01bd81864a85ffc120a0be93cfd6b606152a17ff060c83bb4110af181067382b9c188e0d4704df8211c134e1fc704b89ea0413a2091f06a9821b3e3030f39045c83964c1ba0a9f06ec82764be35818184599a083fd037cdf04006fa06152ac301057f99b0415f60efb05fd836ac2f560e6b05f582c6c157617bb05bd829adc5020ed506ea8e00591020e0f07678351c128e6663368d9ecf3c5030c950bffbc20591020ecf0482b5204ccc60e9104a385ebc1a8e0da517b5a1c03a9030a955440837a413aa08191ea285ebc174e2d1506a39746ce275a881ae719221b91030a95060c9866be1030a9505928335415aa17a5063282a7c2f5e8701076783bb415224e313ecb8351c128e0b57043b9df4c199a0a7f047a832247bfd8701864a85ffc120a0be9168a9e7ec107a0a7f49809998cd2820ced718064c06b9c6e301859f99d9c137dc301864a82a542ffe0eab568083b3c120a8d00d680c2a5418325856c680c2a5414ca0c956b008295481fe9101053fba404b7fe6663045299a6c153de90184df96ffc152ad80119258247c1a0a8400c880c3254cafe70071ea2b28042f5e08a5054f9998c137e76871b9f8247c5a2a20051a0275806192a8a0132bf9c01c7a8aca010bd782fa4c1fe5e47059f919fc6e7dca01b7769ae3b14030c95053fa480417d25bfec900d6ffd840209bed100c351c8865c201854ab60046496091f0682a1004ccc64931277e99a6c2ee61fbf054f82f7419120dc92bd985e730803729d1ea29a61cabb5d80184c1831845a2a09ab05d5829ac1b5617ab073582aec2f760bfb3b5f8d0142f06091f05a183d0ccf1e0bcd06a382cfc19da778eadffc2a542f5e6e53040c83a44efc609bf06828247cb67a39111a025d7fe192a0a9539ef93f7c9efe5f1705ea82b5413aa0c19040c8f5141d9e17af05d385e9c1a8e0cc704a3821dc121e48ff057f9a4ecec62576d0bb9900f4153e0a7f0452832242f3a0d7b05bd836ac2f560b1b05d5975b291ff0c950bff822acbfbd60ff8489955fa81ff0b3f06769de3c1a8e455aa7bfc3254152a17ff389f82cac11560d55057f99afc47160ced04df83b3c167e7a7f20bf8353414ca557fb8039998acaff09a705d385e9c188e0d470663837dc10ee090f275e505fe6e7e0a95053297efce53a3d453dc785ebc8cff58a3168a5e9fe14fe61bf1b9f82a5412260a652fdf962e4f1b2729d06a38f5141c1e77e30bd782f745a2a1fbf05d593efcf2fa17ab2bc785eec680a091eafdfc2a54eece17fea7dfc3004152a17b70fdb821dc188e0e4706a38355c156e0df707338395c1c1e77330bc59138c9eee7c63044183c543fe6091d0466822342f420da104f4586fe152a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd47066382f1c174e08c73d4062706192a17ff048f83014dfe591c1d7a0a9d03c3830a950bffb0706be2e81c1860cbbd03fd830a950755836f4feda5f175100821db9d830a950bffb8304164a0ad5076ab73058582bac1057f836f53681bac1d160907041e7a0a7f054a85e943f4a0a9f078f82bcc191241b940c068b07368217fee160c3b74b17e60bf3ecb82bfbb98317ff0630a33041dba58bf506063306192a17ff5860907041b7a0f3d057f829fc1156d8c1054883b3bb1830c95054a82fa51e8266c1133f85e94153db0c185489998d21833f953f2d78307be82fb40d060d918dde81c0c1a1a382a5418326941323177d062ffe0a9177a0d5d6c1d9daf418fc38963da2818f41857d82fec1b560e6b058d829ada281a741b32fb45044bda5f6cfda0c5ffdfa82eb414da0d534c822deb41854a85ffc17aa0c19221983b3c1a8e176d04a382d5c10ee4163059f7f506192a17ff076e907041b7a0f3d057f829fc11560da5532082a55c28266c1332f97db43f0e0e6b054db45041d9e0c190442ba1041e72fc41045c745061002ce41064a7850610020c95057d82fec1b560e6b058d829ad6c820ecf6720c2fa4bada6cdd05e46d906152a0c190442ba1058881a641c52082bec1df60bfb06d585eac1cd60c7b05bd829adfd018a41b3609997cbeda098706c3836ac2f560d7b053dbfa03f8830c950bffb1104cd825f6d06c385eac14f68181078f82814dfe66105056c97c6b88830afb06d582c6c18f6) (ReplayFast.packedGroup 3 0x15de092f051482a543f161fff0fde821f418fa0a7d073e83d2c3f1e084f069783bbc18be0cdf056f825fc1afe0b7f0fbf823fc1a520f2906258392ce4be1fdf4020829b5ff8217af040c82ef580420aff7010ba084cf2e5f16f410c2a542ffe08e32a6982cfc18ca176d20cd83b3bc0436eed0648a430380430a9507559789bff830a9507a4b3b0411c6f3c1076e93f7d0f820aff07559fdb48e7e087706a3910ccfcb587c1864a82a542ffe088b0455820f414fec0c140e09de5be7830c95054a85ffdfd820aff0455836957b820b4d60e06f706152ae1c120e083cf414fea641332fa47041d9e0c1944e082c14fb3617b7043b831dc188e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 22 ||| neg 45 ||| neg 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 22 ||| neg 45 ||| neg 84 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 22 ||| neg 45 ||| neg 84 ||| pos 103)) (b22 : f 22 = true) (b45 : f 45 = true) (b84 : f 84 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [45, 91, 169, 206] := by
    by_contra hno
    have : (neg 22 ||| neg 45 ||| neg 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 45 : Nat) ||| 2 ^ 91 ||| 2 ^ 169 ||| 2 ^ 206).testBit k = false
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h91 : (2 ^ 91 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h45, h91, h169, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 91/2=45 by decide, show 91%2=1 by decide] at ek; simp [b45] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b45 b84 b103

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 119691183188128672001376388))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198828687)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697059469))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 122108149311589196837830788))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 18143619768329)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 119309428007061))) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128105521160329))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59926672416805))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 132504104607919) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 105015642742935)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 97926681115941660810297348) (leaf 117111478853765))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279))))) (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 113812943986823) (leaf 137221566992417901101244610)))) (.fork (.fork (leaf 137220976660575446774595718) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57729259986953)))))) (.fork (.fork (.fork (.fork (leaf 57729796874309) (.fork (leaf 57730333745221) (leaf 57729259970569))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 44535388921925)))) (.fork (.fork (leaf 59928820162635) (.fork (leaf 44535388921869) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 51132727140421) (leaf 59928820162629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439694991) (leaf 131406606491847))) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 121510330671253))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426767385) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)))) (.fork (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 151729562424653919393988822)) (.fork (leaf 2039929) (.fork (leaf 70926621122665) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775325369) (.fork (leaf 136905641238745) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607261)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015))))) (.fork (.fork (.fork (leaf 70927023825007) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4210951) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4342025) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))))) (.fork (.fork (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4342087))))) (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4309353)))))) (.fork (.fork (.fork (.fork (leaf 4358505) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4424105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4555199))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4473287) (.fork (leaf 4538823) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4424153) (leaf 4456921))))) (.fork (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4538847) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1138707) (.fork (leaf 10201686040) (leaf 1138723)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (leaf 10200743955) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 16308699160) (leaf 136349643374616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))) (.fork (leaf 113261241024556) (.fork (leaf 117659287601196) (leaf 11543470124)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 11677687854))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12550848566) (.fork (leaf 109963377180726) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 1597555) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 113263120072776) (leaf 117661166649416)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14227955796) (leaf 131955623329876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))) (.fork (leaf 97) (.fork (leaf 76) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa030f9648ba62ffe1d350b2a857cc49d308930a794e3a6180217f104168570c2ffe16d50f55826ac2b561dab0be5820ac14561e2b0435855ac3c361f1b055d857ac2e36177b0b3585eec2f1216cd0be68748c3bc60b490aa485df43efa1ef105b6871c4157a1e810a4082a841142176904dc88ea63cb20bd89ed4c71642c712da98ad582eec434125a98bf88570c2ffe16d50f55826ac3b5617cb0415878ac2ad60abb0bbd8256c2f1216cd0e918778c2fc6177d05f287f1415792f29938885e226e531f5105e6876ac56531e2b0bdd4cca6105a0b5d0e6e821b25a5316c1058a4d4a6105a3c090ae14e4a62ffa1f2c9494c2e8c625308bd0436484a62fe215c318e4876ac3c56095b0bdd87734169a17491614c2e8c17c60be49214c20b42b860a4516e482bb45a82086d042c82ef418360ba305158258c17761dcc96e4c291428b20c1b0515856ac63931f5112a4823427d93171104684bb2677e2082c9b64c5ba42a4126c98bf8820b42b862c490fa8823444a9217cb052d856ec7e621dcd0bbe82d2459221d630e8e85e243a460be50eb5872e4105608fb0b3e49526180217f105e5855ac2f121e490b8882d242f021dcd045082eec2de20a2b0b354b126180217f104168570c2ffe16d50f55826ac2b561dab0be5820ac14561e2b0435855ac3c36149b0503857ac2e361e9b0bbd857ec2cd6095b0bdd85e243b9a0b490ba485524169a0be50b7882e8c17c60aa50a5285df43cb21c710f3c82db42902086d055e85a0c16ba0bd90e7c85da272131fcd05f985fcc2e26089304798722c2caa3a098ece8a8263f3a1f2c9904c598c29da0abc9e04cc02410da089d05de8530c2cc60ba29804c20b42b8614ed045e8530c4fe31ee305d14efc611ba155d04364cfc63eaa23f18a4e872843b292df18600820b43efa1f550a4e872842f021d951d1887f2a6de322f10e6c49bc62fe21cf104a482f9265e31d391178c9f8411653cf18f558756c69e337710468493c6394208d49c78c300411421c710bc0851ac5ee3082b0fe54ddc61802082d0bff85b542d8217151eb8c73b43eda08fc9ab8c535411aa1ced0a4e821b262e30c010bf885b6c3db60a2b0f15856ac3cd61f51046885c443c9217811238c22843de138718450871c250e31e4904684c1c6180217f10f55871ac3ea208d10ef8857c43e621cc104508b6c62f12178105b5828ac185529b18bf882234179a15bb0edd85f2c1056156b051d874ec2f120af50f9887534181924b18bff828fc2c2a1d5e9858c28ac2db520b18b89822ca7e6317f10ae185ffc2daa1eab0a5d856ec11a21dcd05e682d2412c63931844685d325263087b0e3d85f2c145615bb1188877324c6317a104404e8c610561f5a9518c22442f1132318bbe87df416da0abc9618cb304291a14d49218c220470631f2d1418c7a4c13261e8a9018c5fc429f61efb0be5854ac2ad60bab0bc482d2411a13dd1852c82d625ba315c316508b2424ba317cb05034e7462cc23b1105e587f2c185617cb0415828ac3d560a5b0a5d85aac11f61e0704168570c3b9a0bcd044682bc46aa20ba311888258c3ac608fd0bbe82f943a3a1ca50b3e4d5462fe215c30bff85b543a46174d0e8482d242e92175105f282a9412a132518bf8820b42b8617ff0b6a85e242e9a1d2304b18758c11fa177d0e8e8d6442cfa1ca505f287dc43f913d918adc854e25b2309e904404d6462fe2156b0fbd85e2428a2167c90c8c20b42b860a3d0b1e85df24d2317f10f7d89d842a560b4905d582342592317f10bff85b543d5614bb046882d242e993f118ea68bc462a9a3f609b88c75342f9927118be5855aa76230c010b3082d842f0123118bf88570c16d61e071fe049446169a0ba29c88c5f3411fa1f7d1088c258c3bc60ba29708c5ffc11e614f30b898224c17e615f30a5a828d4682316bd1bb0490462c6a381185f98a0462e2609f29808c722c402308930bf94ff862fc60be497f0c7aa42eb137e185158306a4fc317130f594ef862e260bf295f0c2fc4166e0bb70a844f7862fe20a070b0385f2c10561eab0b5d87d44179216cc9770c2fcc2e2608f29370c2fc43ade163f0a844cb8612c60ba29170c7a4c11013ce185b58781c7ec134e184408264c3d2538e18bf88570c2ad60a071fb0c5e245ec30acd05d14dd862a7a177c93b0c5fc429f61efb0be5854ac2ad60bab0bc482f243ea13961860085fc410f61c7b0be5828ac3d561c6b05b587d4411a216111750827442ba21ef09230c30043ffe14fb057d85f2c14560bcb0b6d8535415c2156104708749c390e178096d0c21ec38f617cb051587aac16d621a18fa8823445d4317f105e685f3417922aa185a485e22654317ff0f0a8225461412ca18be58281c174524a18bff87ad43daa09b49850c2fc43f9a3b210a8482afc177e1f2c9d90c7f3439de1def0f9648c86105a39210aca85ef42e3a1f7c9c90c5ffc2daa0ad504168570c584214cd1be082e8c11fa1f7d045e85ef410d92c218bf88570c3b9a08750a3a821f438a23fc185d18bf06169a17889be0c5fc4105a15c30a668733417461789061282d342f9a14f10fa48554438ea1e7d0e8e82d8c2eda086c9d60c2fc43cde1f5f0a8448b063ea230c104684b306105a14dd0eae821b2718317ff0f3a8255261830c010bf88214438a237418bc085c442f113b41860087d4411a214a1056085e025a830c01041682f2c10f622410bc082b042ad208d1043682eac393a152b0f7d87df244830c010416852842c321f51043682eac15da152b0f7d823f25f031fb505e489e063bc616cc9dc0c3004105a0c19050c85e0410da35818495854ac2cf53981860082064117217810fa882f2c6d0317cb0f5549a0618020a5b04ad85f2c3c560bcb0ed587d4411a21f911440c7c442f013081840082fc43bfe09ef0f4f856fc760308810a848524c46031c9304694f40617e20bff0477852fc2a1139018ae1877fc17fe22010b3f879fc2afe14ef0e5f8284c3c260ba29100c570c3bfe161304898744c2dfe15ef0edf85dfc1745) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e790fd587a6c3976166b04ad85eec3df616f10ee68258c64a21e630bbe8b0842f7a159504368520411da14f905584c43618021c510bc885e047fea16f10e608234413561dab05d5820ac3c56152b0e5d8256c2f761efb1efa4ffd614d6166b0415828ac39761e5b05dd82bec7beb32510ee64b7d62ffe16d504d58b8d43b5529f58ab182e8c144a0bbd177ac52f410d936f58bf88570c2f921de305f28558c17453cf5855c859f259eb1e8b0f964d3d6100208f3057985c4c13260b130a99822042f4227758e7487a6276eb0bff049f4add62fe21dff05ff8d3543a1223b50b3f879fc576a1f51046887b242f2222750be582f2c10f633291a5c489d618021c6b12e285bc466521cc10b3d8c1d62f02152b04954fed6140e1e070be5828ac57ca25c495dac7aac45ca341491dac5fc42b8617ff0b6a882d43d9209c90ae487d443d5609ab0ed585f2c10561e2b0503872ec12b617bb1c8087734179a0be5185ac758c726120b58ae185ffc2daa31d5111a85f2c10f60a071c808b394111a2095191a8e4d62e4621910e7d85bec4ec22e358415878ac397617bb151ac5d343b99323599948d9e2446b0c010bf885ffc2daa14ab0f5585eac38d60a5b0fa8823442de215f10bc8877243982088d054885e0415620c2b0ee2828ac5ab131d58600855ac16d617cb051587aac38d60c2b0fa8823442de217911f824d3561802211513ca8ad945caa25550be587aac2f561c6b1d7288ce411a216f10af887304111a0ab092aac77fc140e3901059f88644648a38e4972ac5fc43bfe0bff0b3f879fc6fca17891d7285f2c140e39011a0a8f09411a20a1b0f24878ac3cd616f093cac5fc4105a1dff05ff8fc54720228950b3f879fc6fca34150bc48b7941796092b0be5854ac3fd6167b19948516410b208fd0fbe82bb4393a086c944aca4544129309591f285fc2412b1dff059f4fc562fe215071af2854ac762b1f6b0bc44ac561802156b05b585f2c14561c6b06158fc143be129158e8988644582921158bf8853ec3df624990be5854ac1796156b05d58b7942f112c159ff28d0563d5615ab1c0ac5f2c1456087b060d8f0927fcb1f5114b2823426fcb0b6b1862828ac57cb1c7b19944cf963ac61dcc91f2c77c42a9217cc96f2cbb94180135e586008281c3c0e17cb051587aac18562ee58fa88234411423c649d72c5fc43d561c6b1b0c48b964ba239009e72c304c2a452ce58af8859ac14562da89c72c744c66523839130c823f43efa3f310be58281c48512b658bf8821ec38f617cb051587aac38d60b6b170c4a596180217f104508b19466521c7b0b3d828ac2a560b6b04958dd0278cb17110bc04b1962fe230c51c1c85e242e2238f09832c71ec2cf60a2b0a9582dac4f4b092b11604ee96105a1f7d0e3a85df416da171d0eee4d6962b860b310b88877c4111a32a50fbe884a43bc61ecd05d18309473d132a584168570c58921ecd1cf483094174614cd0ef189c944b513f2585f287f242f8a38e09392c2db42ef93b25860085fc42ffe16d5042c8516411fa1f7d055e829a413b2178105f28528418321ea1040c87a942cfa17c90a3a4f0966652085916a085162484b1eab0ad58a0962f960a2b05e5821ec183637c58600820b410b21459050c8306410da15690bc04d7162fa20b7092e2c30042fe217ff0b6a852ac3d561feb052d87d4411a208590a2c8772476820ac1061582a4414561ed916ac4c3162ad60b6b0be5828ac3d561feb06158ad1610b23b410a2c48d162a461f2d0e658724c151525458fe685ffc11961ccb0b898724c13160a8b0f9682cf43ad92a458f6687d22648b17f11b4287aac2b561dab168285f2c14561e2b1c1c855ac10b60a070b358306c12b617bb0bc48e4042be216f1042c82cc44de215491cc087734299a1ea49b42c30042fe21f510468821445e0a17890ab582dac2f960a2b0e35830ac2de23f058e6085e025e0b0c010bf885c443c9217810b7882f2c2f961c6a9682c30042fe215c30f55856ac3b5617cb0515878ac17961d2b0ab58216c10f60a070b358306c12b617bb0bc48e4042be216f10aa482cc44de21dcd0bc085f8c10a235f9060c8b7e610321ea49afcc20b4173209a1047685c7410d921f98bf8820b42b8617ff0b6a87424399a1c510fa887aac13561dab0be5820ac3c5615db0fed87dec140e1cbb04ad85eec15aa390105e6851d414ea1dcd0446852742e9a1d230eb1829f45cf31ca505f24d9e6180217ff0b6a8eee42f9614ab0f5585eac38d61feb0468857c42de214590e6082a44111a1c6905584eee61802082d05e5821ec697209ab0ad5820ac14561fab0b358306c2be216f10a2c82164111a1ec10bc082ac42c32096904364d2e618021f51046885e442f021cc1056085bc428b21e6b0f158286a56730be50bf185b3246730c010bf885ffc2daa14ab0f55871ac3fd61f51046885bc43c921cc10bc482a4416d61c69051582e64185614a10bc04e0e65fb2245912ac85f2c111a307097ecc30042fe2082d0fd88ab642f960bcb0ab5821ec2f0217890b88823442b560a2b060d8516410b21569050c821b255b30c010bf885ffc2daa14ab0f5587fac14b608d10a2c8216415823b811da0830142cd20c2b0548828ac3a922d598f038e40417c92559860085fc448b217cb0f5585eac38d61feb046885bc428b208590f2487304156209691dc0491662fe2156b14cc85e24166217110b788de6611a2166b1dccc28ac2b552b998eff8b6643f72147904874b6663bfe1fff0f33821e4114d2999860085fc41796156b0bc085e2418320859060d8286c14561e2b0ad5879ac6c312499860085fc415f61efb0515854ac2cd60bab0b7887d4413a216110bf8853ec15f61efb0be5828ac2a56156b0b3582eac5c3317891b0cca1c42de126198ae1823f43efa1de30b668f784157609bb05d185f2c2a5615630f558296c38b60be50fa8872e43d492be9840087f342caa1e550a2e851842f4224309cf4c5fc411a21eab04d585f2c1056156b0a7587d242f112ae9844982d2a65d3) (ReplayFast.packedGroup 6 0x3df504e18e3842f4634e305c18548c119616cb0b898264c2c161cd310e189b8240a70c0104168570c422634130fa887aac135615ab0ed582eac2f96082b0515878ac2a560aeb0ef58786c3e361f7b0fd585c6c2cd617bb0f7d87f243de217cd05668e38412c6154d0bbe82ac43a3a167d0a40873043d820b19061c85964157135138aa682e8a4a27159d10898ef7438ba1ff69089c5fc4742617890ab585f2c7c453a139a0987d443d5617cb05758cc8c3f9134138bf882f242f222ea29409cb30411a930138f898524c11261c9304d985ccc7b513be38bff826a4122a14610b4c8fa8c168135e384498764a4bc709a505898d90c6ec531e3858987c4c2926171304498724c146609b30b99872642c720aa90e2c4d38e100217ff1cb18d58c6ec608811fb1c245428c20b549bb1c269413860b130a4985c4c39261d4b0e658e98a6ac717a112b1c52543aa9396384d28270c11e61cf30b8985a4c1196174b1d31c548c54c708130aa14c98e14561c7a9131c7df411fa2c638e5e852f448c70ba305de821b250c7149d0eca4c18e13521c99051985c4c3a661eb31ed44ee8e151a2cc1043d8e5847b4717cb0add4b68e10021fcd0bff85f943fca161f0f3a88ba27d4728ed0ec94ba8e18020bcd0add82eec2f7617cb0515878ac1796166b0ed585e043de230a38e608234241471c510e6687d443f921eab0be582baa564717530a844cc8e2fe215c305e489d8471c21f51047e8258c3b562b290be64f88e2fe215c30f55853ec3ea21f7d047e8fcc417921de30fda85e242d9a1d6b041585aea40470b110a844ff0e151a0bcd0edd82eec2f76082b0515878ac16b616db0ed585bec69e214d494e1c7654293a1f7c90e1c5ffc2c9a26c29761c204c79c936c38be582f2a4d8716030498877d2558717f10ae187ffc118a14c50ff787a9c3dee0a451861c2f9441870a5b1c0a8796a5e8715650aa14dd0e16d61f6b0515854ac38f615071ea1ccca458392d43851582bea6a87156b05b585f2c14561feb0615871ec665237c49b21c5c4c18261d4b0aa14a90e180217f105e5855ac2f0216510bc44910e5f0609a49c21c752c3a852843852d852ec2b76232d05f24be0e18261ffd0ea149e0e3f6a1f7c9dc1c3004557a17f099c1c26942ffe1fff110e8777c77ba1eb70b0a88a0c3f4e0b6f0f9f8ca0c3fee1c5d0f428d20a65070a4515ba48a0e17fe093f1641c5a34117d3483860085fc4134a1fff1dba85a343a261fa70a638745c2a3e173f0a9f82dbc3e7e1f51046885a4412223e7d0fe7887f438a20851052885e246d0a154f0ab582dac170a1db90be5828ac295e15bb0a7d830ac3c4a14e90bc087c44753a168f0f6682aa47e621c990bbe828cc2d7a17130f59874e243fb0c010bf885ffc2ebe1e751dae8c3f43e221cc119ee82e14535a16f10bc48a3f64e221c6a987ec5fc4134a3d3d0aa7876e462fa14e90a5782e14535a17890ab585f2c2f561c6b055885bc262fb0801145e87f327cfb0c010bf88570c2ffe16d504228a6b42f1221151b428ad942ad61d6b0fb585f2c1056152b0a55871ac14b614bb0add85aec2a0e16f10e6082a443b8a0be51f5e8748c2fc62a349f5ec570c174616cd0e5e89b2411f92abd94d685e242ad617cb0bd5871ac2de21cc105584a2f63d321c990bd0851842b5208811a7a87a4c2caa0993044a8b3d27a7b0c010bf8851443f222db09c9ec5fc43a121f0915f682c14170a084505228791413ca1f3f1736823441122305d0488888743bbe1fcf1dee87adc117e1ff70e2e8cf7277bb3b75054687e7a67bb17ff0b0a82004134a17ff0baf8531c3a2e151f0a9f875bc295e168f0f3a82ee42d8a0aa91dae82664393217a10a30853a411020b130a4985c4c392608b30b998f74276bb08010519858cc2a66171304498264c16261d9305798dfb44c620b549f2ecafa43e5a08f3132ec5c4c29153a5d8e498234c2a11325d84168570c2ffe16d50b668748c3bc63230942ec5c4c2ea5305d860085fc43ea208d104488214414a230650b48824442e220b490bc082f2c185617cb0515856ec29f61e07160e85674753b1fcf0ffb82694763a1dcd0a5785a3c2a9e1fb50a7485b1417720aa90bbe872642a7a201c9d8ec269417fe098f05a785abc2d8a0bb905548789429d21c990519858cc2e2608930f59852cc3a7234110e6c4887617fe088d049f4b076105a15c3047e87df42f7a087d14944807639b22ced0b194bfb645e216389bf6c51841352153105a04afb676ea1d130fff8bdb46d0a1fa69af6c5c4c3a9525ed8ef6821b273db082d0ae18cca411fa1f7d0bde821b4117a0aed05d185164140e3ced8be587faa59db08930a594d3b63c561d1b0f2c4e3b655d217b29476c224c2c6530ed9994821646f8a2df897b6c5fc42b86366d17368234475ca1e490ea485f2c2de20abb0b3585b34145617e30f2d82f925cdb1fff0fd34d9b63ffe1fa718e485f2c75c9326d9764823f46a521f7c9636c30042ffe16d50b50822843ea21eab0be58576c3fb627ad856a851d2775b0c010ab585f2c3d561c6b0fa8823442be208a1158a4a6b62fe20bff0e848a4b43d9209c90ae487d443d5609ab0ed585f2c10561e2b0503872ec12b617bb1c8082f94465a093e9b96c20b42b8608fd14fa87df2665b17bd0aca48cb62b8617ff0b6a82f34616a1dcc9c96c758c2e99292d8eff8c754167e15c30bff85b5476ea1d13111a8b394111a168d054685f2c17960aeb0ef58786c3e36149b0acd85d6c2bb61fdb043d87dec3bf60a071c9a8570c2ffe16d5056a8ed34499a310d0fa8876ac17562df50f15854ac2f761efb0ee68258c11f924cd8bf882f244ec21f51047e87df43b5636f513a6c78ac12b53b4d860085fc4105a15c31ec682f244ec238e10be487334159a1f5104d5856ac3b56082b0515878ac3f56166b04ad85bc417ca3f2504128558c2cf20ab10b2c85df429021d1d0621859f43c0a0b19055c4f6361802082d0ae18c4343ea21fc904d5856ac3b560bab16fa82d94114a082b0515878ac2a56))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b271dba4c29e105a1cbd05b185df411fa176d0e8e821b2564f15c305e685f343e9a1c4d1313856743efa08fd0ef18258c17460c1f0e2e859ba4c4f3ec70a9f87adc684e172f0ea38305c798d34278a578c09c148e1de71e634c09e10020bf10bf88570c2f122321056682f241746175104b1855341222177d0b5e8745c798e1fe110c54fb1e2fe215c30a378287c2f12232105668d44c5a153cc78bf88570c2ffe16d5104387314151208a305518c61c2e9937478b6282ee4155209990519858cc2e2608930e99852cc14b2175894a3c20b43e3a0b1890a3c2004134a17ff10238304c10061d430ea585d2c2e2616930589873cc16aa3563048a82202408f1fcd04e185ffc69c60b830bc18548c11961ccb0b898724c11e60a8b05aa8a61e3c2a1f2c98c3c20b42ffe16d5057a85b34490e17510fda87df42efa0b6d055e85da417b124878bff85b541522353b189d4821e2fe215c30bc488c84159a0ba30bd18258c2a9a177d0b5e875bc2e7e1f9f045f8c81c2c7e27f30baf85ffc3cea1ddf0b018881a640f150d0eef4881e2c2a234a9e03c30042fe215c305ff87ffc15c21561047087a9c38ce16670ab385e0417960c2b049585f2c1456152b0add853ec16d61e070b3d82f342f9a1789166082b3444552afb85b78b16a65f70c010bff85b543d5609ab0ad5876ac2f96082b0515878ac17961cbb0b6d85eec2f0217cd0a6a874542e992d7b8400826943f9a17ff0ee08a6ec3ea208d10b48821443f22091104b78293c3b7214e90f128c78c110209a90e4c828cc2c6617130449874cc3d66148b0a59874e42c7209bd0e2c87cb42d8a0b3d0e6c4a6ee18021eab04d5856ac3b560bab0be5820ac14561e2b0a95821ec3976166b0b6d85eec3df62cc10be682354595616a10f7849cee1802082d189d85b042c1a14ed0bb6823f26a77082d0a5e823f411da17d8989dc30042ffe16d50f418b4a42c19263b84888876a7477080104d282cd414a20a4f0edc853a43c4a31e317ed822043f0238f09fedcf68c17952fdb8eff85e843d320a330b8985e4c3d6614730e25854843a7217f90e4a82e0c3b7921db860082694105a178104a887e043e220a39044785b1417720aa919798726411d221f30b5c851b43f7a086c9badc30042ffe16d50fa887aac2b560bab0be5828ac2a560bcb0e95877ac2bb61fdb0ebd87bec2f0209a1056a8ee9438fa17bd0a8c4b16e2b861dff05ff85ffc3ffe16d518cd85dfc2e46167f0b338864439f616fb13b0820ac3c561cbb0bdd82f3472621dcc98cdc8a6c4129219b8600855ac685617cb0f558736c49e21f50994dcf26c2fe1229b8f9f8bc6a793715bb0bdd85f2c3c56156b0ed585e2468261f509f8dc8c0415152f1b9e158b9b26e3717f1054688fac42362cc1043d871ec2f960a2b0add82dac179a15c90bc44846e2fe2221b0bc4855ac2f9615bb0a7d8f4ac1799221b8bf8820b4176215c905e6856ec177617bb0be5828ac3c56175b043d8281c2db616fb19e548fae180217f11c3585f2c1796156b0575821ec3ef6178916608c3ac179a1fc905dd828ac2cd616db0f788235429aa09c11475c72842f0130eb86008e384399a0acd1735873ec15f616fb1230820ac14561e2b0fd5859ac2f761ef10be6827042a9a0ab09735c20b42b861f7d047e8edcc12c6167d0be685274177630b1046a4e1ae180215c30bd5871ac39b614bb0add853ec3de20bcd0be68f4ac399a0acd16558b3043aba147b0e3d820ac14561f5b0f0382e8c2a9a0ab10a40827043b2a17549655c570c2ffe16d5047e8535412c61ff50ba64fcae2b860b6b0fb5828ac2a561c7b0a838b30444553d2b8bf88570c2f121d6b05b587dac10560a2b0a9585aec38f61507166087df4583a27809115ccb8411f93c2b907987dc44855342b9c158300248572c4b1dba4e0ae2ad60b6b0be5828ac3d561cdb06158234429aa16c10bc04cf2e11aa1f7d160e8a18a5b971fcd0f498978c13261783167a4c72e5e521eaa90e5c20043f9a09c304798262c6ac6165504408225429261e9312f18724c13260b830e6587a2c2a461f2d04018718c2b521d6c95a5c2eac2a561efa91a5c20046c9608811ab1823cc29e6294b8b898224c18161e0b1725c73d43de9364b8a98851843bea0b5512748782a449717130bc94f12e488615229625c30042fe238f30bc4855ac3ad617cb041587aac28d638710fa84ee2e3f9a09c30bff85f74107a17df0e6f858543cea0a351c0885ad24317080105f885ffc182208c70ba3858543cea24110b5a4f22e10020bf104d285ffc39a216d10f688245c39ce16150a868580c2d8a09f50bbc8542c132608729685c20043f9a17ff0bf287f94102a091f0ecf8587c2a1a1e75170885952541709a50fe68270c39fa0afd0b7e85e3c107e16c505548543416f238ed04a14dfce392a1f2c93f9c269413861f130a498224c39261dcb0e658548c124a081305c185b8a43e708010fe685ba43dd224309379c22043f262af38b8982c4a65e70a330b1985c4c11261d330a598f74271e717f10f64857246e5120f3845f8eccc121a2d731dba49dce5dc21eb49db9c20b43efa08fd0fde8c4a27ae7149d04d04b5ce180217f10bff85b544226159d1dd189ccc2f12156b05b585f2c145614ab0f55871ac18561f51046887bc42d22091105e8873042f020a911e9e8770412b21ff70400826944d661eb70aa78531c3a2e151f0a9f875bc295e36d30fe749ace100209a50f9b85cbc3a8e0c17050f829bc14be1dcf0f27876e429d21e2518098c18c1101273390518814a76671eb70400830042fe209a50bff85b5476ea25130ffb8531c3a2e151f0b9f854fc2c7e1d6f0a5787f3c45a617890ab582dac2f960a2b0a5587aac38d63e23061587d4411a233831dd185a4412221ef10fcf82f443982178105488f4f43b8209590aa78db4e3b7214e90f128ef8c602608809169c5ffc119220a30baf8814c6706221d0eef8ef743d5609ab0ed582eac2c2a1e750be5820ac3c56152b0ab582bac3ef61cbb04ad85eec3df6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c305e5830ac2f960a2b052d853ec16d61e0710c885e24159a17c905d18f3fe3ac60be4967fc30042fe215c304e8857443ba21e8904c48565c291216e70422827c438d60a6b0b3585f2c10560a2b055d8281c3d36177b0f2d82eec15f60bcd0be6891fc174617e30a6682f943b8a325c923fc570c3ac61e630e7c4c1fe180217f104bc8c17c557e09d10ae887a24131215970e2b8791413e21c6b0b35825ac2f960a2b0a95821ec140e0afb06038c9b2557f17f10ae188f7c39c20ae10b308ec4417961fcb0615824ac2f96082b0515854ac3d5608eb052d852ec2b7614fb05fd8741c2d561f5b041d82dac17b61e070b3d82f342f9a219104268ff7c3a121f090ea688c44464235510f22822fa407f285d13704ff7e64be27df193689eba4fbf17f10ae182314298a0be491efc30042fe215c31c6f82314298a1f0905448c97c17ca1e5b04ad828ac3c56166b0ed5877c42be208d10fa88730471e138df8bf88fd7c1112328316774fd7e180217f10ae18c97c775a245f0fc685f342b760bbb0bdd8957e2f960a2b0f1582f2c2cd61dab172fc77c42be208d10fa88730447dd325f8bb285394148a1e450e3f8879a48bf17f119418a6b42f11305f860085fc42b860a431ef787e34109a144d0ed18525c137e08890b4487c8c2f9a15bb0edd82eec2f7617cb0415828ac3c560bcb04358786c10f61cab0fd585c6c3f360b5b0e9d857ec2cd616db0ed585bec762208d10fa88dfbc423e391f0a40871c45d45391f860085e0415622470908fc3004543e2cc11618823542d8228ea950fc30042ffe16d517f7873042f0228f7054887e44101a1e591a9d87a0a5fdf273b17bb4dfbe180214e50512857c43e2223ef845085e027bdf08010fe68570c475e15290e9485d9c3a6e15b70a3b825dc76de328316778e3dc179a3a2f0be64b3be2fe215c30e848ee5c179a17cd0ea682d242e920b4d1feb8cc5a76df17f104e18568439c20ae11d88820dc3e6e0bcb061585a642f960a2b0519824cc2b760b6b0f0385c4c2d260bcd0be68232c2e9627af0e848753446220ab70bb185434789527af8bf88570c5e2226b699d7c55345ec123af9c678f0bc535e1eef0f7b8e6be39c22ac294d7c5fc42b863b2f0e848ee5c179a17cd0e26875342e920b4d1c578ca0c786e17e312ab4e2be2ffe1ce105708543c11ce080f0bfb8fd5c3bed3b2f8bf88570c71ee0bcd0be68b8bc39c20ae11d8889adc3c1e0c2b0aa68fe3a5c5f15c319418783c745f2f8f12db885dc3ac62af69e17c30042fe209d10ae887a242b2e168105848522429ce0a450e70892643be21c6b0535859ac3cd617cb0415828ac3c560aab043d8281c3f3615ab0f2d8286c6652372d160e87d4417ca0859045c82542719f0c010bf88570c3e323f3710478993c13a215d10f448285c2b2e0ae11dd187bc44a9f1c6b0b3585f2c14560a0705dd82bec72220bcc9327c5fc42b86338f1c7b82f342f9a2f8f0b2f885dc2a9a2af71d88830ac7f1f0a2b1e704be3e780e276110c88dc6c16ca25b699c7c30042fe215c3046285314148e1de70f7785fbc2cde21e71e038b5ec17ca0a5b0f2d8256c2f960a2b0f1582f2c2cd61dab0bc08c28c3be1208f860085fc42b860b9513fb82314298a1cc505238779c2fce1eef0bf782a2443ce0be5052d8796c12b617cb0515878ac17960aab0f8d821ec2cd61dab1d88857c411a21f510b5885a4411423a3b131d49fde2fe215c31cbb82c5c71ee0bcd0be68553455ee3b1105e5830ac2f960a2b0a7d82dac3c0e21911fb04abde4ec221911c70896dc2f9614e514d68c1c271ef36770bf84a3de105a17ff0b6a8f5c416292f77841685ffc2daa17cd0edd820ac16b61d3b0506830342dda0b149cbbc2c5c42ed297784d289d5c138521778bf88b1dc179a36778add85f2c1796156b1d8885e2471e6329a963bc5fc44f6e17cd0add85f2c1796156b1d8885e242b92329a93dbc5fc44d6e269110c8896dc29ca29ad1dd685e224b6f17f11f5b85e24775a176510f34fade2fe215c90be4883ca4d6f15c30bff85b542cc20b611d8882f2c2f9617ab0a5d82ac42e9a1d6311334fcde2fe21d09058487c24772e0bcd0be6871342e920b4d0ea6884dc3a2e163f0b9f8b0da426f15c3132b85f8c786e0ae11d888597c18562237851588c42786f26911beb4b0de2ffe0b95181b89f5c7eae08c6981bc570c41ae3fd7934885f8c6faf219116e849f5e2ffe15a10b308ec4417961fcb0615824ac2f96082b0515854ac11d614fb0e8387d6c10760b6b05ed8781c2cf6219111908c81c51ae3ae705af4a35e2ffe30d78b018dd5a41af255717364fd5e2c06150d1babc58546a2d27578519824cc2e261693046585d2c5aaf15231aabc204c3a8525579dcb82f342fe23b970be682d24169a1d4d198b4995e4f2e2e6c9d2bc570c17960c2b049585f2c1456152b0add853ec2cf60bcd0be68b30446221de30fbe49e5e7b2e3b978add89f9c2f960bcb1d884f65e2fe2082d0ae182f342f9a154905a482d343a9a3b170e568528c2abe0ae11648823442f9609ab0ad582f2c10d60abb0415828ac62e20b5b0b358b05c3de13b17998b82b843f3d331793488234443222fe6968bc224c2995351784d28270c442e24430ea18204c2a4608cb0e6585c4c3926160b05058b92a442f1d4b14a582d2a582f0c010bff85b542d9a1c710b4a852042e2a175497f3cb744299a38e893f3c5fc42b760bbb0bdd85f2c14561e2b05e5859ac3b562de5143887bc243cf1dff157d82bc411e22ae7059f4eb9e3cea21469573c20b42b860bff0bff87ffc2daa3c0718b387bf42bfa1cad0591855fc2ace0b611d8882f2c2f961d5b0a9d852ec2b760b150be6858342e9931679133859845cd93e678bf882f342b7617cb0ab582bac3f9217889133cb9b416c23b1105e587f2c1856162b049585f2c10560a2b0f15854ac29561eab0475827ac16361d5b0a9d852ec2b760b7b0a7d827ec3a0e1f5b041d85aec16d60bdb0f03824ec2cf621911c5387fda494f159d047e4e29e3f9e) (ReplayFast.packedGroup 6 0x16aab518c20ac28f54a31841685ffc2daa71d0b118c2694138617ff0a4582a2c2e261c930ee9822cc11a617330e65821a47a021523058885cf489a14031841685ffc2daa1feb040d8306c2f96082b0515821ec2ef60afb276852f463b8a1c693ae882f92c7a30c010bff85b54152217810bc882d42eba30a5b0f2d85f2c14560bcb060d91d8428b149d19bf08796ae3a30bcb049585f2c2a560b7b0a7d859ec9da30abd043682ef416f966d18400826942ffe148b054587a2c2e261c9304c9822cc11e617330f4987954292a08810e889134639b214d90adc82962d1a31fcd0eff87cb414ba148b0b8982e2afea309a505dc87aa413314f518400851844c6157519f2e87f32cea30bf104d287184e6a2150904d895d82e6a3080104d2830a43ae20b710ad885f4411014d518be5821ec5d915551bfc882692caa309a505dc826643d321ea90b54887cae2a309a50fe68304c2a861d430bc18e4a2dca35b012bc0539463a1a1ddebb28c230417b156518fc8824641371465184ce821b2f4a3669104405694614b6155b0be5854ac71c21fbb05e650946100209a50edc853a43d323be33f48828cac8a30801058985e4c110214951b6452146399670518e498524aa0a31c7b0ffd8bb242d857f918edc853a43d316f9184168570c115a14bd046e82c0c3d860bfb0ffd85f2c14561f7b050382bec174608fd05be9564416ea167caac8c5fc4104a15030f6182fec3ff617cb0515855ac3cb66e90a0c8cdd1c13497e91957982202bd2317cb0f8d5ba465cf21788a748c304c10061d42ab48c28ac3cb566918fe685ffc16261e930b898264c11e61e8b3148c2d543aaa1e15044a87cb2d923087b0b3d9b4442f96152b0b3087aac1256689196f28e4f29123082d0e8e879f410da08ed31f05fc46122a0b54af88c20b42b86372d047e8d4ec397a2462a388c541c2a561f6aad88c76e469e96b11860082f2c140e17811c8085c44fa231f7d15a582342da230c01043d859ec2f96152b0f55824ac2f023b111f64524463a4a1522b888c55ac140e245f1c8085d9429ca1e4505c28c66aec2353e10bff55846134a1db913ba51846180217811d889a8463e2208d0a508c269417720aa904cc588463e221750a108c5fc428f61c7b0415828ac11360b6b0bc48729428a209b8ac08c22543aa9681184d2876e415d21e98a808c79d429bd60118eb682d2c1126158aaff0c5ffc2daa17510f5585f2c2bb61fdb056a871d2b7c308013c708269297c316c5055487362a7c31e751ab158f863f8a0c38a1f0c20041742086104405b7862b863b730a3e82e8aabc3357104165978618021edd0b229ad843efa08fd15da823443ea217110bc08528410b21feb050d85f2c3c56087b05038201c6a516ae184d285ffc1862091505aa823cc39e617130b4985d4c3aa63d013270c20a416e144e184d8829e2f1c30a33049985c4c2d260b130ba98754cdec140e18600825843ec21780b7b0c22047a0277618f5895d8610521d70b3b0c224c2f6547618600879842ec21780b5b0c2f2c1856092b0be5828ac2a560bfb0f03859ec64d94d6185c18548aeac317f10fe68270cdf42542105ee87f74132e16ef0f5f96c04af021ce105708598476220a5f05e587f2c1856092b0be5820ac1456152b0f55823ac2b7614fb0e8387d6c10760b6b05ed8781c2cf60bcd0be688c843e9a78410e268753416923b8b0b4885d42df4317f10ae1856749d420b890462853142fce1eef0f8496c04b3421ce105708ec443dee166f05e5871742f960c1f052d879144fbd59a186008ab0c3e325ea105f28296c3cb6255f04ad57a86170a1e45157d53a862fe215c33e9087e34109a144d0a4b826fc11121f230be696c04808215bb0edd82eec2f766e0104fc85f2c10560a2b0f1585394148a1e45192f82f2c3c36087b0e5585c6c16b61d3b0afd85b6c3b5616fb0607871747622145f046887d44423e3fc2be90c5fc42b8656212d8095e0439c23b1105e5830ac2f960a2b0add853ec16d60bcd0be6886443efa78410ef18742446215621860085fc413a215d10acb8b3fc12f23c2f3a1087bc413e20ae10f228285c38ba1c56ba10c953c2b855421860085fc42b8617ff0b6a9b604f18209d10ae8877443d1209890acb872042d020b090a448279c59fe0b8504bc827c4785e1c6b0535859ac3e3217cb0415828ac15561e1b0acd8281c395615eb0b8d856ac3cb60bbb057d82f342f9a72c105b285f8c3e4a5cc105d1879642ea20963054885f646a761768b960c570c3c0a0be504f19f3063ac60ba2ae60c570c2fc61f2505d18254412c61fb50bbe5e306180217f10ae196c0480826d41046285314165e0b8505f28296c3cb6095b0be5828ac3c560bcb0b35876ac762208d10ef8857c439821fb10bc05b5062fe257810e7082b842cc23b1105e587f2c1856092b0be5820ac1456152b0f55823ac14b614bb0add853ec3a0e16ab0fad820ec16d60bdb0f03859ec179a17cd10c888c84f0821d090ea688c446aa20b850a575e1062fe2178913ff85f2429ca0b850f228879a808317f10ae187e34155e17cd05c29b802af0317f1194194e04772e2cef0be682e14e7030b491bff54e064ffe17650a7282e143c8a2c5ab6c0c20043f9a09f92f8085f943fca0815040b851bc2e3e0a9f2d8097a0471be0a433b8057a062ffe15a105708598476220a1f05e587f2c1856092b0be5820ac1456152b0475856ec29f61d070fad820ec16d60bdb0f03859ec179a17cd119087d34389a161f0f3a8b84471815f01983f8b3fcb6021fcebb80cca0c59de27ff0bb28539478555b018bf88570c2ffe16d504229b804179a17cd0426948043e1208a313ef8296c2cb61e5b0be5820ac14560bcb0e5d859ac7622174d0458877c2dc030c010add82eec2f7617cb0515878ac1796166b0ed58ec445cbd52018bf88570c4ffe3b9705e282f342f9a0b4905a68dffc76220bcb061585f2c14560a5b0a7d8781c17ca21910bf182e8a6fff3799184a49ffe71ee0bcd0be68b7fc76223bad122f4b7fe2fe2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eab0ff58296c2b76157b05bd853ec17d61e070fa88c194173239010a5082f2411d21f1d0b8c82f943b9a15dd04fc8758c17460abd0bb185df42d7a70990ec685e343ebe1e8f0f3a873642d6a3be104595c266fe3217130459873642d1d7f198fe68270c2ffe1d330f59829cc291608cb0b9287cb42a4609390f0a85ff438b260113b385f46618020bf10bf8826943f9a09c30ae19a1a488d25a6934f4821ec38f6167b0be5828ac2a561eab0ff58296c2b760b6b0f03824ac11a21f5105cc8e404122216910a5089f7cacd2178116d087c442e2217890a2887724179241e905f287734168a15a50ed282e943f4a1d63164882e8c3e1a170d0bb18757c3e6e0a5f050f8217c12be1c8f3fb487364116614b30b898224c291608cb05a587cb42a4617fd0ea15a7a6105a1dff04368cca43eba1e5ea0f4c5fc4134a15c30eff85ffc2daa087b16d085f2c3d561feb052d82dec29f61f5105cc87724179208e905f287734158a1d63164882af42e1a1e5f0e478793c2efa15b90e6c85af465e17f69860085fc4105a15c30ef6821b410f61c7b0b3d85f2c1456152b0f5587fac14b615bb05b58781c125608d10fa882e64720214a113ef85e042e22566916d085e243b920bc905f2877343ac62c910b8687e7aacd317f10ae187e34109a1dccad34c77fc2efe09dd0b2f5c9a61802087b0a3d85f2c10561eab0ff585aac3ea20b990a508254288d31dff0a7a87dd43cbd68698eff82ffc3cfe09dd0e2f581a6180208d10fa885c44ac616fa9860085fc4105a15c30bff85b54395215992114828f4412a1d7d19948aed42afa087b0a3d859ec11a21f510be5820ac2a560ac10aec852ac2b760b7b0b5d824ac2f020a91055e821442f22088905a48748c96517aa984d2822cc3a961cd905328550aa553083304d982fa43a717ca9844a826f44ee61654a654c2fc4138617ff0ac685e342e2e16d7049a827cc8e5215f2a854c2fc413861d450fa28579c3e1e0b570a6c822cc296647298b898224c162614f3365852ca617fe16cd0ee6824fac65309a50fe68270c3fba0c3d0ac785d3c2b721539117887d62f253080104d287f343a520b290b1b828dc2b722fed0fac578a63be609930b59538a63a721523168b826cacc5309f30e859e8a6129a1d34ad14c7f343e5a51c9060198042a4531dc90bc4588a639ea15f4a114d83242f960bcb0ab582aec10f60a071c8090724af925bc930148825290530b830430922c416a9602984168570c665214f50b1e85df456961f50abe4c77fc17fe167f1994879fab7930c013764879a42f0208510bc888254105a15c31994853d42c7a15a30e5185df42df620310f1585eece39316cd0ee6547263f9a46710f96507263bfe09bf1994876fadd9366c92764ccca4412976c985b287d22ad931d750e3a59b26180217f104168570c3bfe163d04d18568c2efe14f50bbe873ec3df6082b0a95857ac175608d10fa882b043ed21781044885e442f1160c98eff82ffc29561eab0e3582c6c2f360a5b0add855ec29f663490bbf859fc3a2614f510c858d26180217f104d2877fc17fe6e71054485a243a1266893784829fc3cfe097f04e38725c3f6e08ef0a4f852fc185e1edd05ae8277466521d7f0e2f851ec38f60a7b0b3d82a1410560a2b0f15854ac16561d9b0fad8546c3c0e0a9b04958e4042cf2778904e4877243ea20b5105ba82b042f021e9504d05de26180217f105ff82f94a2e20b51046885a443d9217910a2887144ee621675050285e04169e14df051285abc3f021ec10bd185bc413ae0b0d303882e84292a15b10af494cc42a42224b04a959a262fe2082d0ae185ffc2daa1c690f3482a44c7a20b510fe5830ac12561dc905e4820ac1456152b04438781c2cf63901043682f943a3a0b1d0be287f8c17456f09b70499c24a2e260f0ab84c53d4412967098600820b4e2121e070515830ac38f6086d0b8e9942417ca09cd046887d44158217910bc059426180217f104e487724e9e20ac105a85c4262fe21dff1c8082f943b927f710fa85b82610020c010bf882694105a15c30eff85ffcbee260f1048882b04e1e20be50b5282724114a1dc90be4857c43ea215cd0b3a853d43eea1c4d057f8209c3b2e167704f787a7c2b7e0b7f0f17856bc17ae1e5f0f829ebc42eba086d0a3d871ec2cf6082b0515854ac16561e07049582e8c2f02154d0ee0826843fbe1f150e86858542c6216550479853cc2e26089305898764c87c20b4104405ebc6105a15c30eff85ffc3dfe15dd058685c74e9e20ba30aa68c35c3fbd74f186008581c3c0e082b051582cac185609a10bc05c3c63bfe1d13059f583c63bfe08d13fb8c53d4167d5f71860085fc4105a15c3057282d94a2e20b510bc882f242b9a1d630512829a42f021fcb0615824ac10560a2b0a958221c3c0e167b05d1821b43a3a0b1d0ff1545c6180217ff0b6a82b043db20a90b738d9ec441294e718e4182d8aece309a50ea18304c84e1467192218300c84e15a718a4587a2c2e260993047987a4cd961427184d28270c4a8a2d56b638c752c2e9617130b4982c4c39e66cb0bc38c20ac2c0d5871b31883002d0e30af50406521c6c96248b12838c2e0c72c5607184008270c11025eb10a4993ec617061c932bd8c732c2a4567b18bf88570c17fe0b5d1994851ec38f6167b0415828ac2a5608fb05b58781c1256390113ef946c42f121f8d0426872fc29ea1dcca8d8c5fc411124eb12e5882342bd6325e31cb19b2c29d630c010bf882b043a92178105f29f2c42b860be304be87d4445821f910b3e5f2c62efa5cb18a7a8edd2d96308010bff8220487c27f10b258c5ffc3aaa165521f0878545b9548b184e1823cc39e617130b498522c1196174b271853cc611220838bb98c30043aa217910a2885e043cb20a690fec52cc63aa616930e7954cc610020bf104d299a44e6a26ae10440852542b621d550eb8823cc105217131591524c61386095305a985c4c1326148b046587d2c9c6371510a915d8c62d261d52ab18c5284cc63178104a887f2c1056) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34e2a272c26942ffe09853bb28978c2e7a43e1047b85c3cfecb5b110eaa57d962b0617830a82852baeecb25e31cb195b62cecb08010a4587a2c2e260993047987a4c110235630a4a95b642cad5d6584168570c3a3a0b1d0bbe853ec2df627610be5878ac140e1f0704ad85eecd14a7e6599f282f92bccb0c0104168570c2ffe16d5047e853ec39f616fb0f7d89d842f96082b0f15854ac1796087b0503872ac39761e7b04ad85eec175663d105f287734179a08d1056085b043ac60ba30ba685d8c17ea52a50af6897b28f4b23b51a0a87d442d2243a5047e89714702a0afaa1d2ccca416ba087b0a3d85f2c105614fb047d85df42d7a167d0bb192696138617ff295282254c5b217130479859543aaa1dd5055a85fcc11261f130a6590f842a46173d0f2b54a963f9a09c30bff85a3c2e7a0b3d11a25329612061d42ba52d69c43e5954a5840087f34c50a1529205288252d14b15c305d18e3843fc550a5843d8da0460c940a585ff87b7413ba4fc524129a494964a167f0a7795f24576a30653b6252c962b861d133c928568c8f8a21912e92c53ec3df617cb0a9582f2c2ad6452585d588b02f24b3329305c9db12d24b17f1054487424d84a1d13291287e7afc4b09c30ea18752c1696171304498232c13960a630a9156896134a09c30fd28304c9c5152258bff97e14ad8a1e7526625709618263842b612c2ffc2ffe167f04e395f2438be2bb52b6290b14a021482585ff859d429ea0b750b3f8271c38be56c5376253f1617fe1cbf0a7a91ee2cf8b6ec523e2c30042fe2082d0ae182ffc147a15a30b3f853d43a2676c510c8980a429f60afb0f7d85f2c1456152b05e5855ac18360bab0bc482e6411a214a11e325bb1666525cb13b62ddae4e4d156c58bf882a242d1208c90e849f31476e94ac58ae185ffc2daa1563055e50b1616ea3064be62c53d43a267f452662d5314c172175eaa62c20b42b86163d0f1e8864415be14fb13b0871442f961fdb053a5fd16166a1d3f060085fc42b8617ff0b6a8cca4682a3fb5043d859ec11a21f510be5854ac122216910bc8877241792179b052d856ec16f614fb049585e0417ca1dcd0fc087c44389a1d6316d18289417460abd04bc85d8c2efa163f0b5e8745ce48b08010bff991143c2a08690ee985c4c162608810a4a9d362c88b08010bff88ba43a6a14953f48827cae08b1fcd0f96821a4291617130ee957e1610020c0105f885fc4134a0bff0bff85f8410220c1105638271c178e14f50e898cca4a7723415305c821ec2cf60b87046887d442e8e72690be5854ac2f221dc905e4879d414b615bb049585e0417ca1dcd0f8882b14389a1d87049a856e4bc5208d8b142c200418020bf10bf8877fc17fe17ff308285f8410220c1105638271c178e0827199487b7413ba14f50e89821ec2cf61d4729dc8d054c17217cb0a95823443ea2174739348296c2b76092b0bc88772417921e750bc082f943b9a1f110562871343b0e09352f1485362c20b082d3e8c82e54eff27805043d85f2c3fd6157b05cc87c74980a57092102528162b860be50fe4820945ec142058eff82ffc3cfe1edd0ebf5301614865cb10aee5501610021fcd2c0285ffaf00b57092be456016116614b30b898224c1626148b0a79822043e5a14950f0a85952eff3082d34fc8244411a21eab0ad582eac2f960a2b0a95821ec140e0c1b0ebd87bec83f2390105cc8290c3e3a15dd10c8821b2d3f3637923dc9ebe483f20a4337dc507e63bfe4ef90bbf87b7439fd4ef98416877fc10da33290bae87bfaf5f30c010bf88570c2ffe16d5043d871ec2cf676b90be5828ac2a561eab0ff58296c297615bb0f03824ac11a21f5105cc8e404294227df16d085e0460ca171139348772417920be50ee68758c2e9a1f0d37dc822fac6f30c010bf8826943bfe0bff0bff859fc3cfe1c970fdb853bc293e1cbf2be48aed46506087b0e3d859eced7208d10fa88c19413ae17cb0515854ac169e14df39348296c3c0e092b0f3a85e443b9239010bc082f943e220ac504c7856e439b208b30a599c1e62e2608930589853ccff7343e112b19b2c2df7347b90e9f982e4a7724139309c51ee63bfe1dbf20e48744c10f63da32b3454ee6180217f10416877fced72086d199487c742bde0b9932ac87fac183617cb051582f2c2ad615ab0bc4823443ea217110fc885e02ed730c010bf8821ec38f6167b0be5828ac2a561eab052d82dac3c0e092b046887d44720214510fc889f7c6e8144b9843d871ec2f960a2b0add8781c72022da0b05cc20b43bfe53390be582f2c2ad6087b20e4821b466521f1d0af782e6445823b99060d54ce6105a1eab0ff58296c2b76157b05cc87c7410da15dd0b3d8744c6fca152b13ef959a44f495139a26882692c27372692764504e610020c010bf8826943f9a082d0ae185ffc2daa0a890b4482324cab2086d043d851ec38f6167b0be5820ac1456152b0f5587fac14b615bb0abd82dec29f60beb05b58781c125608d10fa888b04173215dd1c8085a4429421dc905e4823a42e323b8105f2877343e220ac50eb18713417460abd16d185d8c2efa16bd0b1f854fc9db20b290b1b828dc29b215b9045989f8412714ed9b9ac99b642d1d56d9a1f087552cdb309a53c6c973642e261eb3316c8253ca5b315b90e9c58b662ffe1e75044a9d362b9b309a504599756439b174d985ff82fcc3e1608cd0f5a5e366134a1fcd05ff85ffc3b4a0ba50fd287364116614b30b898224c17e61f0b05a58550c2c3a175f0466879d43d6973598b9f94964c6b309a50b479b564bab315b90aa75b566eab220b10e6c5d5663d661d390aa7595662fe2082d0ae187474163a1f1d05cc87fac183617cb05158281c3e0e15ab0f2d82eec72021f510ee482f2417ca1dcd0ff19f302a4b30bf10bf882694105a09c30eff82d142c4a15a50ed282e94b732086d199482c743e3a08cf05cc878943fd60c1b0ad785f2c1456159b0ad5854143d921f50adccc300417e217f104168270c2b8617ff0b6a821ec28f61c7b0be5820ac1456) (ReplayFast.packedGroup 6 0x87b3856c281c3ff61efb1936502b610020bf104d28270c2ffe1fff3ee6856343b1a178d06048219c28fe14f50a3c9c0b42dae09852816823cc29e61cf3057985c4c1126169304c982c4c2ea60bf30a45857cc3aa6153321f0950b4576a080f291682204122a163504a0879041332722d8f3282dc2a45b080104d285254396a0c21041087a643cca1d70aa16c5ffc3ea208d10b4882444396a32a10b1a5c0b656ea29aca816c5ffc8e9a5a4d058987c4ccd22171304498718413e617f304078d0543ea208d10b4882444396a17950b1a5f736a2ea5c8d2ae68b9b29b9b48b138a8941c2ab9b14f50a3c822fce49a29ad0ffb9073415ad71cd9fb185ffaa39b09990ed487cb2839b080105f8826942ffe1c6133489f23411e614f30e7982bcc2e2608930b498264c2ca6175305e9857cc3aa615330a8499d4418521d7105b8876c42fa21fd10524821242c421d350f4c85a643c2a4f4d85dc851a2ee9b1dc505f255d36e2a259b4b3a6c23344941474d8bff8245410c20b54b5a6c2fc4134a1fcd04e185ffcb49a0b130f898524c4bc6171304498724c3ba608b30f658552c11a617330e658210c2a12152306168271416221e4d06098298ca2727a4d8401821a2b49b080121f08958c1101724d860085fc42b8617ff0b6a87c646fca3fb51a0a8830c3ea208d10b48877243d920bc90a2885e4412220be5056292bd42f960bcb0a4d8566c10f61f7b1e1285e046652081b060d87e043e220ac10e60820ac14561e9b0fcd872ec17760afb0ee68ba846e5a1f7d0e268758c2e9a0bf504bc85af48faa0ba3057c85d8c3cf2150504749c914134a168f0aa7856e4cdb254050e6c5f2366ac66cb0ae46c26943ffe16650ed282194981a1d670a7a851e4c11a29ad058785a143fad608d860085fc4134a15c30f8c8fed4682a23b5106187d4411a21fd70b48877243d920bc90a2885e4412221f050e4282f94159e17af0e9785f143b8a4af505d18213c2f96176305e58566c10f61f7b1e1285e0466520c1b0fc0828ac17760afb0ee687df4389a16bd23ea8541411d21d3939228dbc2981b09a504e187a14150a088504c28ae6485ea1dc30bd18b9b4180217f10ae1853d4e2ea1d570b2b8555c114a3fb51a0a8830c17461f51046882f94159a16910f64851442f2209110ee292bd42f960bcb0acd821ec3ef63c250bc08cca418361f81051582eec15f61dcd0fbe871342d7a47d50a82823a4e48a6358a57ac52ac4b8a51710e6e9529285eb09c30ae18b9b429ea71750eab8595c2aae08a51fda8d0543ea208d10bc88244441860be50be28771417461e570bb18548c11960acb0b8985a4c3ba608b30f99944e439524d750be58971439ba40a4a6bac30041796087b1e1285e0466521f812018851b410d1717591da8a6b2a2eb17f104d287ffc2a7a71b50fb287724394a16a50452929d43ace0aa70442911d294eb082d0a7a87d443d560bab0be5854ac3ef61efb047e85df43a3a167ca23ac26943f9a09c33dda9f6d411e61cf31cb185c4c2d26148b046585d2c2a461d8304099ecd43e597bb58ae185e8c17460a070be587aac5cda14f50fa85f6d6b66a2e6d0a7a87d44576a29ad0eab8595cdd6a34e2acdac270c29264fb112f15c6d697aa2e6ca8dac2bcc69ea09930a30854cc3d316eb584e182e0c408e1523242893d428d6b09a50fe68270c2ffe1d3d04318304c3a861d4b0ba585c4c2d260b130a45873cc9ea258110f965e2d6134a1fcd04e1877fcb66a08f30a79873cc2e2608930b498232c2896174b0a919e4d43e797b358f368750ab66b73350a4a82e843aa9733584d287f3413866c7136588524ccd221c9304308732cc46a15233c9ac79b46aad59358bff9f8d490e21495303897ac4122a4828bf1ac270c2ffe1dc30e9e922c45b9664b10a4a9b2c2f46b08f30b898522c11961f2d0ec18548ac46b08010fe68270c11025a712f588524c3e5a1c930ec195ec2f06b15c30ff4821643fd60c1b0be5828ac2936159b05038796c140a0ba305f285f142cf147d584168570c3dc6089d0b3e52f5629ea147921ea822fac7ab55d5060050f56180245952dca9475411fa71d52aeacd05466521f510468859ec2f221f11183a5c756535a46d4a8eac300429f61efb0be5854ac17960bab0fa8823442f222880a36ac30042fe209a52eb2905543d9217913eaa823443e22178105e587f2c2c5617cb0415878ac14b6157b0a7d82fac3b3608fb054d82f943bba177d0e8c8771428da167d0b3c85d8c140a0ad704c299e54bf2a43e10a4a95e543aa97d558600820b43d5609ab0be5820ac17961e1b043d85c6c2f021e59043687c443ad21fd8a0aac3004105a1f510f55826ac3b560bab0be5820ac3c56152b05e582bac3c36087b0fbd8281c2e36095b0f7d928143cb2086d0bbe851b411da167d0fec85d8c3e2217810ee0821c415ae5f9584d282614cf2a6cb12bcad22c4295d6795b3488b72c38c20af6adcac570c28a226810fa882f943d560bab041285f2c2a560a070f7d82e8c28fa177ca2cac30042fe2082d0ae197454ed7214510fa887aac135615ab0ed582eac576a17cb0415828ac3c56152b14d6877ac3c361f1b0a4d8566c14761dfb050387eac3a7608bb04ad85eec3df65e650b2c82f942efa5d65055c851f410da0ba30fb685db43ac617c50ee685f342cf215c90f4682bd418861e0d0f02872c429022946ae8ac7f342ffe16d523d28a6b4bcca5d65290a85f2c29561eab0abd853ec3ea208d10eee85df42d220a910a3685af43f0267650f968225415ae44e50ec192692a42b082d05e582bac3bd6149b0acd821ec3ef6086d0a36823b42eda60150fa89ff943b56274d05f2580562f221d192b725ff96180209a50ae187d4413561dab05d5820ac3c56152b0f4d87e6c2f761efb0bbe859f43bc617630e9187f243b9a0bcd16fa828942fea0af92952879e4112a08710bc087e0415ae09850ffb8553c38c27f64ab72c30042fe209a50fe685ffc3d9217910bc087e04ceca1f2d044a97d9489ca1e570b2b85cf43d0a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47610f3085d8417960c2b049585f2c1456152b0f5585e6c14b615bb0a7d8781c2cf62191199487df411fa16bd0a9e9edf46dea1dcd04b182e8c2ec616a505de82f9410da372d0a36852f4a9ba168f0ba885a44d60608f30b898522cc5b21f2cb581d1d34d6994b038e9f87ffc857a0b050b72827942eca14e5217e859d495fa71fd27019eef48dfa16450ec29f80c29ea1d6725be82a9afc071dff0f7f92df42b5d4e038eff87ffcd40646fd052282f5c29ea0b26b501c269413861dff0bff93ff429ea0bd705c287914108a15af0f7f878bc428e146127a885e84b36a30810ee18304c100646b50f6287934fc494ffd84d28270c2ffe1fff059382e143c8a084505538759c394e21470a3093d44162659b516e585c4c3b860c13040191ad43d8a1e1510e59f892e3fb1dff0fff97bf43cce157505d357bf63bfe14f50eba85b7aedfb1dff0fff9fdc43f4d46fd8eff87ffc114e14f5048752bf63bfe1fff0adf853d410cd42fdb47e87334b2fa163f327e9aef4a8fa577cb27ededf42ebe7bbd0ffb563f696fa14aeb47edb6f42c7e6f7cb87ec5ffc2c2a16310b01857d2fefb160b383c8782adefb597d2abe91df4aefb1ff733bec5914117d477d8ffb9edf63b0a14af0baf92df62ffe1e7504d29d5f416262dcb2cda85c4c2ffa5c24babedb4741385557dbdde85d7acafb6a110bc0515f6145615ab0fa8565f6e2fa1f193cde82b5ae2fb7a7d052282b5ac2fb14510fa887aac175617cb0a95821ec140e1efb199491ef2f4fb79bd0b2b569f687da1508b53ec2fc4134a0b130a4985c4c3926095304698542418521fd104b8551f63bfe7bbd0b6f8577c2f0a1f2f392e8253c28a21f510f5582eac2f96152b043d8281c3df667bd976491ef6dbc21f7cbddec5ffc3cea4a1cb5dec5ffc3ffe0ba70eb3879d42c8a08a7250e996f2db7b4ebd1736536f62ffe16d52cde556f66bda1752b2dec7ffc164e79bd842297a82b37b15db0fed82b54ca7971bd84d282d4c92620993040982e0c3e961542a75ec7144acb976bd9af68550aad7b17ff048a8744418620ba90ab892af6168235e30aa954af62b76533d0bdd50af6ee3a793d1736572f63f9a0b130f4985c4c13260a330f459a044fea21f2cb45ec51d4665a0a74b85ec5a4c126550bd840087f341626148b1bf982202de7b1d190a8253cf6100217ff27a882204122a1554bd9ec5944a8b95b3d841687df42efa0b6d256254cf62f961e2b043d8281c2df63d42b69ecc98c3c0d4d3d860085e045486545cb29ec794438fa0a74bc9ec2fc42fe209a50ae185ffcc0ba20950e89853d428f2702d23ee82f24399a0acd0ae485f243ea214d70faf8f78417461eab0ed58aed42f961e2b05fb82bac12b61c611f929281417ca0bcf054782b142ac60bb9250882aa494ea0a33051c85c4c65e61753101151f76a6ba175ebdeed4f74d3ba17cb0add95b743b9953dd8bff85b542f8a7cdd0be5821ec784a081b060d820ac14561cbb05dd8a8d2d3bb087b1e128cca410360c1b0415828ac3f360afb1b9653b763e1a57ed05e655b762b860a5b1e7f8b242f5bb082d0ef58526c2b3616790502878142d3a1d18be6ec296c2b760be50ee685f14592154dd860085ffc2daa178105e585f2c29560a5b3ba682a42c1bb15c30ed58b7d43c56095b0bdd9f992eebb15c30fa8876ac5bea1e2b0e9185eec94ea09630ee654d762b861c51285287d44acba1eab0ad5876ac175616a50be5828ac3c56152b0503822ec3ff617bb0f7d82e8c179a1dcd19369d9762a9a1e8cab2ec20b42ffe16d50fa88828c3d562c6d322e5c97638c2525daaa898976146609330b8985a4c162617530ea999d42a8bb08710fe4591762f96175b0aed87f6cd0bb0ad50a3a829d4293a1594b02ec26943bfe749d24ce85b7c3dfe1d750e28873342a265d9d0fb28ae642d0a170505eb856bc2d1a17b11f3357676134a1dff3f8e942943ea216850f828243c2b5e551d121252676134a1d130a7a851e4e05a7c9d0b4295a7417ee4bad0aef55a7638a250a50fa887aac2b560bab15da85f2c1456152b385682c3af93b1fd70a6b87144a14a446cba4ec26943d0a098515cc9fc743a2614f538ba8595c29ae34150e2887d42fe3b1dff0b6f82f5c3aea21f8bb8ec5ffc166a1e752b0e88252f63b0a070f0385f2c14561feb0615871ec6f89431d841685db416da0b62b68ed94743b8648b13fdc5547615ba41f8b28ed21c4292a6cb12d389b1c49b99491d85038781c2f960a2b0ff582fec38f616c33ff687b0aec3b49d105f2558763a2640ad2d0e851e45cd95a1dbf56937b45cd94a1d840082fc4134a1c610b4299a44f91a08f30a79873cc15e61713044985a4c1326175305e9857cc3aa615332b3685422ffdb082d0a2c821642d3a1eed043655fb62b760bbb0bdd9efb62f960a2b0f15821ec140e1ffb0b7d8c9b287db09a50f829cd42bbdb15bb141282eea9bdb14f5381692eb4c0da546d0ffb8200417e209a50fe68270c2ffe57ad0479853cc39e60af30b898224c2d260993058985d4c3a661eb30a458232c3b260bd30af98754c2a664f510a849f9b42cca1da50b4285c1412ae1d570452915b4110209150a889b5b43e5a1da905a0829243c621d350e6b874f4167a1f0d0a918716471e63e670ade85a442a716d6d84de82ba43c720a990b54871628adb1fcd0e7482644153216390e9c87164137a1ea90f965f9b610020bf104d2989b412ae566d8614875c416e217d10fe882924109208810b10916b2c4db080104d287f34ac2268110edc947341101546dbb5c8514488db1f510f55856ac175617cb0515854ace159606d8bf882f24159a3de10fa8893349aa21eaaabd6c2004e39a3563044099a4438c20ad6a5d6c7b747f6a25c50be5821ec784a5dad860d8286c14561e2b057d8201c64d945ad84d287f342ffe1e990b4c82ee428d21e1504b6874d2fd5b0bf104e187ffc2b1a1d8d0bc68302410ce14f5381685b5ca05a08f30a7985c4c1126175305f98522c2be6542d2a56c7aac2b560bab0be5828ac2a56) (ReplayFast.packedGroup 6 0x16fb0415828ac3c560b07045d85eec16c617cd04418540c3d1951738bf8820b45d92431d047685db418860b070b8398ecc10560a2b0b3c826ac133672738ba8879243df1627386008570c3e8217410a6087d2429d61ceb0415828ac13561f3b0edd873ec2ff60b3b0ba885f3464da1fb50f4685df42cc61e0cabd9c30042ffe16d5046085d042ea20bd90fda82af42ef963b3860085c8416420904aed9c300438fa0a5104dc95b243d421594a2d9c5fc43d560a5b05bd853ec17ca1d490fe285d443f6a5b3caf59d30cc81656eb384168570c2ffe16d5190459ace28f22094a359c51e4167d7ab3b55995542b5672a432cb15aace134a09c30519824cc2e2616930a458232c2e9671510a9182e0c54c564b38eff87ffc72021d130f038799c17ae0a2b06158ec42816717f10ae185ffc2daa0ad7269985f245cda3b1105e585f2c297615bb0a7d82f343b9a088d0ba685c8c73a22094a699cb9b4ea6717f10eff85ffc2daa3b1105b082f2c3f960c2b0be5820ac145614ab0f558296c29f628430b758781c179215c90ba882a44940a21910bbf548ce2ea262338ba082a4284670b850f2282114148a21e6a619c29c4f24646d3326985b942eca48330baf5a0ce11261552a419c77fc3ffe1ccd2fe985dfcff261666afe9d3e4c180249d3104a9af4c2e8265d30f5585d445cd96bd3860094e8cb2c617810be5824ac2e5614fb0a95827842cf61d99160e5974e2f96086b057595a8cc62569d38be585caa93a70c010bff85b5416421f210fe485bac3dd6082b0f158776c187627aca369c30043bfe1fff0af28e4043a260a070bbf8799c2dbe17cb0e66871443d56572329d15934e412a43530e6685d7ab1a7082d0ae185ffc2daa14ab0f558296c29f6175105f282a443bb20ad90412823f42efa0ba30e8e8581c1056089b047d8f3d286a70c0104d287ffc90a61f650e728ae6428f217b9043c85a142cce0ba70a539c974154e5e5329c995a8abca70c010bf88570c2ffe16d50e9087b242bc2172b0f95822ac2f96082b05158a90cf5ba1e9b0e5d82eec3e8208c10f7c82f343b9a1e6305fa85d3290a71fff3c8997e4c2cce0adf3fc9c71448dc55f93bbc985d7c9f271c5117365de4e2ebe0c0104d287ffc9e266593045385a14bb2653938be585cac2bc214810ef05764e3ffe56a326de82a9ca4ba14a6b2c9c3004c3261dcd0add85eec2f961e2b3b919658ac3270c0121499868c180215c30bff85b5429561eab052d853ec2ea20be50ba082a443bb21d633f8950a4e180215c30bff85b54ad4667230be58553429561eab052d853ec2ea20be50ba082a443bb27f13a9d197c4e2efa087d05d153c4e5cda47610bb09c68c1796092b29d185f2c2a5614fb2989c59ec583963138a3887f22862715c30bff85b5414b614bb0a7d82f942e9a1563047e5e44e2fe209a50fff87724394a16a5045291b8ccdc60ba705538529c3e0a725d045394af43b9a4a130be593f8a94270c0104168570c2ffe16d50aed87f6c10f60a072cb182b5466520ba304608530414ea2c1d0f318258c2f7a1cfb0436820ac3cf615eca7f1c30042ffe16d50b9587fac29f651e30a4082304abc6147b0e3d820ac14561f5b041d82f6cebc70ad5345e5578e66522c1d0fbe85e642c0e17bd041582fac2e3151e386008570ca7461ee105d187c8412c65d631994823f2cdc778e33d7151b8ea4c60adebd71c570c81c61f2f04a79c97417ee476138d182f2c185617cb0515856ec29f61e07111587732f1c709a504c287c142d0a17af057b9ad0c8ec140e386008570c82c653a305d19658c2f96172b0add853ec17f61dcd04b1823f4e34609e10f909c98cbac717ff0b6a851ec38f6082b0515820ec17b627acacb1c30042ffe16d505e58576c3fb659a2a0b1c30042e8217510f55856ac175617cb0515854ac10f60a070ffd87bece4c7326d2a315498e105a15c30b1e878f443220a750a7d85f2c3fb55463860085ffc2daa6fa30be585d6c2bb61fdb056a9818e14ea14750bde87c842b296fa386008570c3d56173b0add85d44179a1dcd0ba094e8cecba0ba2a9d1c30042ffe16d50b038781c120e082b0515878ac10760c2b0bed9668e2f020ad50f90851d2e34747611ac08cca2c34717cb043582bace9461fc90a40851c2ed47148b0f9655a8e105a17ff0b6a82bac2eb615db0fed9ecf4d0b952a386009628c3e1a60dd0ba885d04964674a3860082f2c15d61781059087f22b1470c0105e68f99c2b7617bb059085f2c3c560bcb0ed593c8eae461780bb91c76acae4717410ba859c8e180260dd0ba885d04c6464b238be5856ecfa461dccb191c2f2c15d64d3cbe91c5ffc2daa14ab052d852ec15220be5041285d32f2470bf10bf8826942b861dff0bff87ffc166a1e7533489eef4573263833fdc823cc29e61cf30b898224c2d2617530e9985b4c17a614b30ea98542487da0c2931a182c1410ca09850e429050c9386177f0f338243c3dfe1e2f0ad7879848ec21761045282f2c3f960c2b2a6e85f2c10560a2b0f558296c297615bb0b558781c2ea20be505e485f14179a1dcd05d187c346aa149c397369070cd68647610ffb5070e100217f10ae185ffc39fe17af0e9782c3c114a1e6123b085d8417960c2b0495953742f960a2b0a9587aac14b615bb0a7d8781c2cf6175105f28cca4179217c50ee2823f43b9a0ba325188213c2a7a1c4d0a3682c44a27216490aa0821a2d6870bcb0be5853ec43226b60b1a1c2fc43ffe0b710fe885f441492084906249710c82866943372187e9ad2875143058785e1415ed51438ec287e142d9d41438eff8744c2a261efeb721c7fdc8ec20bcb0615824ac2f960a2b0a95853ec17f61e070b3d882544322326d045f5710e3bfe17ff3dc187fdcc88a1e150434944e45cda476105e5830ac2f960a2b052d8781c720249833dbe878bc2b5e0b8f04529dd32f70709a504e19d60cf16a0c1304318750ac70708010ba59b1c42d260a010e7996932eb071fcd04e185ffc167a173d2d9a9e8d472c549838fe6820b42b86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcb0aed87f6c140e22c1056a8b074135615ab1624820ac145614cd0f6682c1c2cd61d7b05d18d694184a1781218e8214410da17bd1dd25076e3f9a09c312f18910c2a461f630ec1979aacdb77b5b224d51b6e2b7617bb0be5878ac1796156b0ed588b02c5b768ab0bf850b6ea9b66daabe6dd336c2d1a088d051f5336e3fae1f0d0e6b5536e1002509b0519824cc2e261693058985d4c3aa6174b04409fe6cceb61d1f05b7878fc136e7d5ab3addc06cd6b67b5b856b822343bbd6b5b8bff858544886155514bb8300ca1797d5b840082fc4134a1fcd0bff829c4853615090fc4830a43ae20b710f1082f4410621555050a878543e5a1ded058b85fc4953617890ab582dac3ed617cb0515854ac2a76173b0a7d878ec38f6150704168570c3bfe0b3f0e9f8777c15ea2c1d04369642c16da154d2f895fe6e10020bf10bf8826943f9a082d0bff9126c853615090fc4830a43ae20b710f1082f4410621fd10aaa828543c2a1f2d0ef6826dc16de1e3f0e8f82c5c3a7e1fcf0eef92a6c2f12156b05b585f2c1456153b0f1d871ec15ea086d05418583295374c3325815ca6e139e27df0ac282cba8537776104d25f26e2fe217ff0b6a82a442f121c510ba85926e5d922c1ca24dc77fc3ffe1fa70e8f826dcdad60b3ea84dc200417e209a50fe68270c2ffe4a113fa887a643e5a0ae9048e827a43c3a0a1d0aaa82204142a16150fea820d416261f130a49911ac2e2608930e498714c12a608b30ee58234c2e661ccb052c8236438ca0a650ad2827142b8a15090e988548c11920b710b7187d34e036541b0f1f8747c162e0ad714d88777aa8371dff0fff85cdc38de15ef0f539d5842ead701b964182b5aa03708010fe6823cc15e6171304c982c4c2916153327a89f2aa8fd708292df55efae3a6264e0adf5c30a42a116beb84008522c3d16171304c9828cc3d264f51044085aa4133175eb840087f342ffe1c6105aa875543c2a50bd0b89828cc3d32091d04909d292bdd71dff0bff87ffc3cea76ab0e3093d44162614930f4985c4c3926099304798752c39961e8b2475963ac17ae0b27052b87d5c2dae5b6aac75c5a342c7e4d6aa475c747c136e40eaa875cb39451fa15f0a075c77fc3ffe576b0adf8219ca84216d6abb5c7ffc3f4e1dff059f96daebad66d6b0b4682b5ae6d717f12bf6959ac86d717cd3eb5c75342f115d6ba6b59b5aea8420ad6a6b5c26943f9a09c30bff939ac15ae088d0eef85854488616550a918225410265e6b8f968300c3a854e6b964187f5aecd70a1d0f5a559ae2ad60b6b0fb585f2c1456152b0a7d82fec38f615071936509ae1802156b05b585f2c14561eab061593c8c3ea1446b8fe682c4c3d2625e30b898264c14661e8b3fa887a64bf571e1d0f965beae2fe208c90e8497accf27967ab860085fc42b7617bb0be5878ac1796156b0ed585e042f1217110ba85b6ae134a168f05dc9daac2ebd65ab8ae182f342f9a23110515871ec3ff62ec90f618798c9a557eab852d8796cf7da095aa755d8974caa176ab840087f342ffe1e753348952ac11e60af30b898264c291615333e55dfd443d3209990f9685aa45b2154ab84009d844e39a0880bc55c518c3a8558ab8be58566ad15708c90e8492c0ae1570c291ae2542ae2f761dccb055c86448157082d0bff85b5464616f2b8bf882aac2d5617cb0415823ac3f961d6b0bc492cae169a632ab995c5df43a3a08fcb195c30043a4215510bc09b4ae3e821f48a695c570c2d9a0ba33c3885aea8a571f2f2c7e85ebab25715c30a7d85bec2f961e2b055d8256c56717e2b8bf88570c299a40cb251582e8c140e15070be5854ac8b663b14a515c5fc4a85614fb0b7d85f2c3c56156b04ad85e24184a0be4aa15c570c879615b50fda85df43efa156305f28296c2cb61e5b0aad85f2c10560a2b0a9587f6c1476087b0e9d822ac11761d7b0fdd82bd45d92624aa1e5c5fc4d5960be5052d8596c3cb6095b0aad85f2c10560a2b0f15854ac2ad615eb0f4d82d6c3a76177b0583822ac11761d7b0ed587eec2f121f8928c55ab2e180217f10bff85b54184a08250bc4855ac2f9614ab0f55948caa99717f105f28296c2cb617cb0415855ac160e178905a682d8a81970c010bf8820b42b8617ff0b6a82d94d09617890ab5875ac16d6176b0fb585f2c10560a2b0f15854ac2e5614ab0f5582c6c2a76173b0add855ec29f60bfb041d878ec38f61d1b0bed8541c15ea0ad505d18c9b4c4961c7d0bde87ed43cb2086d0ba88d4ecc465624b86008570c2efa3ba50b318258c3a4217cd04f087a343e8214c10f065a12e1802082d0ae187e24b9e617cb0b9587aac11d609eb058d85a6c3ab6153b0b9d856ec2af60b7b0a7d8741ca3161d210528855443f6a09e10bbe87df43e820b6d0fa482d34174657b31a768241aa3170c010bf8820b42ffe16d50ba8824442e821e4905a48224413c228f70be685c843e42708b0e3e85df43efa0b6d055e9302c10da147b0e3d820ac1456089b0a8d859643d71708b84168570c2ffe16d5370582e8c2c0e1e070483820ac14561e2b041d878ec38f617db057a82b5438ea17bd043682b5cb21608fd0a9e853b415da510b0f7c9b7cab217082d176485db43c1a1e8ca885c20b429da0aed0f7c87834ebe56e0b84d28570c85e60b6926059cbccafe6153d0b318255c3cae1ef90edc8555c155216c5100e92842981715c30bff85b542f7a177d0fbe8598c2aba1e8d0f0682bd42c761e3b0415828ac10760bdb056a95b22afe7082d0ae1821b414f61e2b049d82bd4e5e6153d0b3187be43c1a75f336f9c5c3c8322144ebaf9c2fc4ade669f30a848234ce0a241f2b4f9c269410520b710eef858c43f9d41f38ba98234c2e261c93051982a2cc4d956f384a98754c2e26169305898522c1266626cb979c23f416c617430eee50bce117a431d047e573ce1802082d0ae185ffc2daa0bcb0a4d8566c10b615db0fed828ec10f61dfb050382b5415ea0ba305a6989cc2f021d210f90871d438fa17bd0f52821b4117a5173160e873ec15f6) (ReplayFast.packedGroup 6 0x71978ae187ffc3f4e14af0eef85c34a52e17cb0add853ec179a17cd1e958b7fc159a40e1394bcf784174552978ef58566cde79429784d287f34138617ff0b9e82cf42a461f2d0f5e854743ec60ae30eb25225e10021e9932a88588411021f1304498794c3b614f17840087ffc2f3e0b5f0f0b82b7c174e0bcf0b869645c3d3265510b1087cbc1102158522358577c9dba736b35a190384c0d959178eff82ffc2ffe1fff0519858cc3c66171304498724c2de61d730af98202c39aa0975049a82cf4aecd4a17840082fc4134a1dff05ff85ffc3ffe0b3539f390b9c146616330f1985c4c11261c93058985d4c2de614b30eb9857cc101608810e6a825d485361509058882714aece0b3d0f5487362e7cf09a50eff82ffc2ffe1fff0e8885aa413320a330b19878cc2e2608930e4985d4c2de615f305858202c39aa097538559bb9e10020bf104d282ffc2ffe1509041482dc43a820a310f1a858d42e7a094ca173c200417e209a50fe687a6413324a113fa89954439526f670440827a42c42429b0f96875c415160c291d2e5bd9e88d61d3f31b387e7aaecf0bf104d285ffc16220c2905b882924106215150b1a58d9e117e1c8d36b382c5ceacd6d67862285e142d9d7567ab359faacafda4b7b0fe75e59e10020bf104d287f3413861c65053285694138a15c50eb88588411021f130a49972f411261c9304198772c11a61ccb0bf4854242a460a1d0f0e82b242dc57467840087f3412a61d530b8985a4c1626148b04999f2aaa0cf2d910f965819e180217f104168570c2ffe1fff0b6a8525c137e08890f918519c28be56690add876ec177617bb0be5820ac14561e2b05e585d6c10f61cab0bbd85b6c3b5616fb20708b304c1561f510468823f415220abd0a4085b04115a46a78faa85ed43b295aa785ca9b29cf14e1f170edb85dbc2e3e1ebf0fdf909ead94f15450ef3874dc28de16ef0bf7909eaf14f080105f887f342ffe6987059a9389c2e021f010a688734415a21e09048485a5c3d2e17970ab88254c3aa60b530b8985a4c1326148b0499873cc3e961e9925089fd4415ce1f2d0f74824743c3a1ee70aaa969ec2b0a16150a2b925ec122d4e278a8f9589aec4f355704d25589e10021fcd0bff85cfca04e15290594854042e5a09990519858cc2a66171304498264c16e614b3057982a543aaa15550fea820d43eb1502785f887f34138617ff27c398f1cbb8e1d110b54826642c6608930a5987d6416b217dd0ea2909eac78f09c3049182afc84f55dc7840082fc4138617ff2a638751439de080905049406cebd64ac70aaa878542c2a1fd5041a9611ce2f617130f4c82c4c2ea6148b0440827a461414ac7a9639ee1c3d3152c78bff828cc2c6617130449942f429660b3d17f05531e10021fcd04e1909ec17ba17dd04cb828b42f8667473dc387a6414661713058985d4cfb0e0880b3a3c2004134a17ff2c2385c4c1626175304409a91c2aa61d5305a98224c2d2609930a598792c12661cf30fa587a6494221d550aaa85ba4145e08350b0a87abc2b0a08d90bef8240c14ca497b0ea1853fad48f080105f8826942ffe429b0a8482c44138a0c29046c875c4296616210449858cc3d3158478bff8714c12a608b30479875542aaa08350b0a9221c11b14f8785f887f3413861f45061e909eaf70f08010fe682474124208810f898224c870f1773054a5f61e10020bf104d28788412421e99049985a4c3aa6429b24c35a61e2e7e5186a4c3c542418521d70a8c3c20043f9a17ff357d9ec1cfe0e0a330b19824cc2a661713044985a4c13260b130529852cc3aa60af32043879d4a9560b5538e6854a416521615244385d64186a0b58a443c269438ca16c504e29e9ea810f14b72cfd5fc1e10021fcd0f4c8266494227f510e9485aa4940d7b07840082fc4134a1fcd0bff85f943fca08150fd782c7c2c3e15550f3a823cc29e61cf30b898224c2d26175305f9857cc3aa656070a8482c4418521635052482dc2ac0f0bf104d2820a43ae214c90564872d2940f080104d287f34138617ff2cfd879d4ed5667650bee87f74107a0c3d0b1185f0cbbf60921044082c4c292617130e498714c12a608b304798742c11a60b550b0a9cfec16227beb19505cfee134a0bff34fd82364138a094caefdc20043aaa08f30b8982c4c17e60881061082ad2b3f71cdf36d55a7ee10021fcd04e185ffc123a092104409afac16261f2d0b8985f74107a1cdf04f9879d412696afb840082fc43f9a17ff0b8087c0439a20ad10b4b8585c2ae21e7504a98754c2e2616930a45824cc39e61e993fa887554123a1f2cafbdc531c84f56f7b8aed87f6c140e0ad5161059dee29f61efb0be5854acb9e64524a5bdc5fc4179a17cd0e668533446221789051585524178a1c9b04cd9414417ca08f90402879e292f71f0d329d5c5ee134a163304998224c2d260a530a598754c11b21c650b629e9ea8cf715f90ed85e9ee3a620b70ad3dc26948d76154304658304c2e26793aa13dc20043f9a17ff2f759406c9576633b05008245428c21d110b548555413320a330b19824cc2e2608930b4985d4c3d660b7304658572c3b261d530ba582d04db76449b0b1f9c06cfb770a952eddc58748d756dbb8be8858fc17e209a50fe68270c2a120a95041482474183a161d0eb88532415921cc90e9c8cbcc14ca15c50b718548a8d7709a504e18bb0c2a856abb8a31825329577080104d285ffc29160a8b35f585c4c392617a104a9828cc1166164b0ea585ccc94227f510f4c9584412421621052c855543aaa16150fea820d411b21c650532857143ae209030ea19f36c8935633b8b1f998ea867715bb0bdd85f2c3c56087b050385becc935653bb9b5873349db9793b8fe685ffc1466164b0ea592844fea21e990f96824743c3a155504a1858541205663ba61d9d7aca8761fcd0bff82d543aaa1e150f96942f4123a1713051987a62987742db0e30950ee9ea20b130a4985c4c39261d4b0e6599b6c83b6701b224d500ee299a0b4d1e1b57f6e1802082d0ae185ffc2daa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15530b85877ccddce0880a077c269429b214650fac5bdbe117e0bf10fe68270c2ffe45af048a991bcbade158d0bc682efcde6e15350fce9a13abadf456f0b9f955ba9adf0bff331485ffaaadf1fcd15049e9ba8adf09a505ff85ffc29160a8b0b898724c2b2608b304f98742c2e660b41289c828c4975e15c53d145e9bee4de1713047992ebc16a9726f8bff82c4c2de64baf36589c1dc29e61cd50449857cc3c69646f8fe6874b43b3a6f3721d785c4c3a6608cb25d79feba80df15c504a65febe134a09c32a879b1c429e646bb04498760c2966152335d7c5714a2714baf8bff879d42ebd53af8515830ac8ec143af84d287f3411e61d4b0aaa85874f55209650aa1516be100209a50fe685ffc11020b130a4987a4c2e261c9304c98714c12a608b304c58752c2e661ccb0f45944e414ca48870b0a932bc816e1f2d0ece9bcdc83b54caf8fe68270c39fa0afd0f21512be100209a50fe68270c138a7b2f0e6c853642b720c3d052c874cc2e6617130e498254c2926432ebd97c2004116614b30b898224c162615532197d58dc11017d2f840082fc4134a1fcd04e185ffcd59e08090604830a4bb9e702f3d17820f4145a1cdf3767879d42e260b13044082454ac6e724f0f1a5e8be2e7e08010fe69d6dc11020b130f8987a4c2e26089304c98752cdd9e154b0f4587e742ada25e32ba69d89c1085702f840087f342ffe152d0e96830b43b3a6ecf0b8982c4c11960881048a958dc3aa60b530b498264c39e61f4b2edd85552bb9f08010fe685ffc13fe14ff0aef879d48d9e0c2d044a9bb3c2e260b13044082454ac6e4b310f2a5bb3e12a61dd32b1b82dc43fa20868a367c20043f9a75b732675ab3e10021fcd0bff9163cb19e09ff040f851fc29fe15df3adb879d4c99f08813348859b4d1a158cf840082fc4134a09c30bff98d3c3a8a1f450e77877bc3cde1e753b5b822042a821fa91d908522c2e26095304599083ac69f1fcd04e182ffc2ffe524f041e8588c2f861cdf0f3a9053c2e2609f30e85878d4126a161504a65053e10020bf104d285ffc16261753044085424122a15410414878d416e2724fb419857caa49f0bf10fe68270c2ffe704f0ac685e34177e1f5f379b879d43f3a09353427c7cb44cba09f2b827c5cfcc09d504fb6388250ac09f080105f8826943f9a75b7044082c4c29261e930b898724c13261c5304a98752c11a61ccb0f45854243e5a08290fce85ea416e241db0e985163e100209a50fe685ffc2a5a1d2d06169643c3cde1f5f0aef92fdc3b3a550f2c4782204122a15410aaa85874a91e17130ba98232c758246bb041487d2c16e2099305a95523e134a09530ea58bd0c16e1588f84d287f34138617ff05898524c3d2625e30b898724c13261d830b0e8714c12a61dd30ea587b2c39961e8b0aaa9076c2a4609150bea9221c18267a4d05315543e3f9a6cb10eaa858744bc5590f840082fc4134a09c30bff879d4112a7c0f0ea287d14103e1d9d3b5b9b2c4110214f30e7985504112616930a598754c841f722d046c5f03e10020bf104d287f342ffe79f70a3f92fdc3caa1d55048a82fb411020b130f898524c2e2608930e498254c2fe608d30a84820a43ae20ac90a6487ad297ef080105f88269411e61cf30b8985a4c162617530ea9822042a12154132705e7de10020bf104d287674ed6e6f3736588220411e61cf30aa085c4c2d2617530ea99bada8def080104e1877fc17fe17ff05078561c3a1e14e70f078243c3dee0c0f237e82fdc101e08f7058785bdc11ce160f0a878744c3cea76b7044087444122a5d770ece82254c7066cb13ac188ba411e61713046591aec3b0615230fd19e2aabaef0bf10bf887f34138615c30bff9d6dca0ee70770a9e85cf4167a75830f968567429160a8b047e85c4c392614fb0e7d8564c11a61ccb0be5820ac168215090a91855ac140e0b070618828c41192176305d1873dc2fee178905a6830949ce17077ab9b901daa0ef17d1255e958da80ef1fcd05ff85ffca76e1f2d0fce98e0cd96276710a7985ff4112615f305859e8a2a76f09a505ff85ffc291666d10b8985714cc5175b7840082fc4134a1fcd0aa087ea43e5a148b054585c4c392609530469958dcdd6f0b71041485422ed6f1fcd0f4999a4413261d9d0fce8b3d2d56f09a504c285a14161d52b784d282ee4b54d42b7845a878d2f96f0bf104d287ffc28a6155305c8820a429921d70bc5bc2694853608290f588254c2d92171304e9502de3f3a0c030eb657cde11261c8ab79bc5ffc3ebe1e75265455cde100209a50fe6954dc3f3a1f2d0a4587a2ccda2171304c98719412a61e93269bc2dc4ea6f0a310440554deb4e25a28b29bdccac10594537841685ffc2daa40ab0e8e82af411f951378ae182e8c177a60aabf1bc2d34184a42f2b71bc20b43e3a1c9d0fbe558dee15609a4b31bc20b413d6169b047c873e43dda0b68b91bc200417e209a50fe685ffcb6ae1d3f306b854241192429b0414822043ae20b71058987c4c29265cbd223582b24299209b10b898224c39261c530519822cc106617f30b9987a64942217e9052c9e59c3a62091d050e85bd4e3ae41d70f0b87ad4136a09d50aea82362e3af6d670e97856142f5d41d78bf88553cd3e614af045f87c94acd67eab05f282f142f115ad78bf8820b42b86156b0f0d87c6c2936159b043d8281c2f1216590b5c8281410da147d0b3c82e8c178a1483045e9532ac1af08010fe685d4c11a617130e49828cc29260a8b0f4c9fd44a0cd5b57840082fc4134a1fcd04e185ffc3fe21f8905888271418521d7105b885ac417a21fd10524820c49e2e48970519858cc3c66171304498724c162617530e9987acc29161d8b0465852cc13960973044090fb43b827d870b1082084852e1cd9046c872a43d520a590f96828e4137a1d390ef6854742c4a1fa50e928560c2a4617a3053182ff4fb2e439710c8826bc2c5e14fb0ac285f2ca52d4397accb87e7afb2f0c010bf88774413ce16e70ac294a5c15f217cb0b4d5665ee32e69978fe785614295d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010bff8717517029f8159c087a2c3a2234e0cca0c200417e209a50bffb990438ba8b8115cca7e0429160a8b0f45bce042e261c9304c9b810412a608d30f49822042a221d110f2087c3cdd6de6418400877fc17fe17ff0fff969c558821647059b821bc11de09ef05f785a9c3e1e1e6f0a7a8744c28f276b7044087445d88252b70b7b7b1063e32f380d620c200417e209a56fc087c645732f3817020bc10411e61cf30b8985a4c162617530ea982204ac6e1e41375b7c1063f9a17ff05aa9543c530de041840085ffc3ebe1e8f3b5b874441101df81b6d5a7e06573246f6f7c0c200417e21fcd0bff8734415a216970bcb8585c28ae15710f3a8254c3aa617130b498522c39e6629145c0ce8243f99f3818b47ace063f9a09c30eff82ffc2ffe1fff36f785f742a7a173d059e96ffc39521d590aacab204124e09ff060f8715c3ace081f0a3f8577c2bfe1d7f0fbb871fc173e1eff0e7f9050c3cea14f52367822553d027ebf0ace87374e34662db3c9267a06100209a50fe68270c2ffe1fff0ec287e142f5e1d2f05d48220416261f130a4999a442e2608930e4987fb417da095304798514c136617f30e65879542a461dd504929581c156a1e390ec86b206100209a50fe68270c3bfe0bff0bff87ffd96020afd0b7e8289c3f2e1d770acf82bfc12fe09670f6f8744c29ea1e7538df8567411fa7ebf0a7d82bec3b0a1f850be5828ac3b5e092f05e58306c17524761044087e6416261f13047485c4c11261d4b0e39932bc3f4a0bf8e580c20042fe21dff05ff87ffde802b1010b2382f9c166e086f0bb7823bc15de09ef05f785a9c3cde14f50e899dadc11021f8105d487b3c3f0a7ebf38d199f14682a08d10fa8874243b9217912a6e6c4062ffe1fff7600824541752c201770091d343b3aba0104339d6dbdc030bf104e185ffc29e61cf3044985a4c2be61d532b1b92fdc2b1a178d0b1a6e8063bfe0bff0ace87674eb6e16c7044b82edc3e3e14bf0adf92bf43a267ebee100c7e14a286082f05e7964d43b3a75b6f600c20043f9a088137df8e0c3e80308010eff82ffc2ffe1fff0b3a879d43e8e09df0a6f825bc11be1e17056f879bc3ebe0ba70e5b8787c2dbe1d133bff876143f0a1f2f05e7953fc17520880bbffdfafc2b3a1cdd38d19beacf2495bff8eff82ffc2ffe1fff2a8f9a3fc2cea1e750fea87d1c13be14df04b78237c3c2e0adf0f6f87d7c174e15df0e5b8787c2dbe1d133d7f9fafc2b3a1cdd38d19beacdf527924bd7fc20043b0a1f850f9782f3ca9fe0881283b95af4186209b105a0958fc758154ff8fe687a4cb36a09930ece8b3d2d1ff080104d287f34138674bf044082c4c3e2614930f4985c4c11261c9304c982ecc11e6164b0ea5871cc11a61ccb0f459cefca8fe1d850fc29c5fcdf7e1f2d0e7e85bf4995e092f053282de2e2ff0bf104d287f34138617ff04ff851fc2bbe17af0e9787cb42a466691044a824943f0616c50ff6879542ff2161504d88780c2a121fd10fbc551fe3f9a1dff05ff93efc3e5a6fbf04938715c3afe1f7705cf87bfc3a264abeb7dfc7674b37d4fbf8eff82ffc144e1f970ebb8567c15fe097f0e899f6fae77f1fff04b382e9ced6e1d66bedfc7f343bfe4abf2cdf856743b3a1f2d057f853d4fd7d59bfb8df9dadc3ebe6234b8dfc7f3413861cfd057e9413afd7f08fd0a7d82bec3df617cb0515854ac17960c1b05d591d8456894abf8eff827fc2bbe15ff0f7f873fccd2214f5269f8929ae97f1dff05ff85ffc3ffe1f81048a941dccc7e092704ff8307c38ae1d670a3f857fc3afe1f770e3f82e7c3dfe1cff20a1853d4927e4d3f047e85674e3461cdd316d9b4fedf524b24a69fc53ec15f6553f8be5828ac1796087b060d91d847849493f85f8876143f0a17af0e9795af4186209b105a085424ac7f285d0ac9598fe17e21fcd04e185ffc887e41df0ac685e342c6a09f30af985c4c1126148b0a7987cb43b3a474ca21fc26943f9a09c30eff82ffc3ffe14fd0e7e82bf42dfa0a270fcb875dc2b3e08ff057f825fc12ce504f0e89853d42b3a08fd0a7d82bec2f960a2b05e5821ec183647611e1287e14125e16c5061882de416821fb30b4982e4a83bf1fcd04e196b7c2e26148b046587cb42a461d9d0ec197ac2b5bf0bf104d287f3413860bff0bff8564c12a608f304f98742c1682474d0f2a82f4414620c310ace87674129a1f2d0b1a8722c151608930e49820cc13661dcb046987bcc399615090e6a8548c119208290f9a822d42e6a176305928204c2dc61d710ac182e0c2d62514305f494b64dcbe76fd2a2f5857e3bfe1fff0e43853d4184d6e5f85ff87ffc2b8e0a97043b8727c38ce0b4f0b5787fa43e4a15050acd8766c2f96082b0ff587f2c8ec20858aa2fc77fcff3e08e51c808744c2c0e08cf0ad7820ac3fd21d9b0a825fe7e3bfe1fff3acf85bfc184e0b970f3b857bc133e1dbf0bbf8799c119e15af0ff487c942a0a78350ecd8bdc48ec1759f860085fc43ffe08fd0a7d873ec15f616fb0f7d85f2c10560a2b0f15854ac1796156b0acd8216c10f60a070e55853ac1836095b0bdd82eace5365669058b8747cc13e789f378f828442c2217510e435e27e105a15c30efe8733c175e1f250f025827e1802082d0b9487ca42f316f1f860085fc42f121781258f826bc3e9e1e190f9285412963f15c30bff85b5417460b4d061287d2417ca1c9123b08c3b2aa3f080105f887f3413861dff05ff85ffc3ffe1d450fa28591c17ce0b370437823bc15de09ef0ef782fbc2d4e1e6f040f853d43a261e753b5b82204122a57ef0ace8767411fa1f2d0a7d82bec291617cb051585c4c1796087b060d8564c8ec20b411e12830c43f0a1eceabf7c269416aa6c710a798224c3b2614b30f2582d0416b20a3106188259499496def85f887f34138617ff3e9795bbc3a8a1f450e77877bc3cde081f0a6c879d4116650a90b8987e743b3a76a2ab77c20043f9a09c30bff912bcdede083d061e8588c39be1e752077822cc29660ab30b5985c4c1126169304c982c4c2ea6) (ReplayFast.packedGroup 6 0xbcd05669ca5b8d2317f11d2b85e2481c2219aed48c5f342b7617cb05e5821ec81c2f890f948c522c151617130e498254c11a6e5110eb860a462f960bcb20706f2462b86ff112070912e5f1220bcd0be689a4411fa1f7d04b18778cabc20ba312e88736bf1230c010416856ec177617bb236d85f2c14561e2b0bad85b6c3b5616fb140987d4447e21f7cff88c2f2c18563a570be5828ac14b615bb0a7d8781c179a08fd1b7a87df3ce231fa10ed0822038e231ce1194161c462d1a6b432bf69d0844ffe3b11184a6ac468ec20c2b0495828ac2a56d3118f0394c4b262308010fa98234c11261c9304d98524c110216210410874e35a230bf1728882dc43ae21fd16a88c26c42a119511942eb944617e247eb04d2714462fe21645269f9ad0cacd6476132f092eb42f11c911bdee82f93122315c325e8872f417c60ba2c888cdf94682a08d10fa8824452822ac110bc77784610020b130ba9af0441101ce1185f88269410520c2961087584610c2c610cb08d34fc3efa087d1cf671846134a0c3159088554c16a6089304c985ecc3e96177905328790b64230bf104d282dc4ac6e08296108c55942a1255bd26576f04617e2429b05b887f442a11ac1184d282c4d8822171305328752c995d94118bf882244a4524bd0e208c2c4c292617130e498774c116617330434944e390231dff0fffab185d7c2d3e10453830dc2b0e15f70e878539c3c1e090f0f7b8303c8dfa0bf7040782c3c3a268b812ba69076c4bc68361316d85fdd7ec2ca614df0c5a443ea1ebe185ff85ffc297e1d7f0a6fa2e05edc1d3e18fffab9853dc2bde176f085b1dd5c20866def0c7ffc124eeae10eb37b7862ffe574d20ed8978d06c2514372f0b9b843e8de5e185f885fc4134a1fff75708749c3e4e1ea70ad38519c2cce156705d382a9c6a8662db5fb085e243f1215090e98820a429920970cf70c77fc2ffe15bf0b6f87bfdedc3574d20ed8978d06c2e6e1bac1afd8575c21e15215b8595375c309a5311a821a4d75deae18e89853d43e7e0b1756b0bb385c5c2ee61627078b8617e209c30ac6876342f1a0bb70f8f940b43ebdece184168570c3b5a0bad051e8268c2b4614ad316d9b4fcfd7dc4e18e8f822fc1802082d20ed8978d06c2a0e10b9487ca4396e0b995fb08306c2d22457cd070cd0543ea216910bafafd8617e209a50fe69d60dcec21ff104e29ad34a27276270ab6821a3cec30bf104d28270c3a6215090414825c41592b3610bca822549ade1dc304216cd863f9a17ff0b2a87ad43c2a081d0f9660d861386ed610a91988d414067626f6b0d3a441349ad618ec287e156ac21caf22956d587f2c2c5616cb087c7cae9a0b9ee2b0c74bc105e574cfcb0c5afcae9a1cfeecb0c2fc41386ee6104c6856343b1a0b8d0bc682edc3ede0c090b0487d7c28fe62db2a169c3f594c20bdef730d5d34117dae61c5c0822fb9cc317ff269f8d054fd7e1f7d0fa8854f42d7a16910e9a87ad4389a1f4d0ee6856ec702a0bbae530c5fc43d5609ab0ed582eac2f96082b0f15854ac2ad60abb0bbd85eec3df699a10bc46b18617e217f104d2877fc17fe17ff0fff824441622dfa145c08249c183e1c570eb3851fc2bfe1d7f0fbb871fc173e1eff0e7f82c3c29ea15090468823241052a6a0efd0c2fc42fe209c30eff82ffc3ffea9a104c6856343b1a0b8d0bc685b1c112e0bb70fb787c7c297e16bf0adf85efc2c120867257e8203c3ebe147f316d8744ca85a2bb50f55826ac3b560bab0fc285f2c10561e2b0a95820bc2ad60abb0bbd85eec3df670fd0bc482f7d33431d4d74d0cc9743b99a9a185f8826942a1208c9041487fdc2fe21dff05ff87ffd45420927060f8715c3ace15ff0ebf87ddc38fe0b9f0f7f873fc29ea08d15350c7aac576a17cb0a72876143f0a156b0bd7874bc2f1209b104b882f442c6239e90ea6828fb45431dff05ff87ffc8d76574d20ed8560db1421f4704ef8537ce3fa1e17056f82e9c396e1e1f0b6f87cbc11a21d8515da76286134a1fcd04e1877fc17fe17ff0fff9d60d88420c2d0a3687854108616550bb18770cec4e0b250a718253417fa0a030ab6828d43a625143045a825c42d629e215890aac842c4e16ff54908559b56431dff0fffbd4843a4e1f270f538569c28ce16670f3382a9c294e1d130ff487c94f06a150519949a8c43b35f521860085fc5924216110f0885e1c188e615f0ba887fa43e4a0ab92f4887aab52431d13789072486e1e220957890c53d55c41b12185ff87ffc2afe15c7054b821dc393e1c67372f9bea4c5099e2184d2856e4a551ae2185ff823443d5609ab0ad5876ac175617cb0415828ac3c56152b0ab5821ec140e1e9b060d8256c2f761efb394d88644162efc210abf821dc393e3c24fe10c30042fe2082d0ae18747cacd217890f9f8f094174617290a54824dc184a14f8e210c2fc4134a1fcd0bff988d43e5a0c13044a820743a861655040182f543a6214b50564825c380431fcd04e1877fc17fe17ff0fffbbe0573821fdd041e8588c3c4617c70e3b85a7c16fe1f7f053f8299c39be158f0a7f8744c29ea14790f3ab8f05d882160f49e0c7174a56de3c1840082fc4134a17ff05888744411020b130f898524c2e2608930e498254c2fe608d30a84820a43ae20ac90a6485ad37383080105f8826943f9a09c30eff82ffc2ffe1fff77a0853f418460a23051387e5c3aee17ef0acf87efc11fe162d0e9682f0c15fe097f04b387b7c2f1e09ff0e89853d428f21e7538df8567438ba9f8159c082c443a220881058987c4c29261e930b898224c3926099304a9822cc3a9608d30b9987a2c995e15090fd28299412ca15650464875c42d6209b10a64876bc3b0a547f269f854f43efa16bd295482964299e17590ff487ef43e4a1ca90bcc8f3b4b5adef41845f877fc17fe17ff0fffa65042cea1e750fa38277c29be1e6f0faf82a3c174e1cb70f0f85b7c28f21d134aa0b8d05d88252b74fc078d0610021fcd0bff820d43a220881058987c4c4bc617130449823cc2ee615550b0e82a532a83))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c90adc874e43e9a16bd0fbe85bec40621e2b285576026100209a57ef8825c412a615530b898224c162617530e9987acc291608cb05e9852cc14b215b963f8bdfc4110208416f787dfc610020a0105e087f059c629bf10e6c71fc6134a09c30bff85cf492229ef0cdf8c2fc4134a17ff048882c4411a2150905d5854942a561d390f7d85af43ef9fdf1840082694105217a50f32b94442ea61f5304698534c2e2608930e4985a4c3ba608b304d98524c15161f33052ca7bc503e20a0105e087f059c621d390e6c85af412227d10c0f8c20041102b0516f78c290439b19ef18fe6854f438da08fd0f9687bec17da1fed0a95874e417569be0e378c58fc1002d1710f38859c42f82c2f179788218585621ff6f978ffcc5bfa208010fe6877fc3ffeacf0e178c20043f9a1dff0fffbbdc57ee2ccf15678c24054661ccf1840087f343bfef6310b2082905a1e20a6d0b01825741716178b0b898224c2ea615b30b6985ecd6ae244e10ebc743c63ef20bb3043985c4c13260c0b0a85988a37ee308010580b7f443a8def7185ca8295410c214c70400bc5c42e261c5304a982b4c3ba608b30479827cc2c161d0b05c58752d72e208810f898524c3d2608930e498264c2fe6154b046985ccc39961e8b5ab8826c43fee153f45c0b95c36ae30bf10a84ac145c061e571e288b20442f5e50a50ec2a584372e308010fe6877fc182a1e2d05969c3f414b9f17185898547c87c1d171840087f343bfecbb10b18b19c58f620c1504a3878b4165a9c71052e9c3f42c161e0b0b898224c2ea615535a38719c6298e86718fe6877fd38e2c0310b01b51c42e2617530ad9b944412e21553044985ecd38621f79053c859b510e21fed0b2e671c617161f8b0b8985a4c2ea61d535a38f944412e1d47184d287f343bfe095305d982e2c3a9609710fbc855942cda1e430bf68597310e309a50fe6877fc12a615530ea982d4c2e2608930b498264c28e617b30fc587d2d806216030fbc859b42cba17ed0bfc87e943c85c7b18a638269487c20b13353e85c4c1052095304b872ec617e217f104d287f3413861dff5598bfcc41742086161588583c130e09f70e7b90f8416261f130a4982a4c3d26171304498724c2d26099304a98774c116616730419826cc38e60a4b0469876cc3d16ce317288871e5170209710587820c4188a566b3f55854241192178905e282f942c4a8ab10efc82bdc3e4a14f70adc878e42c721d6505f68238c2b221dbcc558c26943f9a1fed0ef487cb42b721c6d0bac70ac78a228cb10fc28573c145e1d2f0fc3a2e04506243e0c658c5fc46fca20c33f5f8d0549a7e153d046887d443efa09110b48ba1442d7a1d4905f2858943972f5910b2782b3c170e174f0fceb104487c1ff318ee7877dc3f0a37e510619fafc682a4d3f0a9e823443ea21f7d048885a45d0a216bd05e282f942c4a1cb97ac88793b566308010fe6877fc3ffe0b954198824043a02a3318f1682cb595a183318ffb82005f26294514b189fafc682a4d3f5c98858943e4a153d0fa887df4108216910b5eb1b43f2631f850fe76e4c62fe294511bf2a58c4682a4d3f045287c942f1209f92ef6823443ea21f7d05a485c45a5a21dcd7b1887ed43b825870e718c7f342cda0868fb18c20043ffe26f30530658c62fe215c31a0aa51446fca20c3269f823443ea21f7d74288772439720be30b8887a9410b6145b0be5820ac39b63cf10fe588b045be19c318b0185de3d8630c010ffb85a3deca2c791046887e1582a21f110448823f43efa17810b6c82f2c1856092b0be5828ac2a560b1b0bcd8781c2cf65f10f018c5ffc2c9a1648e018c7f343bfe095d061687973bfa308010f38859c42f8286d168e8858fc298e080104d287ffc3fee168f6288b1e45eca208bf0ec287e1411a21f517f68852bc3f9ec1510f88822442d2216030fbe8f4f42d7a154f0f12b57442e261f9305d98298414821f78eae8c2004134a17ff05898594c2ea61eb3044089b84167215390b20859348cf60965110b8790ba3a31ff75f6887615fda2163f0a63b1343fda309b10a576fb46fd7e34154a28934fc2a7a08d10fa8858943efa09110b4885af43972c6d1fac88553b0da308010fe6877fc3ffe1e01049685cb595a30a610b2e8214c1326084ae968c200417e217e10ff08261c108e1d854a28934fd57227ebf0b1287c943efa153d05c385af5eb2194d18b668216479da0abae268c2004180209a50fe6820b43bfe1fff04acac1456aa2153d0e36823f429f61cfb057d87bec2f96082b0515854ac1796087b0e558306c2db60bab046887d4506a217130fc9822cc17160a610b2e87e0414821ded0bc082d6410da14a10e5087e442b721f550a7b827b43f318351840082fc42ffe16d5058985d4c110215090fc087e241521b551840082fc42ffef1510b8982c4c2ea608810a84829042c9a14d90b2482acc2d261ed2f8a8c20043ffe1f93045982984148214d8e0a8c53ec4e22ce50ff28c5ffc1622de5184d285ffc185208316028739462fe251d515187d946105a15c30f5582eac2f96152b4bc8719462fe215c30a7d873ec2df61efb0be5820ac3c56152b05e582aac2ad61cbb04ad85eec175640e1116082f9411a21f510ea485e244ec217910ee68d5443ac62dd0ca28c5fc42dc234151bf28830c11a21f5105f287525d0a317f10bc48fed4499a1dc964886c14610020bf10bff8744416223b00e028c593416e216490aa98224c2da59f9184168570c3d560bab15da85f2c2a5608f74bc8c21ec140e1efb113171e46fd7e34151bf28830c11a21f5175c8f0e442fe1ab918bf88261c3b0e7ebf1a0a8df94418608d10fa8b0e463bb20891291482f937b231eb304d985c4c112609530fa9a3647ca220b70fac8c26942b728591117882363cb2326810f9282f938b230be9059c616467b2209a4fcc8c200417a614b30a6c8290410d1a9918ef18b743932315c30b86af245b52217650ea6855358d228e91207082f2c185617cb0515856ec3c0e2f6105e663a462b8644b91c79be2444146) (ReplayFast.packedGroup 6 0x98e9bedd85553d1d308c9254d6a3a610f69f68e474c7f34162614930b898724c14661d4b0e659a0441332d4490f96855b43a859f6985038b073ded3080104d282ffc2ffe08f70a7b82c3c2b721d9d45c08522c39160a8b0f45bca442e2608930e498264c12a608b304f98742c136608d30b9987bcc3d26e5110e6a82dc52ad208812b1b828c43a2275b76cb4901bca2719569840082695bcd216210410ad9a42b4a1d38ecb4c5ffc122a1d110a9a6a5a6105a15c3047e87df4397a14bd043e85ef417466d3d0436605a6a56e1e8eff34dc68ca14a3328ef34c522c151617130e498254c11a6e5115e086d9a6100209a505ffa8f25c25215a14e9487fdd8a221e610bb091d84fd7e4d3f05e587f2c1856092b0a9e87df42f96082b0515854ac2d7a1eab0bcd8296c2b760b7b0b5585aec16d61e070b3d8b074dbc2f7a9053f8271c392e14bf0ebf830bc169e8b8104c287e74161a89110e45ae705e522098f0449828043d6216210410856e4c46209b30e92874e3ef53080105f885fc4105a15c30bffb1aa411921d091b7a82f343b9a090d0e268258c174617630b5282ef417ca086d1b96851b4297a54dd0ba885a458b52b9a90bf0830443b8e17470f13a2e043cea148b1408824d38b5309a50a2b82615df01b9a9840087f3417fe17ff7354828052d52f6a90f1085a3c2c7e08bf0a9f85d7c3b3a1f2d3822879d4391666d1044985fcc1116674cfb54c54fc2c7ef291573065aa75a9209a4f354c26955a92c020e354c5fc412a217890ba88224464baa508f554c7c343e064edd0be687b0c2a9aaca905fd64aa62fe217ff0b6a87424114a52a3054882f94295617c55654c5f2c71c1cca9860085fc42ffe16d50e9085e0411821f414054874243b920bc905f293b743b9a17c5218985d342f961cbb043d8281c10561cfb0bfd8c9b3015317f10bc482f1417ca14a50f92adca5065209513795934ab6e53082d0ae1877345262231105a6828ac1746099b050387be42f96170305bd853ec8a6e086cd994c281c120e17cb0f1582c6c3a3623a8c194d9dec4f05fd298bc082784d3a60bcace94c2c159a52080f5b14734a617e21f8562889450c145e1d2f041782b9c3f0e0b0d45c0bca4429160a8b0f45826c42e261c9304c98254c11a61e932d3e784a617e2fa494d14b18a4160ab6290fc2b1444a2860a2f0e9782b9c3f0ea0c8db14c2fc411ce160f04c3ac32439edc629fbe4aae4411ce160f7514873db345309594ee47a8a611ee9f91046887d4582a208910f8885a4411fa1f7d1e9e85af429eeec292b359faadd721ec29840082fc4161e6ab70ece82c351702148b0e4582a2c3d16171304498724c132609530419826cc11a617330f49b944438b243e10eb8a7f24110256370a84826c43992c590cfe4c20043b8216212a6e858941671f7c984d28d0551a92c51163c8823453b9209110e738563c3b0e084f04c282c3517021e8b04c987a4c87c2f3810ee0bb0c34793082d0ae1828f43c1e162f0fc29fafb3b93080105f8a27242fc2081104c38771c2c021f87628887e14fd7e1e270a9e87e743b3a8b8138228522c416214d8c4e4c269417fe17ff6d64bc32411ce1c970573b14443f0a341546a48515c11a2161704c282c35170209110f3abbe0429161c550fca85c4c721209f3673076b26134a1fcd04e185ffc2fba1fdd041e830f4145a160f0517b14443f0a341546a4853fc11a21f510e6f82614161a09110b48879d50992c0210fcabe64440220ab4c264c200414021495055a82fcc2e261dd30459b38c429b1f0c9f3a487fdb61931585062282bdc161ea0c9c5c082c3429160a8b0f4585c4c3926099304a98234c3d26e51121f0875c487dad510f3a4f14453a92086121f082c4c29261e930b898724c13261dd3045985ccc3d16ce3145c0874bc3f0a7ebf1a0a854f411a20911289c67526134acd4956a4c2614117dcd49faa4822fb1a9350a54b087d52610020bf10bff87e743b3a8b8105868522c15161e8b794885c4c3926099304a9822cc11a617330f49b944416e28e490500856c43d62704528a185424fd7e0b110a9e944e31c93080105f882205804217d12852854252c2209b128a17e92617e209c30bff856342f1a0abf0b5f8203c105ec5110fc2851fcfd7e341545c0854f411a2148b048885c4c13e61535042a824d31893c4497a24c7fdd8e220ad6ea24c26945d8609c2f224c203d8e2216d6e224c200417e21d6f6378820442c7ee8498400b41242c6286710f3885f0599e1d049840082fc43f9a09c3637882044187afdf15e44859c42f82f6310fc08590410820a4169c4829643a661f330b8985a4c15a614d35ab8826c5fda21ff70fcf8553ca2861f254a2874e26134a15b97544ba62411fa153d0e6c822cc29661cb3055985c4c11261c930b498302c3ce6178b048587b4d8062b5710a92873d43aca16430afa7a62618020bf10bf885ffc2daa14fb0e7d85bec3df617cb0415878ac2a560bcb0ab5872ac2f760bab0bc0823443ea222c10bc882a4440621f890ea4877342a12592b04d89450c3fedea898ba987d4c11a61cd30b898224c392609930459826cc151616cb63f8873637913080104d28270c2ffed809041883105ec621dc105e087f05041217130ee9822cc2ce60b8b0f65b38c580629b090fa98234c29a61cd304498724c2d26099304d982a2c3e6616cb052c856e58fe21cd90488823441756152b0f7d87df42d7a1d390fd2874942a460a4d0ffe8298b36130bf10bf8826942b8615090464a6424174a15b9052ca7824166608d104498574c2d921f4d528485e242ad617cb0add853ec3b9a08fd04b18b2434a130c010bf885c44169217811fed87733321309a504e185ffd0c120a590f9985a4c15969e0904688244439b2173d0a918204c164a1d64cf04c7aac175617cb0a95821ec140e1efb0fbe9b78429ee144f0fc28aed30c1309a50fe68270c3bfe15250eb28204c18265a250a9182fb42996165d0449871b41366f7f0c104c2fc4134a175304e9874cc3d661509052c823242a4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad52ed96cee618021eab0a7d87d442ea2a9690b908224484222ec8eedcdc6f55a2217530e6985c4c13261d4b0b65bb5849ac246baf2dcc56ec2f7667ab0be5878ac1556087b050385beccf7a0950e4dcedae42fe21ddf0baf822fc3e1a736b628885e143fee14af2755949742d1e154f4cf4829442f9a426b3eb56dae62fe208c90e8492a6bcd730bb92fbd69ae63bfe1fff0e43851e4184dbab9a95b8763bb57317cb05e591d83d573080105f887f34138617ff649c85254392a1e21049082885e5221f2d0f0aa54e412a61d5305a99c6f42e26169304c985d4c129608cb049987d2da89246bb0ea18210c1406156d05718738c2d3278b70a8487e251a7209b70eff82ffc3ffeeb390f3f8571c152e14ef0e338537c141ea7591c808281c3c0e15070be5828ac2a561eab061587dad3673476111607ace63bfec3391c808744c2a0e0c2705cb857bc2a561f6b4cac70ce618021dff769cbd4e413028f5906137b4e63bfe17e747ac857bb1a7351435c6c7d4e63bfe0b3f058bb1d632a7309a50eb8855c41852e5110ba985c4c38a6861906018280c3a61c9398eff82cfc180217f105ff87ffd247239010e898281c3c0e15070ae382a5c10ee14ef0e33baf6429be17cb0515854ac3d560c2b0fb585e04458217410bb085d44141e1c51052885e24169e1f892df09584324730bff04dbb00e42fce14ef7bacbd0e4139ea43938dea80e4165e1d850f7b7d0e62b0a1f85059787bdd5eb2bbd8d21cc2694138698d90ab2b94455eb217530e6987bdc2e2609930ec28752c2d960b2f76b0a6f634073ffd90bff700e617fed9d9049f7ff6612a61d5305a985c4c2d2609930a458232c39e61f4b6a24855543a8615430f0a85f4c2a66fa58ddecc56c4e37a1d70cdecd35842a85ebd9840082fc43f9a17ff0f3a9dadc3aaa63830479853cc39e67b830b898224c2d2617530a458232c2be61d53728891aec85360b710eb88f404104208490524ad8643a69d9d984d287f34138617ff4b6cb93642acae51157ac85d4c11a61cd30b898724c132608f30ea582a2c2d961555235d8750c3c2a1f2d0bc1bb3632db31fcd04e185ffc12a615530ea982d4ce37a1713044985a4c1326148b046582f4c12661cf30fa5b51242aaa46bb0ea187855f4b21f2d766cc760c2a4608036a6c9450c162e9758ea6cc539d71b2f758f26cc75c42b620b177baca6364d32db8d9857b8561439ed98d98fe68270c2ffede115e08b79a42e261cd304798752c1326155576b085b2c3c2a1523235d8760c3e59af59f2888fc6d77318f598b9fbdd6616de9758dbacfe7a5e431d759a3b08830b2eb31cc70b1fb1d634eb34d3f7dcc71d6610020bf10fe685ffc3ffebf1951cc87704140208bf0fd3b41643feef9e90bafaa5642e2609530ee9828cc11e61d4b214d958442a9e0a512135a65643f12150904698734c39260993054585b2da892b658ccacc5fc495361788d4acc20043f9a17ff058985d4c291608cb7288b5125d4b215530ea982d4c1126169304c982f4c12661cf30fa5ad9668d761d437d2c878542ada1555049085a63f4b309a50fe68270d25d21f2cf52cc200417e217f104d290a6c16e21d71137082f442c421f89042483125bca24a9b0eef85e242ad60b6b213585f2c14560a510a9d878ec2a9e0af50edc989b4a36abce90499828542d26174b3ead8750c17fa160ce82cc5fc42ffe4d3f7dcc85d7c3cea14952c7e8755411e61cf30b8985a4c2ea61d53214d89b843f124a9b0bc482daca75e3542fdccff9a53631bb9984d287f342ffe1e65728885d4c2e260a33047987a642aaa09e914c368e66117e1fff790c87e9c3f9a17ff0bafbfc643feed099544c8245555321713058985d4c3fa60b730465b94457333f1990ea982d4c2d2609930e7987d2d31d1f199840099d4416e21541774c82a549e7a0af304c9854ccc4da17e90b4c7ba663f9a8699279e873cc15e6169304c985d2c2a6646bb0f0e85a630d331fcd0b0e824748d761699385e85d2b55331fcd04a9828cc11e61d4b0aaabe264c4daec990fa98734c112609930bb985b2cfb75ec99840087f35ca22675105b8855042d32091d054a85fa43ee6099306197e2663f9a1f1312f18224c2c3a4386d44cc20042ffe088176f4878556dd1d099840085ffc3d16f4e904c98245445c1ff19ff34bdc637e331fff0aceb6c64117e1c5d0ffb87e9dee33082d0ae1934fcfd7e1f7d4d8cbbd04297a1cbd668cb1e43b633eb19045f66c6756228d48f58cc2fc43ffe1c5d45c08522c1516f2916f3485c4c39261eb104a98234c3f4e15097288ad9a418920b70e68cd1d841856092b0515854ac3c0e167b1231694663f9a179d0a2e87cb3f23308010a4582a2c3d1617130e498264c12a608d30f49b94449a6d911985f8828fc49621e550479873cc2e2616930ba98754dca220b71214d820c42a11b6198f0a87cb43b06081d3a6c698662b76553f05dd61866100209a504a9823cc3a9615550ea1878842aca1d70f90cc200413860bff0bff879d4cd2263833dc19fee4110208f30a79873cc122a1713044985a4c2ea608cb0af982c2c3aa6e5116a2482dc4ac6e1d43051887904d5761d34e40cd69c411e61cf3057987fc4105217130b498264c97ee17530fe982fcc3aa615330b4c99d443ae2626d0bf482b24299208953b3569fa617e21fcd0bff879d4cd2263833e4692df4f77a5a71047982bcc3fe2171304c992fdc3fa608cb0a9985a648d76626d0f0e85fa3dbd308010fe68220416261f135b7485c4c11260c2d047985dcc152a1554fcf4c5ffc3cea66914f74667a6180217f10add876ec2f96082b05e5855ac29d6178140f4ba3a42f1181e98ea687f14292214b10fa467ba62ffe1e753e469eef439e67631214d6dba6134a1fcd04e182c4c29261e9312f185c4c392609930ee9828cc3a961ccb0f45b51243e5a1d434974c760c3c3a15230f4c85a6410064f4cde74c26943b727d871a7a8555359d317ff0b6a855acdef5f4e98fe68522c39160a8b0b898224c392608f30ea585dcc3996) (ReplayFast.packedGroup 6 0x80105f885fc4134a082d512285e25948aa5c50ee685d2416920b4d0ea6855242a3eb0251764acf15f90a23115474823f43efa0a2b0be585af438fa17bd04cd87aac16f6086d0ba89bacc15da16915ca2bd095e44a1cd1056885b4411ce1ce70573855c4155216c50aa999d843af1f2258400826943f9a8c250e9482ca42b6e0ab7041b858dc3c6e0a3705dc858c57b220938c612c58fd0049f42585f88270c3a8a0b450ba287d142ade16f70f8787b3c389e85910554858c43d661d790b8982ecb604b087b149885f2c10fa0b7b0a7d982ab004b082d59e28a4c5f90a23115474823f43efa0a2b0be585ef413360b7b04369bacc15dab9450ffb87e7c2e7e1fcf0a9f8777d210aa5196f34be463678b0c010416821f43efa14fb057d974942f960a2b0bad87c1d59d208ab0f908565413c20a9d046087f8c2ecaaaf8d2e2c30042b8617ff0b6a853354d8a2ec9046e855757af2087b0a3d871eca14a80f90be5820ac145608510f90855ec29f61d0722d9820ec17b61e07118882d9415aa0ba361bc85f334d8b0c010bf8ba515d48ae1450be585cac3d5609eb0b4d82dec29f61751047e87df4122217410ea482d243c92153d375985af438fa09e10be6877043e1ad9455ca2b0d158e8af8c50ff387ebd4689f8c5840082fc5018aa3450e6882b4411ce0c170b4b85e5c39ce1571295b8254c4cbaa518c062c2fc413861d4505a287d1439de1def053785bdc3e1e1c4f7ac894adcf96e5f37528c71d16134a0b1f055f82efc10be080f0f47820bd02d20bb90b6282aa54a321cd910588522b468b151f6aa270d16100209a50fe6854a43a520b29041b828dc81de0bb90a598a3b42931d5458fcf85cfd210a1ff70a9f8777df232a518dca2c31143df1d945841682bb416d1e945842887ed501f21f7d0a72853ec2f9694f8c8a2dd19c942de1458600820b42b8617ff0b6a8576c3fb6087b0503aa3a415aa0ba30e7d83094169a082b4a7c82c1c3e421c750bde821b4117a150305b17a916ba4aad790fa872916391a16dd1d2b82f342f9ac9912070900eb448b1ccd5a22872341799fc458ab582dac3ed617cb0515854ac29f61c7b0a839926b688b0c010bf887424399a1c51442285205d08a8d790f909758c5d91e845ab2e87d442eca54acc422c5ffc2daa426b402285f2c2eb615db0fed9d78b008b0c010a5587aacf9369f85ab9187d43df0b09a561428563c2c1e0bb927136de16180217f10bff85b555d0aad851764821ec28f61c7b0b3d942942f96082b0515854ac3d560b1b0fad820ec2a360bdb0495a861415aa17890e6687144c0c5ad85860085fc42ffe16d554b4bd94429f61cfb2e9285f2c10560bcb0f0d85d6c2bb61fdb0b8d82b55430a17890e668714559d21f21345e6861618021fc5044885d4410a20a510bc087964eca1ae858ab582dac2f960a2b0a7d871ec5d92a968f342e3d6413fece1104a18752c3e96171304c982c4c2ea60b535142824bc3f0a15850a8799d443b5da285eb08b7843850bb6b972428b9b3f90b15c30a7d85bec2f961e2b050385eec17460b4d0ee66d21639421594ea42c30042e826d2af242c270d35f2f7590bb2853942ebe08bf6782ba7e5c10a90850fc2876143f9eddb90a5764217b3f21ff6f042c5fc552d2f6510a7d85f2c2ad694f90bc48214411221750e782c5fc42b86fe690ffbb67e577f2c4056e82853ec39f60afb0b7d85f2c10560a2b0f1582f2c2ad60a070a75822ec2f7617890448a67e42ea214cd128898cabba0b17f104168570c2ffe16d54d0285e242ad61d6b05b585dac3ed617cb0415828ac3c56152b0b9582c6c2a76173b0add855ec3eb6083b0443878ec38f61d1b0bed8541c15ea0ad5730282e8c10fa14cd0ff18ee9410ea0a9d042885653cc0b082d0e5e9892cca6e1c7d0436879646a759a058600820b42b861f89044885d4410a20a510aa79eacc295e15853af98753533d21dcd0a6687ed42efa1cbd05b682e8c140eb3290be58230413d61768e202c5fc42b8617ff0b6a87aac135615ab0ed582eac2f96082b0515878ac2a56156b0aed87f6c1476087b050385c6c3a7608ab045d875ec2f761efb0bc482b5415ea08912448a67e4c496fbf98a6682e8b77f317f1236d94294ba4a83f90f55856ac2f960a2b0ab5b37e4117617890a66a67e307f30c010bf887d4411a208510f88822445b61cdf98bf88570c1796156b050388b042f120ba304d582d34614e082b0583767e6a56e168eccfceebe43b99e9f98bf885ffc2daa087d0a6687df429f61cfb057d85bec3df617cb0415828ac3c56152b05e5855ac2bb61fdb0a75822ec2f760bab0bc488b0415aa0a753195aebe6179a1d4d0f4666be61486c51162bc6abe6105a15c30a7d873ec15f617cb0415828ac2936175b4a7cab3a43d3615fb0ffd852942bc615950f3c8530c115a08f904c1653e6180217f10ae182f2c2ad60a07547485e042f120ba30e7d87bec2e220b4d0415854ac29d60bab0fa487d04458180f9860085fc42b866b432a56959ac2f0222c10bc485d043e8217510fdaa2de45d921f7d0a7d873ec2f96082b0503853ac17460c25259562de610f61c7b0be5828ac11d645b311889db2386f31c750f3e9cbcbfaf317cb0a7d6f5e65d921f430e3d888dc2f99ad798f5585f2d51d18d79860087c84b2c653a32eb185f2c29f62c1ce2bcc5fc42ebe1ff75a3cb45e410a28fb92bf6952b4acd61dcd155085d43a2f30c010bf88570d937216f5593c95fb4d68654ad3f55959ac3b9a1781116085e241692154905a6823043f1217490ba882f9414a2154f3af99c974295e14a505d1acca56e51b2798bf885e14295e4eab292e85a3c2a9e0a5133d5909ac3b9a0bcd0bc482d243e86f6510ba86d1e62fe2082d4fdca01e42f0a14af2755949742d1e154f0528871f484d61789044885d44bfc21eab7b2885c742f96175b0aca601e6d68654ad2b359f8ac45819fb98428a3ee4a95a7e2b0fa863ee62ffe16d50bb285e14295e4eab292e85a3c2a9e1c7d59dc85f2c3e36175b0aed87f6caca2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3d0b1e8268c2b4615970a5685ab42cfe166710c8824a42dc214fb057d87bed47927ebf0be5828ac2a5609790ec282f2c2ad61deb060d82eaccd921f990fa8852842e32145169aa77d57deaa0b6f59aa7bd5618020bff0fff8525c2f6e1cbf0a33824a42dc256693033856ec2f7617cb0f1582f2c3b56cc15046887d4410a22880d9aafb95476e9d3558bf887df429f617cb0ab59ac442f11fd558416852751aaa1eab6352ab5562f96cd558bad876531aab17f1046887d442e2217b50bc48765474621d6ac2aafd944d421f9558bf885ffc2daa17890ab582dac3ed617cb0515854ac29561eab0a7d871ec2a0e08d1047e87df5d82a0a90cf2ac76543ea9ee558600820b43ffecc550b9487ca43ece1e8104d687c9c125216e10fcc87fac10360c1b0b0d85f2c10560a2b0a95855ac2eb60a0705ad856ac17760afb04eda165411a21f510fbe8ddc48d4dcc55858b85fc510aa0a290b1487b942f12156b05b585f2c14561feb0a7d830ac38f608fd4d72b005310ab1fff68f2b3e542dc21fa6c82ac258c2e99e0558bf88570c2ffe16d5055e92b1412c60be50ee685f2464b9cf958ae187ffd3fcacc1550f2b76553b2a1d670e4685914923a17cd05e6bce543d8616c30f318278c1745f39585fd87fec100e17cb0515878ac10f60afb050daf657802a08fceecaf1445db299d958521a3653db2bcde50ec287e15dd298d958fffb2655cb2afe950fc2b1653cb2b1fff469cb16579bca1fa6c2cac5fc42e1a436b0ae185c35d32b17cd19d782f33932b1fff04bcbfa543f4e81950a576465610020bf10fe8830c4760181958ec2b3793fd2b1fff04fc87e9d8e22ee95e4c882b5d6e2a14fb0e7d87bec2f96082b0a9582f2c2ad61cab05d587d4411a22ea160a8824355e2a1d6f0f5b8531c2c7e1d17784a85cfc117e14af04d287f343bfe88957f68856c42a3e1fcf0eef85a3d06a216c50b188580d942ae8490b89ae29417161f79628a85ea417da165cc44af82543bbdf0958fe68270c3fbac5150a7f782562a3e1fcf04d2858c4117e168f0b0185b150ce2ca14d78ac30042fe21f9130be8dd036e2b15c3047e87df42a7a16bd558a85f2dea2a090d0be682f3412c6a990d58ac3004105a1eab0ff58736c79e21f51046887d545be20ac10e50852743f321d950a5c85c6429b6152b0bf57d45610f60a0736f0bb055b22a08bf628ac7adc2c7e1d170eb7b0453b22b080105f8826942fc21fe104088761c3f0e084705c385b143c4af590e08ac5cfc2a7e0bf104d28547c295e1fcf0aa78777c2d1e1e250b62858c42c0615b9650aa31250ce2fe515c52bfb442a121f7905d4a4c43942b080138dea085416e209710ad8bd8c414821641687860856134a15657288956f43a859c15861882203d82b082d16318570b982b0c010416856ec3b760bbb0bdd85f2c10560a2b0f1585d6c10f60b5b0b6d876ac2df608fd0fbe957842e1a2e6d0fa8823446ee233f0e00ac20b410b21459371b82bb410d99fe584d287ffc160ae7e52ef695fb54c320aa704428759bcfcb09a50fffbc7959bca0b270f8287214130a0aa70e538759cf63a1c8d35a1b0f942f96087b2ed68df1387cb1feb05bd853ec17f61459047e87b0c38d26eb2e6f2c5fc42b864d3f10618df94682ac9910fbe87d4411a2e8514a2882f8c39721dc905a4981a529a21dccf8f2c2a34e842eee4e8f2f1a95c34a9ae540f268796151a74216f72607963ffecee52e9287e9bbdcb0a450546bbb96612a211b0af873b963ffe8a650fd37db96105a17ff0b6a8756c39b614fb0faa8235411fa1ced0b8685c5335cb0c010a70875842f01cae58ae185ffc2daa15db0fed8281c15aa0ba3043e821d305cb1fff0ed3a5d65850a8b810ec287e1429160a8b05538729c2e261c9304a98234d5a21c4e5e872aa5a5354a14fb0e7d877342f96082b0e66855ac3c36171b4a527439618020b174832852043f02b265047e87df42a7a16bd043e871f514caee657c32822fc10020bf104d2877fc17fe1fff5b32a5195f2ca1c8f0efb8305c12be085f052f82ee5228a085d44528522c15161e8b794885c4c3926099304a9855cc13e61ff3046987bcc3d2609750e6a82204aece85658f5885423f2cb09a564b28239c39ce0bb90e2e96a9b92cb91650e2e85cfc2c1e080f77b46459742ca81690407685963f9a09c377c2873f415fa16fd0411b9a13dccb1f610fa888b043f6a3f2b0ee66d99617e209c30ea282d143e8a1f0f0e27bc99414de1f610fa8823442d2209117ac8629966e869b38f932e4f042dedb265860085fc429f61cfb2e9285f2c105640e10ba0855ac140e14eb0ba8871442f1288650ba4ba7e529f194658f9b820dd27820a36e232c305c79160ae6fc32c269413ee0a1f0a478767c17721c5d3c53621962b86d4850ee683095f7f19065860085fc4105a15c30bff85b542f0208510ba887d451af240e10f9085335bb4a14fb0e7d82bed3d4a17cb0415828ac16921d490aed87f6c10f60a070583822ec2f9a0ad505d187a34ad9217bd0436822f411060b62eed2c5fc42ffe16d55474823f42f9614ab0ead854ec2e760b7b05488a3dcdd660b490f2485f343d1a1e0d057a878ec12760a2b0f158781c14f62c1cf0d2c2f2c1856092b0be5828ac2a5614fb698867a9629f61cfb0be5820ac2ad61cab3e4d6da962b7617bb0be5878ac2df6a8e8e352c7aac175617cb0a9587bed51d19aa58bff85b55eca2a9690a7d873ec2f96082b05e5855ac3c3615db0fed8281c2e36ff25056a8570d094a0ba3043e8533414ea1c514a52c2c5c2fe2178950c288b03094b0b4d058bb4293714b0bb30bd985c4c112617530aa9a3643114b1fcd05ce821743e59d0a58bf885e24a3aa1ccd0e2898844b565ff25860085fc4142216110ba87bc96180217f10fff90cedf88aab25050885844390e17510f5582eac2f96152b043d8281c3df6649ad592c2c5d1649cb25854885d43164b1fff499287e9b664b09a504e2bf943264bc5115692ade14391a16dd5e4882f3429ca1ccd0a66b82135a4b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd08d6bc6822fbc09b15bb0edd82eec2f96082b0515821ec3ef60a070bbd87fecdbc26eb323ea8230baf1b0c0104d2939442d1eca6139b582ee42f0a0c450a5787f3c155216c54ec6874842ea209110e6c822cc2966171304498522c2c66a51932a867637cb7237117c7a6b6362fe2b6a50be6822fc9ca2fc453eb5656363f3eca8d42c6b1637161aaf0cc2c6c300417e217f168469b6ad4a321c5d0a4582a2c3d1617130e498264c38a60953046987a4d6e1ae51133a885425011a0b71214db37d43a62c02138eb87e04afda54ad2b35b9bd42f121d210ba882d242f9aaa8d8f868777b951b0c0105f885fc41192b6b9528c8717429161c8b054587a2de522171304498724c132609530f298234c3d26e5110a8499d4416e21db1041887f443b8271d7737aa5d642e8254ad0ba882f25611b4edd0eef74237eca286f5538678236100209a50414a7c33011b080105f8b94442a129f0d85b890a6cea6daf0d859ab1a956d4ae1a562726dc3610021f892b1bb2c35f1e9a70d860085fc42f1208910fe285d443a42fef50460b9bd3961b1dc1044062c36166aef24f986f27d5e9ead9f55186871843f3da30de3fa824342d1e09a505dc87e7c161a1d0d045fb97d42f0a0c455106a9465021a08c90fe782fc4134a17ff055485b14942241910519858ccb97a41f30b898224c2a121d330a5982c44a271810d840082fc4134a17ff5afa87e243f9e0aa90b629284483220a330b19972f483e617130449854243a6614b3289c824443a2208d10440b29843d621e9104579914416bda20d8a458722c1516168b0b898224c392616930519822cc38e608d30b99876cd881a655125089c75b881b0bf10bce85175ffea15090464ac03594c208d10fe782445e169b00d8bff822bc2f9e0aa9785a852643a2221f2fffac26942ffe09c5058882365e16a1cd9052c9c75c38f20899585a878942b621df8e3fac7e7cdb56a5190e2e8522c15161e8b794885c4c3926099304a98234c3d26e51133a882dc59bea71d74bacbd7d43e1a168f42fa8777b9beb08016f34a7053ebebe5f54bac6d7d61802bcf50a40be553cbeb54ad2b3595fb4434185f585f8acc950acaf918ecfac3005966a1481407a6a7d7ce220800e4fae1555096989f58600a47d411821f410f7c647d6180217f1737ab65143a427272ff7ac7df5adea17cb058d82f643e7209510f2c85aac1056091aeb7ac21ec140ef2f4f37aff4a41801a6f585ffbcb5438bd86f58ab582dac3ed617cb0515854ac29f61c7b0a83bcbd611faec150fbe74bd6188a1f030f6178bd62ffe16d50a5587aad9649fcf5e27a9c0b379eb17f169aa85e242ad617cb0a7dbe3d5e9ebc6a570d290b1445824711160e693d6160ac4f58bb2853948465f8f58bf885e2484d617f10bc4875ac16d61f6b0415828ac2a5616ab0e3d8541cdbc20950c07ac5fc4105a15c34c3aba5d411fa1f7d0a4eaf5d43e1208a36dba85c343a2a32fb0a6a87d4439b617b556aa76dd746ea1f510bda876542eb608db0be5828ac297615bb0f5dad1d346eb1eab16fa85f2c3b6acd54debac5fc59322fd550e84ad5d43ea2ea4556aa87aab6aeb17f10ae185ffc2daa17b505e4876542eb617cb0a5d856ed9569e975860085fc4105a15c30bff85b5429f61cfb057d85bec3df617cb0415828ac3c56152b05e5855ac2936159b0bad82aec3d361cbb05cd85b6c2f760bab046887d442e2216c10e6082b0429aa0a8d0e4685c3568ea22c10bc489d8555aa1dc90f64877343d3a0a9d632885d352baa14e50f31ad75368eb17f10ae185ffc2daa0a89045182a8c2e9a1dcd05da85b3330eb0c01603a823f415f61efb0515854ac2db60bab0faa85b0411a1c075860085fc4105a15c30bff85b55f96a91b50f55826ac2b561dab05d585f2c10560a2b0f15854ac2936159b055d821ec140e171b0f4d85dec173616db04ad85eec3df608d50faa87df4151a1c8d0b60873b42b8209c1043685ef4dc6e089d42da82314398a08a305ec82af30b6b17f10ae1a1554a26e6eb32562b815412c617650ee68e7a42b92f5d4c8dac30042fe215c30bff85b5411a21f510b8885b043e221f550e6d82b6c2db617cb0415828ac2ad60abb0e5d85dec17760afb0fbea2ad42f12aab585e4b2ad720aa1dccc55ac5fc42b8617ff0b6a82a241146174d0ee687ed464b9fcb58bf88570c2e1a08d50e6d85b6c2f960a2b055d856ac17760afb0fa882f345f021f7cc25afd94411a21f5160a88224411fa1f7d505a85e45f2a9f0b5a5f082693616b08010fe687aa42d522430d05ac30042fe217ff0b6a85e0417961fcb0615824adc34a17cb0415828ac2a5614ab0f5585aac3c0e167b046887d45d82a6de105488742412a1cb358600820b593229d350bc082f2c3f96e1a50be5820ac29f6f6e50fad8a70b3a6b17f104168570d186a1eab04d5856ac3b560bab7b28b1a942f96082b0515878ac2a561d2b0a4d8566c1576087b0fbd8281c2bd61e9b0bbd82e6c2db6095b0bdd87bec11fa1f7d6ca29baccdbc255e123ea82a34391a9a350e8485e44eeba15c90ef1859f4dc6e3d72cd1ac30042fe2082d0ae185ffc2daaf955192e877342e9209630aa482e8c157a0be30e7682f943eaa16a10f50bd753186b0c010bf8823443ea21791042887284114214a17caabdb943a9208910f2482d242f96da910a4d8566c1576087b0546872351faa1f55056d85b6c10560a2b0bbd82eec15f6e9a0c7eac20b5b7aa08fd0fbe8ddc439da0b5b0436820ac177a1dbb38e476f56105a15c30bff85b5439f60afb0b7d820ac14561e2b0f4d82d6c173617bb0b8a877342dda09ed0b66964ac13c617e37aeae57556bab15850f3c85be32bab09450b3c874134bab0c0104168570c17fe17ff0b6a8268c2b4615970a5685ab42cfe21910494853ec39f60afb0b7d87becba4a17cb0415828ac3c56152b05e5855ac2eb60b5b0b6d85eec175608d10fa88ba842e1aaad50bc085c5439421f54d56ac3004290216c14f2a7cb561802082d0ae182ffc3ffe1f1904eeb7d54175a) (ReplayFast.packedGroup 6 0x2cc10427821ec2cf617cb0a9587aac1256a51da070995f38a3bce1d548eac475723b09af0b1787d3da83a1d8ed48ec733c3f1e0baf6a0e854bb623b0c0162768b30410f6167b0be5854ac3d56092b207085e0411a21f110b47738776adade1105b885c4c2af23842cb0ec20043f9a0881058987c4c4bc6b6e90b898224c185a0a330ea58552c108616990ab69d89b243b080104d287f34d56671bd0f4c85a6416e209650aa08220416262dcb0b89855b47085d41d8ee287c942b0a0be572c8a0a4414b5f81d85ca87184cd661eb7104a8547c2e7e153f0e8ba80742b3a1d3f0f9fb9db3403b1d6f0b1fbf7b4121a1f3f0bf8820b42b86b6b94df6828f4127a21910a7d873ec2f96082b0ab585c6c2f12bab90fe293cc337db080105f8826943f9a17ff4676b0a14140209150f3a9eef416aa6691640c7f7b610029aed0500874fc2fe2aeed0f9fb13b533da0b0d6f16822fc5d92087b0e3d85f2c145615bb05b590dab33db17ff6142879d54fd2474d78b699a44117e08f30e798777c2e26169339b585d4c3aa6178533a8852bb5ddb1f3f0ae1b13b56d720b0d6f16822fc5d92087b0e3d85f2c145615bb0f03ba65335db17f10ae187cfc3a7e8ced627682c35bc5a08bf1764821ec38f617cb0515856ec16d61e070be68fc441799ccedcfc28300319dbc285040085ffc3ceaf9e93d28793b61466951143b6713b62a3e1eb70a63a63b371db09a5735c8761b31db173f73b68b9b351db17f10ea685534e6d6eaa91c7085f242f96976d05f2703b7ca2208d30e498524c1516a9f54452bcdb35edb17f10ae187424169a17491ff0934ab2edb179b051279db612521cc7058bb99b30edb0a33049985c4c2d260b130ba98754d96db0b710418a0233e6db09a50fe6855943ccae511410a85d4c11a617130e49828cc3a960a8b04cc87a642a86156d2fd56d5b63f9a09c304a982d4c2e2609930a458232c3e96d44976b091aec3a86c96d8a918760c65d1f16d8bff85855fcda179d0a2ea9464aea214957c8c7f9b6cd224a1d05aa92cc5c119ee6d8ae185f3442220bccc736c570c2e1a325d0ee68258c5be9e66d84d2b32b59f5a090d653685a142c7e1d170a9f875bd8159ca6d85f8b89b43c120b673ab096c057f59e26d84d2a61b56f5a0b050f42852142e0a1fd70aab8755cafda6b432b359faaca95ae5f50be6b06b43b8a0be5045285295c10a65aacc36c2fc5f15a5b015fd693a84eac257810404828243e1e1ecf0ad092844407e0a32dfd6c2694160a1e850a42a1c443a5dcfadfb568745dcf5afcacdbd6c2d5c2bae16d7605679eb62fe209a5058287a14290a1705575687f5c3aae15572bf69ad0cacd67eab2a56a96b44582ad855a22b06b42f121dcd05e2b2734299a0be50be599dec13d6169b05bd823f4dd6689f4d2d6ebab43fae1d570aab95fb4d686566b3f55952b4e03617cd72fab06b43b8a0be5045285294cb55c1ad860085fc59952175105a485d0525521788d756e1c443a5e4e6b2d807dab610020bf104d287f342ffe0a710b42b72b438c2c58d7e568734415a216970b0b855c43cea09530ea985c4c2d26148b0e79a9464c521fcad8a9f875bd0959dcad85378305c10be0a5f6056732b62fe2d9f50fb0b264481c20bcb0615b8695b15ae8acc256c58fd8159f8ade4fa8ec45b15b0bcb7ebca4333d15b17cb0515852ec2b7614fb05b5823f43efac94d77a685e23815beacd0a7d873ec15f616fb0f7d85f2c10560a2b0f15854ac17960aab0ab585d6c1576087b04bd8281c3e0e1cab0a7585c6c397608bb04ad85eec1756f5cd0538af4b4ba4af1cd0ad0824358b19bd2d8bf8a28b42f9a0bcd13488568481c2e12d649685e243a9ade2d0fcf9b6ad4a320a8b79488724c2d1e1ddf0469a17d3925b0c010bf885ffc2daa1d0905e4948cbc25b17f14f1687425445a38e10aa6b78b69ca21f9ecf16c30042fe2082d0ae185e2411221fc50b6685d443bc609e30e9085e04132a09510460b08b417b214bd0b9c91943145b090d44168568481c2bc2d60e6a88b7951a1f9ee116c30042e8208c1061c6f0b617e217f10fcfb2a34db56a5190bc48522c15161e8b794887e242e261c9304c98254c11a61e930a84a02343d62aa8d77a0620b62fe2c9f56cfa87d4411a293cd046487424179263d10fc087e7c10020bf10e309b6ac38baa5190a4582a2c3d1617130e498264c12a608d30f4985425ca22088133a882dc5782271d70418ac2352eb193cd860085fc42f1217110bc0877043f3e1c6136d5bbd054a321f0d7c8c8777beb9b17f154e6b27d5b3ea1f5104688ba84121abacd7866884542f121f711c9e6a73676220ad6e4e6c5335d28ae144f8e6c5fc42b8617cd05e687334299a3fc0e0e6c30042fe215c30bc4822443f8a1751319587484169a1ecd0ea6825441746147d05528d5443fc60b430f466eb36134a1e5705dcafd33d59b08fd0fbe854f5a19a0a713ab082434151a088d72668ec4416c20bcb0fe5b8695219a17cb0415852ec2b760b7b0b5db253464ba39d0f266f27d43f3ec4cd84d2a7d342d1eb8cd85dc909ebb19b15bb0bdd85f2c3c560bcb0ed59a243e19b17f10e84bf3d3a19bcb4d056b643361856092b0515854ac3c0e167b797a6fd3611ae427b4fa6c7174e035ef4da07087d8412c20bcb0fe5830ac125617cb0415828ac2a561eab05bd85aec3c0e167b36f0bcbd53299cb4d8bf8bcc342b42e14d207087d8412c20bcb0fe5830ac1256e1a564c885f2c10560a2b0a9587aac297615bb05bd85aec16d61e070b3d9b785e5eac94d0bc4a653664ba5871528485d43929b17f10ae185ffc2daa1d09555ab8bd3c29b958d048687e7c2fe20b0d5826823243a128e4d5b528733417998e4d860085fc42b8617ff0b6a822fc9ca2175f0f3ab21342f9a0bcd0e268258c3bc638e105e485f24174617cb0b03852ac3d560bfb041585d45a5ea089b048885d043f9ee6f50548877042e4216d948ca82ae4b1a6154f0bc2852bc84a2a5190a2a8522c50221d34e426c56edc09a17cb6b7a6c1375b1a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ff0b6abc334dca2090d0446a1df589ea17890ab5875ac3ed617cb0415854ac29561eab0b4d852ec28d61507046887d4507f236850428829441522c87d0bb8871c41582977d0bd1a3cf42a7e080104d287f35f4fa1d6f0a8fb99f43a5215b70b1b828dc3c6e0ab70edcb5cf32efb15c30bff85b542e9aaf3cc3bec2fc4134a09c30ae1877fd40fac87d523e87734299aca7d539e82f2c185617cb051587aac2af61d071d72916cc3c0e08d10fa885dc42c4a0b6505d1824442e22169105288e3c43f6a7e370ffc85df43bba66370a9e877b42a3efa7d533ead9f5ccfa1d450fa287f0c389e1ecf0f87bd6443b72f0b50ede822cc2e261c4adb3ed8ca42b1e0aa90517799f63a2eba7cd33ec20043f9a15293c947e9f65416092edd3ec2695147a154f0b47876e484f5ca7d8bff85b5429ca0b85042287dc439e2305d1cf487aac2b5617110be5828ac1796156b0aed87f6c3af630c1056a8dd6c3b6a3ba4d23ec5fc416920b4d04688b7441356087d041585dec8155c87d8f13853fc13fe1d9f0a2b85ddc103ebbbcd03ec3004105a15c30bff85b5507f21fc50f5585f2c2eb615db0fedb37e415aa1d230a66821f595ca0a750b8ead213777b09a55c668213b377b17f10b46879153979cbbd8b308ec4417961fcb0615824ac2f96082b0515854ac11d60a5b0add82dec29f61d070fad820ec2d760b6b05ed8781c2cf620950bf88269589da232117648e745037a0b050f4285215be7aaf6d0e97874242e620bc55b2e87d23037b17f14f5e8742589eadf3ccf5ec5fc42b861789192e85b343f8a17e305f282bc43ade7560d35ed6c058d7b5781435ec7a14290a1d2edd5ec7ffc3c52092905937aaf62fe215c30eff87ffdf97a0bd70beb8235c164e1d130bbaa97759959fcbd9736911a5197a2094ce5edb804775a245f39c085f33197b17f10e898ef75b17a0b050bb285394170a0845627a874244f2dd8bd8bf89b8042f9ad0bd28758eeb471e673810bc4742f6134a3b110570829bc2abe6b433ab087a143abddf3d8bf885e242f927532d79ec2e8c299a1dccc79ec5f1417ca1ff9047c75cf62c060aa914bb872634e7b082d0ae188455c67a17cb0ab582aecbfb626c90b668778c2efa0b6d12d48b7945ed9e33d8f558b79475c9c33d852d8256c2f961e2b05e5855ac3b563b111160734f6134a0a710b42be4f476ea09291736794f617fe1fff0e43824a42b8df93d860085fc43bfe0bff0fffb28f42b021d8105f0856243b121c87054387a1c2c8e15470b638571c2f8e1fc706138289c2c4e615f535cbfc943a26c4ed0f55856742f96087b782e8bb24168e09270e3082c354479ca3d8a63bc8f3147bb8ed0ea37c8f7f07a3b74d91ec30042fe214510fc88dd03447b1fcd0bff8290d81dabbdd521eb4265f73a0915554c85c4c162617530fe982dcc1196b998d21ec20043b820a01755c7e0f63c7e1d1f05b7826dd8fb9e83d847ebb9b43ef9c83d8bf88570c140e16070a8385f2c1056152b0add8226c11f61f6b0be682f343a9a1de30bc487334179217c91e7a75f762b861ec30b618740c4fe1c7dd858b8b9b4ae129bdcddeec7174161ab758cdeedc3c5f03aeddd5cee824343e7e1f9f0e9f877fc8d661dff5eee90385a4ba0b3edeeec77fc8972f05d059f7b7762fe215c30eff851dc2cee15770f9b851e561baa5dde92ebc1743aba40e144ee6e777a1ba15a10f9fbfb73d3bb1fcd04e1bb58592d989dd843d851ec38f644b9285285f2c10560a2b0b86bd373fdbb8add6d6e6fb762b86f6dd0e918278c71c216c35d6eabdb3edbb17f10ae182e8c2d9a1e630eb185f243d860be55d6ed5a443ff5dadd8fcf8825428f244b90e9fbc17315bb1d3f0fcf85fc42b86170d104a851e5e0bab0dd043d851ec38f650a50eae85f2c10560a2b7a6ec7aac2b760b7b0a7d85aec11f60b6b0fa8823456cba0bc90a288773459221d2304b1859f42ef9b0dd8a3ca0373a1bb9f5d0ace99acc412a1f3f406ef13b42cbea5d5692e903833ebb20950a3c8745c2a3e173f4ece87e7c10020c010f9fb497481c2e55d532e82afc2d7ef05d043d851ec38f650a50be5820ac14561eab0add82dec29f616bb05b5823443ea2b65d0bc8851442f021d4f0fc087c4411025cbd0f477957610020c010e7782bbde0ba087b0a3d871eca14a17cb0415828ac3d5615bb05bd853ec2d760b6b046887d456cba17910a2885e04389e1f810f8882204b97a1f0edb2ec5fc42f12089105a4ba6834cbb153f752eb697589da16dd045f7697639fe16dd52ea7a9761802f36d7dceb01743f02bc5d0bc0749761796092b0be5854ac29f6167b10c8bc17378bb09616a2e95bcc16e20a310e9fbc1748972170d0eef75176105a15c3582ebc1742c7a093d10c8826bc3e9e14fb0f92878642f961f1b0b5c7c1765982c4ecd82ec21ec2f961eab0fa887e442a9dc05d840082fc4134a6ab3490e9c6f43ae20b712b1b826c42bf215410a84826642ea609653b5e71e761862b56d05b87ee7610020881058987c4c3d26171304498264c3a9608330f45826943f9a574d12f1a58743c3a17e90edcb23a33b3b08010ee0828042c7e959d52ce82fbc3efed69ccacec29bc14bed69cd2cec75bc180217f16b4e82f7589da2cc1043d871ec2cf617cb0515854ac3d5615bb05b58781c125685950bc0903842fbecced0468b93b42e2256110bc4851442e9dd69d8400820b42b86c49d0474873a42c4216e9464e87bf413fa1dfd0aaf82ebc399e1f255e4e857fc2dba17850a6185814b1560bfade4ec2695e6da1d715ab6aa47417727466c64ee12743f3e931d79b6ac4743ae2b56d5c8e71277b13a1f9ec24ec269417727467584e76277c13a09330b498754c3e7eb09d0e9fac473613b09a505dc9285ce46de09d84d287a642d32561105dc8799412ca8f1d5dec87cfc3a7edd1cc78ec3004105a15c3628ea4c743dfa09fd0aff87e3c175e1c8d0bc285b7415860bfb0ffd85f2c14560bcb0ad5a9473263bdd1d0e7f826bc2f0a6b430b6e903854ba9dd1d8600b13b42dba) (ReplayFast.packedGroup 6 0xac6384168570c3ffedda357d185eb43f5a1efd04fe85a8c3d461627042b872b43d5a0b230a518559c2bfe16450f6ea910c2986090d05fd87fed0b4617cb051582f2c2ad615ab4d9c6be8e3ffedba30f2385f9c2e6e1c6f0f7787a9c183e164543d1c9f7c14b636c36bac76e8e105a1fff79d1876b4175a1fc755517ce8e3a3e0c010fffb0e8c2b0289a30e4370e8e162e09b77ed1c22fd8a222e6ceed1c2ffc3ffe1ec70a4b85edc113e1cbf04df821fc28ce56690e3f859154c3185a3860087ffda34615810ec08721c3f8e162744d1ffc94124e16452a567468e105a15c305ff87ffd6846faa30bd687eb43dfa09fd0b518215c395a1ead05918528c2afe15670aff830fc2c8a1f0d52217ea8e105a1fff6951876b4175aaaa38acb8599c39fe16450f6ea670ba547082d0fffa228c2b3a1edd0e6e82d74840a1c5705cf87ddc13fe1d670436bd28ee346087b0a3d871ecc5b617cb0415828ac3d5615bb05bd853ec2d760b6b5b2e823431147677d0e8f830042fe215c305ffa9c8c17020a970a448715c2a2e57ed276e87c342f9a154d26958778c13c61f7d16a1941434e473b750600820b5544608fd0fbeb748c3e5208a904d69827c3eee16b70ff587c342f96f1834541b20f41576e2430be67748e2fe21fff7291856851eb2c5110bd387c34e6d61d095bc17948fe72ab9230be58296c2b768422dc91c5ffc10f60a076b7a8d4a413fe15df0427a5d643cea9123a1f08218417420b130f898524c3d26171304498724c13261c5304a98774c116608f304f98582c3a161d4b0bf98552c11a617330e6587a2d9021aa238fff853ec15f616fb0be5828ac3c560abb05038306c2f76609f269f8759c2f4e1f0d276e9cdac2f9a0acd7b6e6d08e2ffe1fff0b7a858552c8680230fd36108e105a15c30ff582dec28b2c0150576851ec38f6082b051585aec3c0ee0550e5e8276458518023858b820b42b8617ff0b6aa270c2c8a1edd6de185eb43f5a1efd04fe85a8c395a1ead05918528d708614c2ede1c3004105a15c305ffb670c10ee0a770f4082ab4c13e1feb040d8306c2f96082b051582aac15760a070e5d85dec2b561e5b05dd82bec11fa1f7d702a872f417461de31aa887733b3871d1f4ce1c20b42b86c511051e9fafb138717f105ff85ffc2bfe1cff05cf875fc3eee09ff0aef879d56186159d38d18cca4c5b67f7d043d851ec38f6167b0be5820ac1456152b0f55856ec2d560b6b049587d4411a217890b48ac8f412a2091105a482244159e1dc1762087734109e6c7121f0821843e9a0b130f898524cf952171304498724ca80a1c5304a98774c11e609f30bf98552c11a617330e65bab836187eb4364fa8213d168643e1043082e8416261f130a4985c4c11261c930e298254c3ba608b30479827cc2c161d0b0ea585fcc2a9608d30b998732d9021eb438ad091d85b15a8b43dce0852552231b343ff34b1a958b1ae1a50ad09749514c98343c4a185f2c1796ca4346a187733da870bcb055da6ce562858d43860085fc43ea208d105a485e242f221dc90bc082b0428b275d1040d82f9410561cbb67c16250e2b76ae430ee66c50e2fe215c30fa8823441792b23d0bc485b34c0d21d490bf19d87410b1ae438bf887aacadba2c910fa8877245f8196438a4582a2c3d1617130e498264c12a608d30f49b944487c2cb6ce521c2eec2f760a2b0f158306c3b562b44f121c59157db9a243858692df51702148b054587a2c2e261c9304c98254c11a61e9321f0ab443a8871ff7669eab20c15ada4438bff85b543dba1cc35c21c2fec2ff61ffb040385f2c10560a2b0f1582f2c10b615db0fed87dec2ef61e5b057d8286c8ec20ad51d927be0e172af2d4d7c1f34f43fedcf838ae185ffc2daa392cdbc1c20b42b861fff5ec187c9cafda7eab276e85f34159a154d5e4182e8c2f961e070a7d828ac38f650511764aa3b43efa08fd044e8bbd37b079d8304db93b733b070c0144c1855343a0617cd0add876ec2f768a832bf685f2c10561e2b0b6e82a0414760b5b0e9d85bec51ee6870c4c1d6945c305f18385e693b7515061edd061b7860e180217f104168570c2f921ccd05e482b3471c20be505d185f2c3c0e3de10a5587aac29f60a2b649685d4599da1c7b37c887764b1a665370f94821b3150715bb05dd85eec2f960a2b0f158281c3ff616fb6bee87df3790717f10ae18e3842f923cfed641c7cfc398e1dff0fffb420c13ca39010e898281c2a0e0b970af7876fc3cce17cb0a95992cc535a3f150fb58eb9448bdd0838f1f82dbc5cda0b17755e82e55977a9bbd104ab13b42b3a9dfd4d01b680c121a088d798182114535a21154d81871ecd9220a2b05b58917b3607b60313648917c2ad6c6030eb57cc0e134ad503435e85fc5e19ac4f5388885e24422a17cb0eb582dac16f6082b051585aec38f6325d13647540e2fe21d096c669b2456c060b050a7287dc439e2c87d7d3e8e4f43d5609ab05d585f2c1056152b0ab582aec2ef61efb5b2e8e7a4389ac4650eb78547c2a7e1eb77b01e28f58999b603908aa9cf44d920bcb0fe5b180e2f96082b05bd85aec64b9da03d35e82693340709a55bfea280c111ac6bcc501c5fc4105a15c37001874243f8a0891046887aac13561dab05d585f2c10561e2b0a95821ec140e1f070a7585c6c12b61efb244885df416da1cbd043682e8c163a880312d48b12310070b050bb29b9444de22a450ff17800f49ea0c01122f855ac16d617cb051587aac185608d10fa89184411423b82dbfec30042fe208452d8087714535a211504868223587fa17890ab582dac2f960a2b0f55830ac11a21f512308822847cf9c3fd8b9882244d92239e90f6689b233bfb17f104d282cd5867a46db2e929429515fa0b050f42852142e0a29ad0e9785ebcb602088d44fea0fe540fa31cac4fee7bf54e7aa47d05e285cc417960be51cf485f2c2e223ae50ffc998db3dfb0c010bf885ffc2daa17890ab587dac2f96152b0a5587aac2d3614bb0a83823446d0a977d054885dc415828f3cc57ec30042fe2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9b70a63b510c3e321eb75b4982c5d9d260ad7052287384735ea6192b348add39d270b0d6ed182dbdfb45b69384d2a6a4d052617e70fb78e6bc2eaea413058282615c6259a9384c68525c3d7e56696ed1a986414860b05052287e143b0a93e30f6b60a4e17e209a504e185ffd96261d8d0bc68225c157e0bbf7224b14458e22147f04c2acd0c3ebe1e757589ba84c3d1ef71377a0adc4c3b8214950b5e87df429f61efb0be5854ac17960bab23b087d45a6aa1691316d872d460228b80fb89c56852245b713bb5bbbd04292a14b505f985fcc2e26089304798722d17027fb8f589c5675e9463328e589c2c5d8e2209a57a24a904c130aa312f189e1e8d4627c511045f70c4e180217f10eff87ffc2b0215890ec48721c3f8e0c27729ebfc94a95a0926ca89c747c3bfe0bff0fffbc44c10ee1e770f93853d412521d1377c1a904c116df113c10982ffc3ffee61304f28779472020a070f0385f2c14561eab0ff5830ac38f620950e898719c38be08f563f17984fe42620950fffb684c3b4e177577c17684e88d2ef830fcf7a84f93ead8ad23b07284e1252446962887c84e3bfe0bff0fff879fc38ce1c5f047aa9bd304270bff05ca824fc3bfe1fff46098799c1252d412c609e504c5cd9f4138fffb34f4114dd413bb7ea904b282709290a7aa904e2a7e1dff05ffbef8c13ca15e51c808281c3c0e17cb051587aac3fd60c2b0e3dbff8ddfc61c9f0e898267bffc71dff05ff85bfc3a26157ef7f1c2ffc3ffe20950e898571c152e08770e33b1f8d9a7a0a0ee3f1d1d84af922b44fdf1c825577c7af830f8c821e558c60a430586a0b8c3f0a1d850e8fa4f8e16de173f0e63878fc1002aee3053b82ddc2a6e09375121bcb8c87c2a9e345c08522c1516de69794885c4c3926088104d88254c11a6563715f06a78e1002b56d521eab4441102d0990ba98734d8f3a0c310b898264d042a548f0ea585b2dd3b9aee38f9f82ffc3ffebae30e938719c2cce1ca70553a890de5c643e141726eb8e76ea0b170e9facd0c2ebe14af512187f3be5c70b130f4985c4c13261d4b0f45a2e04ae9982e38bf88570c17fe1fff5c7182e24118a14c50f2385f9c2e6e1c6f0a7787bbc3fde1ea7769c856846185b8e38fff87e9c3a3e9b630ace87374398e09b74871821fc9f8990e3858b87cfc17feef63047f859fc4322ece16d5c853ebdec70bff0bff9c68c6652a75937d495294ed8a63d56db1825fc29be098f0f3a9d60bb6c7173f316d66d8e180217f105ffad58c130215810ec48571c3f8e16277f92a3d643d5615ab05d5856842f960a2b0a95821ec18361efb5eca6d58e17feb9630a4b85edc397e09bf043fa9864acd1b9638f9f82c5c136e082d0ae18edd538c67ebf051e854f566864d3f530ca3d643efa15a121f082184682a20c363c8823443ea209110bf8a108c2f960abb043d8281c784aed43040d877350686082b0ea685ded6beae05504648772428da30c305629a77412f291116208b18a485799c6385b594ebc6189) (ReplayFast.packedGroup 4 0x3b7517368825428f214f504d2820b42b861dff05ff87ffde6a615ad0ed682eb417ba09a30ad182f1c3f8e1e970acb851dc15de0a9f0b5f85dfc11fe14ad0b3f8599c3a26092910c8853ec3df617cb0a9582f2c10f60bab43a98783d9a7a1dd71d88a6ef5b40608d10e7f82434151ac1510f428597d3e9af602c3a9f1c45df061dd70b2fa504de0a60b050e7f907e53385f353e8a9877943dcae53d1dba85fc4134a1dff0fff824a43c52babd0514858a42a4e1d270b9387c9c2d4e1ea704d38569c10ce14670f338559c290ef4130bc4bbe0cacd61da70eb3826151825d153dcc98747c180217f10eff82ffc3ffee8530ac082f842b121d890e4382a1c3d0e16470aa385b1c2b8e17c706138589c2e121c897f928744c3d5609ab0ad5876ac175617cb0415828ac3c56152b055d821ec140e177b060d85eec3df63329047eaa3a5adeae83d473682d1df0a60b050522aef8c2d0df853e189b0055e0a61ce10b437a14f4f263b75173687cfd20a5f05384d2829c4130abbe2c829c2694412aef8374c98217c3a8e1f3705378305c143e0a170a2f859bc116eca1363888757df32608d6d3c9c2ffc3ffe09e51c80bff8c140e1e070be5828ac3d561feb0615871ed87260a97043bb1f8c38cdc39384d2877fc3ffe1d1320a18209c3b2e0b970b3b879dc13de15ef0f4f856fc3b7e1e67638882f5df32709854a896e64e136e3b750e8fb510bd3270b950eb78547c3a2e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 43 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 43 ||| neg 96 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩, ⟨(m.upC 2 0 [3, 0, 6] (by decide)), ⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 1 [14, 2, 26] (by decide)), ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.pinC 12 1 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 4] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 4] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 31 0 (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 63] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), ⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)), ⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [36, 46, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩, ⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 45, 57] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 16] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [61, 49, 41] (by decide)), ⟨(m.upC 57 1 [61, 49, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 62, 26] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [58, 43, 27] (by decide)), ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 52] (by decide))⟩⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.upC 60 1 [44, 28] (by decide))⟩⟩, ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩, ⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩, ⟨(m.bitC 1 0 3 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 3 0 4 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩, ⟨(m.bitC 13 0 0 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 13 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 18 0 4 (by decide))⟩, ⟨(m.bitC 19 0 0 (by decide)), ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩, ⟨(m.bitC 20 0 1 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩, ⟨(m.bitC 21 0 3 (by decide)), ⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 4 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩, ⟨(m.bitC 30 0 0 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 34 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 2 (by decide)), ⟨(m.bitC 41 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 45 0 3 (by decide)), (m.bitC 46 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩, ⟨(m.bitC 51 0 0 (by decide)), ⟨(m.bitC 51 0 1 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 0 4 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩, ⟨(m.bitC 54 0 1 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 0 0 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 3 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩, ⟨(m.bitC 2 1 1 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩, ⟨(m.bitC 7 1 4 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 2 (by decide))⟩⟩, ⟨(m.bitC 14 1 0 (by decide)), ⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 1 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩, ⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 2 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩, ⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩, ⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 2 (by decide)), ⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 36 1 3 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 1 (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨(m.bitC 41 1 2 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 4 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 1 0 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 2 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 1 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 1 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 42 0 (by decide)), (m.pairC 4 1 42 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 4 0 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 59 0 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 42 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 7 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 42 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 42 0 (by decide)), ⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 8 0 59 0 (by decide)), (m.pairC 8 1 59 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 42 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 42 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 42 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 16 0 59 0 (by decide)), (m.pairC 16 1 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 42 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 59 0 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 42 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)), ⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 0 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 42 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 59 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 42 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 25 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 42 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 52 1 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 26 0 59 0 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 0 42 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 42 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)), (m.pairC 28 1 59 0 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 0 42 0 (by decide)), (m.pairC 32 1 42 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 59 0 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 42 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 35 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 42 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 38 0 59 0 (by decide)), (m.pairC 41 0 42 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 44 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩, ⟨(m.pairC 41 0 59 0 (by decide)), ⟨(m.pairC 42 0 44 0 (by decide)), (m.pairC 42 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 42 0 47 0 (by decide)), ⟨(m.pairC 42 0 52 0 (by decide)), (m.pairC 42 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 42 0 55 0 (by decide)), ⟨(m.pairC 42 0 56 0 (by decide)), (m.pairC 42 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 42 0 59 0 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 44 0 59 0 (by decide)), (m.pairC 44 1 59 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 47 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 52 0 59 0 (by decide)), (m.pairC 52 1 59 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), (m.pairC 55 0 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 56 0 59 0 (by decide)), ⟨(m.pairC 56 1 59 0 (by decide)), extraU0⟩⟩, ⟨extraU1, ⟨extraU2, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 43 ||| neg 96 ||| pos 107)) (b43 : f 43 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [86, 193, 214] := by
    by_contra hno
    have : (pos 43 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 86 : Nat) ||| 2 ^ 193 ||| 2 ^ 214).testBit k = false
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, h86, h193, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have b43 : assign p 43 = false := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (assign p) result b43 b96 b107

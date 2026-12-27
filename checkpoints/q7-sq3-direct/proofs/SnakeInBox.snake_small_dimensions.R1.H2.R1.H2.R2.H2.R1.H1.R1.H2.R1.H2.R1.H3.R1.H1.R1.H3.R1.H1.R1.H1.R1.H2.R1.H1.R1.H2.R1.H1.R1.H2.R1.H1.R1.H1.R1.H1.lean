import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 20342374440963) (.fork (leaf 78582687194285503361908741) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 1138699) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370723245044590043146) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198828687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503)))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559497)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801122309) (.fork (leaf 83418980840616371454885892) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 30238650327047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 2080612379)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671579283)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 125905692598437))) (.fork (leaf 125906229469349) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291368085293949090)))))) (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57728185999397)))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128105521160329) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130304812884139)))) (.fork (.fork (leaf 130303739125901) (leaf 103915460010125)) (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109)))))) (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 131403384971407) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905)))) (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460787))) (.fork (leaf 99517816152213) (.fork (leaf 134702859460757) (leaf 134702322458773)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 1499191)))) (.fork (.fork (leaf 30239992635415) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472885)) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734412128261))) (.fork (leaf 125908377215173) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 56629748359175) (leaf 56630687883271)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (leaf 57730333745223)) (.fork (leaf 57730333745221) (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (.fork (leaf 51132458688581) (leaf 42336231399437))) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59929625468997))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 43435743043599) (leaf 61029271330831))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473)))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954))))) (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 51132995624981)))) (.fork (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293))) (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65427317923927)) (.fork (leaf 52232775720983) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122610110881991) (leaf 119311441649815)))))) (.fork (.fork (.fork (.fork (leaf 135804653068499) (leaf 135804116164807)) (.fork (leaf 135804116164759) (.fork (leaf 135804653068487) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513)))) (.fork (.fork (leaf 103972048137830297584173128) (.fork (leaf 103972048137830297584173080) (leaf 123709622509781))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218709) (leaf 143870437670901272314216604)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 122609976598687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 123710025212113)) (.fork (leaf 123710025113761) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))))) (.fork (.fork (.fork (leaf 1908841) (leaf 57731273269289)) (.fork (leaf 57731139051561) (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)))) (.fork (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 139104396091621) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 61029808201775) (leaf 69826438094895))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710749391465442230478))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311194236051052899713198) (leaf 149311710744885116767158446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192107217)) (.fork (leaf 132507192074449) (.fork (leaf 132507191877809) (leaf 132507057856721)))) (.fork (.fork (leaf 132507057660081) (leaf 132506789224625)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))) (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 2007157) (leaf 68727329300533)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664330421) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519461942)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310192311) (.fork (leaf 136905775554793) (leaf 136905775554745)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775456473) (leaf 136905775456441)) (.fork (leaf 136905641238713) (.fork (leaf 136904835801273) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 8389615723) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 17114816755)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607285) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 70927023825007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4325721)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4211071)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (.fork (leaf 4538783) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (leaf 4440565) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 4555263)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543863340) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422977096) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))))) (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 12550602776) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11544059948) (leaf 11678277678)) (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 13087637548)))) (.fork (.fork (leaf 113261241024556) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 16308863020) (leaf 13087653934)) (.fork (leaf 113261375242286) (.fork (leaf 11677687854) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 12214558774)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffca90685320533043355e92d3e244b310a5c66c687fe2a41a14c814cc10cd57a4b4f8912cc429728d0226caa24136899b504ff22a2e227f80a60053129f121664a8ee54569acb0ffe2a23025980a12546a03fc039e80ed20f1f07c381f501fb44c100ef907fe126595195a34053b31df70fff2a2303a1c0e8c0e9703a681d580e584c100e8b0ffe07ff951541d4cd3e502d0d3e8a48653edaa241513c9acad3e528d014fba9f455118a890544a04b314f96a2243ff8a3521daa1ffc53ec0f210ffe29b687f9829023ff8a7ce4bba29f121664a83e884f09d721b011b0e86c1036201bc80e48136329feb46800ff00e7a03b483c7c1f0e07d407ed03f6c0ef8cc104281014001ecc87ba69f3828e885dc85150ea18654a9fd14ff50a408ffe29f3946800ff00e7a03b483c7c1f0e07d407ed078ac0ef8cc104281014001ecc87ba488b1283044fa8a3a036f271280d82227a06ef031ec08d00a6743222276c27e41ff81ffc05a11fdf07fe07ff14fd41fde85a9a7d10ffe29f3946800f880fdb25dd016928ce5161c0b530f860ffc0fff03ca346807474335e9f143ff8a7641f56091c0ffe07ffc29083ff03ff8a7a80fee07f7a1fe40ed4079003e201f541fb62f4926b2a142a8ce41ff8a33c51a929b694ec8a75c89fe052f936899b5053c768d001fca9e1c3ffca376074557b0c90c83ff146803c0a8ffa03a003b6c1e4e079403e401f240fb207fa29d983bed0a1253010f41050a8b0f07fe07ff81f69a3401d3a0ffc0fff29d383a380e98075203aa536683ff146801ff40740076d83c9c0f2807c803e481f640fe207f203fd03fd8a6dcd385077db161d12cc09c709d7210a40d808d8e47dfa1b041b1e0e3e038911620a6884c10459b8da607eb414810ffc046a0427810a020e887a043602361da62a89ff028081b040d880f7743da21c201c2c0724295214dbca35f0bba088ab6daa6734da60ffc0fff07fdb468075741ff81ffe536528ce075583ff146801ff40740076d83c9c0f9007d903f883bed8b0e896604e3936893c0aca1310f3014810ffc21ab10eea28e8147e0f77432a2140043e0cc10439022cdc0d880fd6438651a1829022e390ffc0502028001ed11eeeca0c06472191918ccbdfe0ffc046a28ddb46801ff40ffb03a003b6c1e4e079403e401f640fb407fa0f7ba15d43c0aa21d029021ff80e040706070f14bc58b1024cf6980a27fc0a020f7743da2231ca5480579063d82dec2cb41ff812cc530107dfb0f1d3c0a042805330297c428486c1070f0d6b86b2805c542e22cd5120c28dae432d4dba854b14b790bf00cd7050b14bc520e886c046c3a36390d8206c406c7838f80e4807122771046405bd884ac11cccea806d3a1b510daa8dae4360836180d880d8f06d781c240e180722110d13890533c1ff8a52607b44507946fca54852c84423041d10d8486c546c301b180df00e0e0703815e45b6c8ae6023202deca3601656301e8b8e455b8369d0da886d546d721b041b0c06c406c78375c0e040706070f039180ddc0709038601c880af2046405bd946bc9ed6859645c3217d418ec0c7b02db2176178a804e82813a1784278422bc18ce52a0083a528285c721b010d820da70382038b81c7c047258e52e6150be0060842f0196382748335c142c527e6941241d10d8086c246c3ab6d90d820d860362022181c2c06d8039251a58c07b3af808c80b7b445907fe07eb229dca4224da2526ba2b98a4a20f774200a119818f6526004732369d1b5c86c106c78375c1bbc0def038101c180e4409cf02bc8ce196dc28b2e441b91978423041d10d8086c24362a1b041b0c06c6071f01be01c1c0e0719c3215e4232e2cbaa44627f66923a41d10d8086c103690369c08c8045a08e5046404732369d0da886d54360836180d8806e2038101c181c3c0e46037301c241bce070c02bc948c014ce851622dc841845c342e390a540b7b051f882a50a3c0b8642caa1951098205f1065b84c042ec41481137e092f290d26b190842066d43370345d4c3c1001696e279c52131473c0942040642190115895e410010a4087fe04dd8295c09c404e007a7a1eb5125e05101a5b9477d116c51f5423303ddd094204b5468ba1a310cdc0cdf0336819d8358c42d828e7840683ff146aca3548520425081460096a8d174346219b819be0699034c013e10c6c2db61a51841d00c8a88e743160227827641001a39884a1025aa345d0d18866e066f819b40cec1ac6216c01019a39e51ab28d608e6856f8935d150c15460ffc0f7768e1a369d0d820dd706ef0273c18f613f211cc8472441d02279988440454e980e4661b6872483ff03ffc1d1c074c03a701d480ea807554757019b0142d46726258165a8b72051508300b8696db10749a5106d582330f7783ff03ffc0edcd1a00e890b7b023202e19943e245a0b682e1a09ca0aee9b452f4016b2cda2a85a34368a224d19657a00b59660dc3ffca27c89bb052b814b8219a84e502708271809c80e8703a303a5c0e9a0751075381d580e58074864e001d15a2ea863002da032391c7e872046c301b101c9c070c1d7b218902e2d45ad0d808d87436081b101c7c07240647219510c646a16a2bc065468b3215d016f49de616fc4ed006d3838581c7c0b86464722c1e823c14810b8c8b8e47ff839190e4886c103620369c1c7c07100c912c728191cd0db43a5218c8107413210280824bc0a2005d8474f22f3c18f40e9659a51411d5e3805cd4308b36287ff9368915be47c105770932c49ae857202ba03a1c0e8c0e9703a681d580e580e9e61bf94460a24e4fce451f81228a2353bce0a54511f5b4c3446d1c7c85c1036089df104cc933d921843e16784d0859d4e36988360838f9b4c419340c600c8e471f21b0416f73bce171c8ffe07ff839ec1d4caf49191522b9c9acac37f09d711f2843cc50ec4326818c0191c8e3e471fa1c810e4286c106c301b100d8c06cc06cf81c700dc0097a44bdb43b50cb81d590627211190be841ee812c711e0ca8b698471f21c810e4286c1036201b181b5e0719038e01b8012f4897b451f8170041107436345e10060c0c10aa4300818141c3c8710436081b101c2c072428670bd266b2d43209b0a85c5452b816d0333219521ffe0adf23e093fc8921806251267a2bb8499624d742b910f8587b28e8703a303a5c0e9a0756039613c2675053ec89ffad08226d1342810c0c10aa4300818889aca8e1f4388236180d88072903921428916f682de0ca8ba5e3a8f0ffe07ff942641d4ccd6545738213e1c5c15c89f9cd093465b0323916f682e6a1168c76032a239190d820708070b038fa71242adc3244864643620ea710e1416daa1064ea0499f275441330fff0297043355e802f49427281384138c04e4074381d180e9a0ea703ab01cb00e92874867ff141b50ae405bc4ef30fff2807231180c480574074f34180a0c2864d063b019193260ea7aa08c19520a408fff0723262250d820da7071f03239670c062c063303a590e9489ff2823a227860aa8d2f434c219b819be066d06b301a30358cc48e87ee239e0802d026436081b000d9a0daf038101c181c3c071502bc9409d1c7e872246c30363c1c9c0dae281781190122c88e6420a84408200a2e390b820cbb462f81761081a863c7d79214c171d052047ff8369c1c2c0e3e032323239670c063c03160f1500cb40e9643a522e1913fe092f05938239908e4883a044f136e52452c1564ef28b7a05c72edd5693e063c1f210d28c693405d8464729d7818be0626432a2e2e461fc1895a4dc3ffc9ff084e50272127003a2d36899fe44ff043031359592190f861ffc2d651cf7052047ff93f3549960aee02ba015c81d0e0746074b81d340eac072c074f21d410e8ac9c0459b8259897f68502028001d291d2ccf2f27e7214540ca88c770c91219190d88070a22dcba9ca6ea4dfd829023ff81ffe07f8073d01da41e3e0f8703ea03f681d4ccd6565dba1fa50ef88966059b92fed0a04050007b321ee9941806464647231dc18f4f1520a408ffe07ff814a814ae4da267c601fe01cf40e7b03b483c7c1f0e07d407ed03a999acacbb74f1581fa515ce096621bf84eb843cc20340c6181df1166e4bfb4281014001ecc87ba451d928300ca88631191d040147ff82adc49962d650577015d00ae40e8703a303a5c0e9a0756039603a790ea0cf3967ac228fc8612847027b410dfc081a848a041793dad0d820708070b038f8170cb580191d07020383015e42cac10050c0c10aa470f2387d0e2286c106c301b180d940e0e0703821590af2082f024505958200a14811ffe074564e022cdc12cc060625fdb0dfc0a04050003a523a5914764f2f032a218c4081a8c8e44ab838f90e4286c10363037780dc009774234831ec09dcdb860a408fff279601d1593808b3704b312fed0a000a3a1d2d0e464360838f99c3410059e288664278e21b040d800e1e0855019190e448d8f06d70239d08e4a754020b4ec08200a369c1c7c08e7423921919082c06069d81040167610239d08e484160200a48740802c3f74206a181a1bfc14811ffe057a2773a27fc0a020e9643a5222bc18ce40bc201913bdd0a540a3b0278b3b0809f211ca14ce851527760231c239438781c8c10aa032a216d00c603c8e170d0da7676121b041c3c435374b30ffe07ff81620167486ae46afa19b819cc066d06b301a38358c2f1c0fce81d259d90046405bd814789d6e8b8646d3a16d00d820b8e470f0e965215405ce02320809275bc38590e1886c10362038780e410a3e1b4e9a1287210401490ec3f786d3a1b550d8206c4072301c3016f7288211cc84724200a9df10d8206ca070b02159170c8415041782c18122c85954ea686d983792379d0d8206c4036a8119016f6277c11cd05a226e1014811ffe0a16272e217e021548622070f2387d0e2086c106c301b100de40e1606dd81ba40e5207242733214a80902279a482da20e82c8e27c1434f234f90d42866e066f819d01acc0676068f139d113fe0501074b21d293d0b2b0608028fff142427e740a2c0749432a22df83d0a0b86539321058090c130e1375052047ff8299d87028a3a028f020e81d2c874944ffa6e7a1bf937708720040145c723ffc09024df02710a14a89c7e0e9644638239908e4cde00206a20b89c8286c10369038f808b486464647231e840ca65521bae0dde4cab052047ff938ad1c7c8720436081b101c8c0654428a882dd0a2c074a500aa9fd9107409bf049789f4585b6bc72191c8cb6032a239190d820708070b02dec6d3045b9170d04004200a3ffc8612883a26fea28bc1474051e074b21d25094226e7578e217e4081a8d6646b3a1ad50d6c881f03370337c19cc0674194ea345c19f4069a06970339c0a824db94203211840934bb9614ce99b143792379d0de886c1036201b181c3c0719072301c801c750bda0a408fff04ff814041d2c874a4463828e808e4cde00533a66c51bce8c7a03620f1512b64145413b409de19a9c2f28326828fc18ec0646471f21b0420c2277c430b0a674379237991bce86f44360836180d8806c6070f01c641c8c07180390038e89b6c0c8e53af18fa834021a090cdc0671034f019c00d682f1c4f830d8f3521052044df0128425a42e3914ce99b146f3a1bd10d8806c60390038e8191cc2e6032a218e8239663ea0ffc0ffe07ff83fd91fdc8aee0ea90b8e43ff03ff81ffe4d8545d3817500baa0ca6065381cf81cfe0ed7076d01e440f8c0fae07ef03fd91fdc875443360247c9b0e0f3f614b8b6c077d4b6bc914e3bea1ffc0fff2148933a09aaa4d6566ac135719ac0066c26b5935d90f0c0f7e232d079987ff935c49adc876226b4074e87ff81d689ad03a3a8cb44643475bcd68878f03e9c8cb43cee98864d6226b243e1a460cd5ba14b83cda63443bfd852e1dca08028409020511968733c1ffa6acc3ff80f2132320f2931fa171c85d605d7465b83ff03ff81ffe0966269a214d01cde073903b001d881e1c0f7b07d301f550fb487dc07dd01d390cd84d37269fa213cf7bc14811ddecbfb428003dbd0c0c05a11a51b38684ff0142498203bbe0ffc0ffe2691a10b81cbc0731039b01ce01cee0e7b473f01d051d0c066c260da14248ef4397e0ffc0fff267c933fd9a200e8703a303a381d2e074d03a883a9c0eaa8eae039611b511ffe050923bd074585c721ff89a008bae0315031580ca2077105cf017440c9c0c9f07fda2adc0a1406068d594c688d130ffe03fc81e400f880fdb0f15b22a87ff03ffc0a62101163cc039190e4886c1036201b380dbc0d8703880335c0ed4079023c50ea68200a1ff81ffe059926483328d99b6840c039901e511e5c0e8e43364c6883ff133581ff607da066bc6898336133350a680e6f03b003c381ef60fa607d7c76d87ff932ed11f408fb0396a3a185f0486ce436821b450d8206c606c7838781c8c070d071d842c899e43ffc995c0e8703a303a5c0e98074d03a903ab80e584c2503a2a14253abd31a10e840edf03ca83e581f6e0fe707fb932908ef41dfa0a13132a0ffc0ffe07ff83fbd0ff20e7a073d81da40ed40f1f03c803e1c0fa807d507ed83a995b5e077c65dd4c2587ff131d4991648c121dd879e87ff931f90cd84c82439c81d881efc0fa7263d874e87ff919681d1e8e6798ef07fe07fd81f6a2d3d31dd1e6cc29726348eefa32d01e8663441ff81ffc073203ad01e181e3c079043ca23bfd0cd8429703b92285a331d3185142e0ebe03c281f085b28465a0f314c5a43b083c3c0f7c07d216ca119683cd5314d0894075803af03b385b28465a1d6d040145c7330dd09200927024a01cc00eb4078603c703c780f244c41077fb0a5c0ee48a1602d4c663a61c21424109e09766320236fd0d88070c02d11053a3bd0772a618a1cb80e6a0e7616ca11968733530a88cb40f3e077f03ce84f2a477a87c30966261121d640f08078d5b29472e2398a3e1a3ded1cb898388ebf07c304cf48f7a3bba08f2b652080287fe07ff8102411f408fb0396a39fc0e82c28e0f8e2f82a47c010050ffc0ffe07ff9300497f6881703b521db90e88866c05770c0d894da3b1a0ffc0ffe07ff81cb51cf6c8a70e8305880200a2e390ffc0ffe07ff92fa114de053803eaa1f690e9c8aee048f819b097d449ca0f9b05a006073ec083ff03ff81ffe4be143c821e51914e3a3a0ffc0fff028512ec097744bb765e512f54979e87f243a932f407ddc1ff81ffe07c943a623dfd3c0ac0da1ffe4bc503ff03efd169f2f1e0ffc060606078fbf87ff92f0197840e9e42ba2fe7848f878156ca41ff81ffe075547dfa247c3c0ad4220ffc0ffe066b478683ff03ff81ffe0fef475321f790aecc84e080285c645c721ff81ffc0fff253681fd81fde87c407ed83a993c5648c0466b0c8a90acc0570259510dfc941a13ae03dd32ddd083c4b6b429e029dc153c07e94eaa0da610b9a8e3e439021c85179e06c1036201b180e0c0e1e038c81c700dc005d844bda25e9178e040d4627220dc083409560f69030fd0cca2cbe1ffc483203f4ada618f940e3e4390a3d990d8206c60370127d84bd411d10a408ffe09ffa19b519bc867043392339d0cdc0cdf0338833980ce80cfb0342034bc0d3c0d76034d01a081a5c06b616d192cb00fd2b69863e5038f90e428f66436081b181c3c06e004bda25e9125c04a0259aa235808b804784288813b193b005c645c72173518bc8bcf19920176112769fda0a4085c652442146409f0cb2d45c7817a633ad27642e3411d18fe2148208e8852042e323ff8958acb01059f01fa514ee483249ffa10780cda8cde4338219c90cdc0cdf03388339819f60d16034d01af00d040d2e16d191f91114e0451046b0139808f0b322428c813d517b6094f431c210e00b74d92a080085c642a0822f895e2468f57ba8ca946970853c053d029dc958005cd4203231bd00dc11d10b8c8c8f49ffa1080083c066d466f219c10ce48ce743370337c0ce20ce6033a033dc19f6069e06a38343c1a2c069a035681a081af60d2e035501ad85b464a160236a806d15de0c6f06370b6000b9a864c4457214f016cc0610023f056587ff01ee994180b3e957f05150ca9045e8df3040047ff01fa514ee468002c4031ec0c88862c254192a9c90483264255581019150c0550434f219b80d00d0a608e8acfc16cdabd3423c411d10a408c8f4336a33790ce086725936a19b819be067106730245c19f6069e06ab034580d28069006bd81aa811bca91c02a8215e0116c048204830150866c8ad614254016c40c988c2f16be2d088647a3ff8107413ff513a019b50ce086724337019c419cc0d5606bd81aa80af0336442c0216c4114e064c47b321978eaac1ff81ffe49ca07fd81db80f2807c903ed01fc80ff4075562c3a247c138e096623dea2b7c49ae850a066b9284c9428883a09ffa10780cda8cde4338219c90cdc0cdf03388339819f6069e0687834580d3406ad0341034b80d542da302d0811d10a4087fe10f31285513ce4a1d251b83f5914ef1fc60ffc369863e5038f90e40872143da21b040d8806c60360036bc1b7407020383038780e1806e004bd32879116c45a5114022e19147e4b02090292220ffc0541250b03f5915de47ca16bf87b4853bc7e083ff4a0e82d0ca10a3373162120484eba0ffc4a0507bbace191c7c8721436081b180d8006e009d7111083ff0162090640fd65b4c238f90e4286c1036301b000dc013ae04bd31f280f68c9f34336abe983385275c911049e0467da19f919fe866e066f833980d000696034c81a940d5006b206bd01a140d402da391e505c656d621a010cdc069e02a8215080b9a85d938b70400423a235990d68aeb4577a019b80ce2045c0203233ec0d042cfc08f10fff03361229c0e880e8e03a601d380ea40ea7075749be87ff90a5c747d22f115be24d742b91243112cc2f61027201818922a49b24247480da4d5a1ad10d6c8671033a01a0819cf24820802c986466f219c119be0671067d01a085b4608de446fa22789332499b440f8168647cc16200902118a1ffe09e716d6120500e9487504633816986d30c7ca6061100c81c7c84e80278a1b04091c0b7b0295277ca4c0878910d3c866e0340492087ff925001d2c9ffd24bd0b68c8f84237a0800840142e322e391ffe06804340a19b819be069e034d1252c080c8a7a2347815419064054002a1016840ea085cd61bf8da610bb20bb70206a38f91c7e8721642101b041b0c06c603a521c080e0c0e1e038a839380dc047ca42ec32169082c063c02e11d4c829021719150c08bb02a8223790a780a4702e6a17a417ac13e20800840147ff924810d00866e034f124c8080c881f05430154114ee48fa0ea1040142e3229e80aa0854202d0831ec670c85cd61bf838f90bb2040d4360840a808d20dde051d09fb8200211d11ffe2da3198b81d410b4c437f0cd38101959f8a35619f68cff4337033980cda068006b301a8027ff242e852e933e0800840147ff815980ae01e2442fc0bc70219a0e8f57b09219114f40a77020321d41103e05a621bf840d83ff03ff81ffe0ff647f73229c3aa417190ffc0ffe07ff923200f9207f203fd03fbd0eaac587448f825988f7a8adf126ba78910bf00cd7246711a3c0aa0c82402a103f59167c05cd5b4c217641c7c8721436081b180d801c5b03702d4f8200211d10a4085c64647a3ffa43dc3ffc918642972460b229c747c2598916923021ffd1e2e19ac0606245da935c091d1ef61ffc0fff03e203f6c1d4cb22a45738fc687ff015980ae01e2442fc033589154c8a703e203f6e452c3ffc0e980752914b091f057747bd8200211d10a4085c64647a3ff81ffe488503fb03a9990f605c647ff11a3c0aa0c82402a101fa5167c05cd61bf8da610bb213ae071f21c850d8206c60e2d90a482002100514f45946091c0400423a214810b8c8c8f47ff11ef58f824864429e029e8152e05cd4203217a00bd2094e045d8bcb013de84f84273214840a340519032622ddc08f08b6602b421140157612020800847442e321541150c0542020321735176e346a51ab04004200a2e391ffe1ffd0cd38101914f4040d4417020bc082c09774497121080e94849e02ec218f03a988bef42e0818847d84ea720a408452241f2149446fc171908a42dac57c40b41c0d0084ec433701a78154e855042ed163d82002171914ee4680240a120903ffa3261434021a090cdc0671034f01aa640e410010b8c8cfb467fa19b819cc06a80350015e0154e8550454301508080c85cd42ed2da18290219b564da866e048b8117019f6237a08e8852047ff820e827fe841e0336a33790ce0867243370337c0ce20ce6067d81a781a1e0d16034d01a081a5c2da323e7a29dc8fa40e9663f0016848fc888d604538114409cc04785991214640c6c04f5432321280214a1c8608e8846d5254a1170895411d10a4085c6490ca22f808da88a702288139808f0b32242dc014640bd31a3a0b42338661bfc7cc87ff81d410b4c82660e4286c6442531ca471f21c850d8206c60370025ed8d0225ea5dc211d21ffc0fff03fb22bb8753c1ff81ffc0fff23d5218241cfc076c03c903e381f5e0fdf03fd23fdc0fec8ea74272819b05b2842971e7d07fe07ff11e150a620a660808a39190e4886c1036201b380dbc0d87038811e608f2887d5433607da83ff03ff81ff6866c0ff30ffe07ff91e210cd80e7b03b501e401d4cc78a214b879e89d7077e887dc1ff81ffc0cd71fdf07fe07ff03ffc8ef40ffb03ed03fd81fde875562c3a271e344c3ff88eda4297079d81e641e7e0f36086681e790f420eff14d98168633341390171c8fff239711d590bac0bae0315031580ca40e8603b883ab90a1406060322238f90e40c722436081b100d800d9f5e770fff23a5239b81d7e078607bf03e3c0e98850a09b1a1bc924debcc6171c8fff23a2217500baa0e7f8dff040145c723ff81ffe4739429c014e40faa874e639121685f6b43ff88e68879042850181a353d1c890c0c29b36455059903030ca7191543ff81ffe073c03b403c781f4e0fdb43f801fd40ea49e0742852f0e8200a3ffc8e308409020501cb51cfe0e8617c121428f8e42e391ffc0fff236f11c110bac0bae0315031580ca0077105cf017440c9c0c9f03fca3ab90fd8850a02d3465885c723ffc8df685d402ea83b680ea8850a0303468c83030142a37c4bae579643ff88de887d5637007d08200a3ff88dd08816022601134089c076a440701d99400e05a6660b0ffe07ff91b880ff00790190b0ea6a369a3c5d0b4c44d33be50ffe07ff815e88d940e8e03a703a990ea80eae028501818171c85a11dbaad27c693434a3031e018a5215e323a08028ffe235d22058102e076a476d01dc40a1406061003816844f22a33f5974a2de97bf42e39156e050a030311aad0bac0bae0315031580ca00b9e02e881938193e46550c890ffe234f21e411e4c2d4e436f236fd0d8206c4072301c300e3805a126790ffe234621f550fb005a11a5181919191c8c761a4f818a50cb20654472321b05ef04ca959b34d6cc129e13d6171cad944306ad7883ff03ffc0e82076e03ca01d558b4e85a18ce5049e38b70d66435a21ad90cdc0671033a033ec0d040ce716d184ffd98bc17190ae01ed6153f050a16db04eb88cda85f844711df2438621c350d8806c606df81b4087dc77c91c2c9a1265350b8e47ff918f90bac0bae062b0315c69583aba0f42c297221543e1855b818180c8a8e3e471fa1c810e4286c106c301b100d8c06c006fd037fc0e32071806f381c700dc013ae055b112987ff83a3d852f169a08909e1212ed040145c723ffc8b4445b862f5214e00a720baf020402e7c0ba4074e45bd817111c2c8e17438621c350e1c86c106c301b100d8c0d8f06dd01ba01bfe0719072301b301b4c0718038f01b540e4006d0071d01bd4885645f30533b18390c0c06284323218a5198e46f61e6cc2970777b180910f404860239211690a2809de028a917d13c9c2adc111e931f421a2267c3ab208c7028b026580a283d9c4258826d80c6a1ed20c8b0ab7051f812200a3c06544447a30fc08688614189f040145c723ffc156e0b7b02e2238591c2e870c4386a801d0d820d86036201b18124e0495040782e981d1c8def038101c181c8c06cc0373036fc0da0057922e21170d0a540a3f024401951111e8434430a04d183032d4e877fb0a5c0ee4a9a34214116e910f6048602a505958232131f855b921183ff03ffc0f2807da03aab168d0914048922d3b16a50d8206ce070b0223d4ae617160d800e1e8b4b4587220ac3e189d7116210d5c1ffa2cd41ff81ffe057a227d116140f28075545bd817111c2c870c4386a4e780d8206c4036303bed0d800e1e039001b408b0e93ae022421220439886043c4f07fe214b87a085c723ffc8adc0e8e100389f58468285c545bf016d0885c8654436081c911c6c06c40388064892154335b4314218a517cc472e0802852045c722adc89fe8966214b82dec0b88a341470b2385d0e18870d43873134d09200927024a01254092c073003c281e48174c07724360836180d8806c606c7817e00c0a29a346d781ba01bbc0def06fd037fc0e0c0e46039401b300dcc06f106f701c141c9c07200368038e80dea1333041d02ad88a4285b4032a228fc14cec52442430231c136c088f478321e050868899f04ff826f809843d3e189f27564583831d8322d143c0ca88a3f0533b146527440464063b192e899821611115e0470063f028b9122c8cce42208188026942adc0c9a06300322a1611161e847002c8910ac8a06919b024426f2848b2299d20f6065c189f0b7b02e228d0589a686061dff040145c721ff81ffe05340537814e00a72053a05d7839bc0ec00f0e07d303ebc0fb487dc020402e7c0ba4074e626483cd90c0c44d302e2a17110b68048a02448663820c28a67436081b381c6c31734447a267c314c38590e18870d436081b100d8c0e460390038ea245c213d4d1c2598852e43e1621601f353be48e16470ba1c310e1a870e4360836180d8806c606c7836e80dc406e806ff839180e5006dc037301bc40e0a0718036a81c801c7406f5221583e790ae029a3441d1122d0bf0449102c2a1611115e0470063f018c0127c1061032a228fc14ce9e88498fa28b90c40061c0220b84fa217016d00ca88a3f223211228533cf24431443ff888808d174347234790cdc0ce6033a019b41abe06a113e0a2ce90a82040042e3311011a2e8d1e622f219b80ce8066d0677835980d7006a102a8ad2e10a780a7a02c5016240b9ab315020321051159e2f7a0a40850104ff81ec51ede8c77730b040042e32345d1a3c866e033a019b419de06a80356035980d420aef02a8a14f014f405cd4203311104eac931f4457810d410f4233d092c8f6f845b0231c0b1c8c6f1edf44370322a3339160e061c023921ea5118e19bc1edf0cc7063b8313d47868f6f42588265c337809b70f5310614245138a821410bc82df35d585c721ff81ffe44154315031581d0c077107fda3ab90cd805a2099301711142c441904879133883a21b010d820e3e0c8b07fe07ff9103911f408fb0396b09e83a0c1ff81ffe44044298819b00edc07c903f901d554e984cfe0ffc0fff21ff10ff50f92a7950e9905a251e507fe07ff90fa80e88075561f933558200a1b281b4e0856420b047282d4828582154a727470f21b041b4e275c66a907fe02d110f9927121dba5b6c1074050b04890226e44ce0ffc0fff077da3bdc1ddc0eef03bf109a03a2c1ff81ffe43d0077da1df80ef087454336015d1aa741ff81ffe43c703aaa3ab81d3c866c02ba018159aac1ff83c0a43c207fd90b3c7dfc19b024920a1614d1a41d1085007e04a6b07fe07ff03ffc0fec0fef43fc01fe41cf40e7b03b481da81e3e0f8703e201f500faa0fda07ed83a990ef8891e21cda14c420228e46439221b040d880da706c3841d00b48603e1ffc42d742bb02b9c0fbcc37242fc028580b48437f083a438b86d3a1b041c3c071907234366a1a190e050a5443850c07a43e2183c8871301e86c1070f4354a184a28fc533c1b010d848d8746c721b041b0c06c406c7838d81c7c071a039201c4a175c1690142c4340429510d4a1b441b040d880da706c384c1447350d6408c90d968602195211cc8da7436a21b550d820d86036201b001c8c06cc06cf87a2432a41005443886c10360036bcc8cc682521546a5620e886c043612361d1b1c86c106c301b101b1e0e36071f01c680e480712085542eb86f3a1b100daa603e171cc32c2184a28fc14ce99b143792379d0de88cc7036081b100d8c0e1e0cfea1c801c7410aa0c7d21788647414811ffc083a083a211100d8086c246c3a363985dc42f40360836180d880d8f03dd2369c0dca06f20717838d81c7c071a06e381c4813fe0a67617021304215442a4448701341191c89df08e542fa4360838780e320e46085501951301e86d546d721b101b1e071c039110bd43234369c0de408e644870a67832a30b9864741b010d825bf21bbc0e46027e231dc32a41b010d8206f24faf0646464730b980ca89a8f350b0b8e432c8317c189c85d8461b1ed2885501919191c9ed213af0c4e8290226fc0a20cd2a086448e6645485f8189110b49107456ee1ffc42ce03ef210a0addc2a58853405a4050b02adc267e9074442301b010d848d874362a36390d820d86036201b181b1e0d9703670369c0e100e2f071b01c980db006f8070701c680e480e07038904ad408c80472615030a91115e051402da815e46bc22cba1ffc0f664cefa645cc75cc5cd6528087a0244064b980229e6221548a16183f1e76829023ff81ffe046a050310a29091c048d1d4d10aa6d310ffe07ff81cb5123e39ee080287fe07ff03ffc84ec84090205023e811f6072d473da39fc0e828e8616b28bd005f04866c19aaa684836741ff81ffc0fff213321cb10e6007350737839d81cf4873e03a021d0809ca066c057734b582902323d0ffc0ffe07ff8fcb80fec0fee07f7a1fe00ff2076903b503c7c0f200f8703e201f500faa0fda07ed83a995e924016456f815d815ce07de47e3210887c8a365603f4a3358167c419f42fc0bc710bf405f906b32359d0d6886b5435b219b819be06710673019d019f60d170697834dc1a8e0d76068781a500d3406bc034101a401af60d2e06738b68c83d227f644df90828842c0f664d50b06f00a20092f03dd2273813aebb9f7d7b0ffe063381420806440bc20610299d0a3c07ac6105828e83dd4279dddfc323d1ffc052d02950da611c7c86c106eb837781c8c41f307b3214540ca88481032f04055384c864c45b3021980a9c06120acb0ffe027486a858378092f04e781ee909688c7b025009f787ff0130812fc41d64296814a80a2c05141b4c23d99313a8e3e4d50b06f018ec06c103dd265890ccadc420a408c8f47ff1070909d20c670284102f009cc0a67605b028bc0f5889be051d01ee976e884a1031c2198026b43ff81ecc9aa160de01ee9835b06b20800847442902323d6c248475028c8117064b0b64e4229018e10cc2040644370485828e3ebd829023ff80f5889be20d181ee90a0c3ebd451d989d82902d8490a3004a13335040147ff02adc80f840d507b32677d81b207a64ca6a29580a5a050603dd303a00f58c153436081b481b6e06e5037b01c101c4c0e36071f105e5188e10aa430081c4972ee8d8f02180363814fc040d440fbfdfa0ae2387d0e20871246c301b101b1e06d803920363831da0c4e430b018700ca8865503180321d0c6c416142ec85f7c2fc690be2fa10ab7053f01160324c8590161d0b8e60ab81761186c18ed189d05d90613831390c2c603a0d8006c806d7836e80dd00e1e0723042a8171c84811cbd063b481f4413f4319018c018fe05d8432a230d8cb1410010802852045c723ffc190e8636031e031d80bb0865442ec8195482248430022201035103e08cf1fe2824595b46101545b702c980a22041c42500cf2d259a39834203215080cda8cde43370337c0d08069e067b01a980900903e421c82ae82b4c1005820086c4038a104190c2c09ba4627212c5105c0e3b4a7384468bf1a61180cdc17d0434f05fa5cc1c37380e3809a74627224b80c2d03a6171c8e3f4390236180d880e27038e031390c2c0c36030e017610ca885d9031905f7c0caa18462fa10400423a29e104f1e19a64250866f15b46047502280345d259a046c4337022ecf19c1481137e279c53c7c08a8633814208168c0bc028f0299d0a2805152062a38f90d8206e2037403918098023420ca931ca5cc2a1805d2f4375d1bb486c10363038f80e2300b20de48de7436081b101c3c07208059051e1137409682902323d1ffc07ac44df09e3c6254408a03d321450812c86c10379038f814ceb1ca5cc2af438145e0c4703008e9790f74987f432a812841a2e864c4337030bd946438781c8c10aa1b4c21c810d880de70533a28fc0ca8985e030a186f82002d2dc484c4072421c021bc202aaecf144f810193f3a8498053d0227c95c41005086a40594868a1b011b1c86c106c7838f80e2500b20800847442e32909880560406544f810c809300a7a0fcea40f91a2e868c42a1019b819be05cd468f819d80d480611040f2159511feb51a0800852047ff03d9933bec04413fb226fc4f38a4261a5b854c90a20092f201581a31080c93db466f810c4113e8d661ffc194d428301ee90800852047ff0120410f4397a03d6226f80a3004a1096684ac43dcc402b080d0ddb437721b041b0c0e1e071f842a98e541719191e958f425102a181a2e85514337014f019de06a506b301ae01aee05cd420a230b817bc88bb08272198431cc3ff87ebe3f3207ff10041f98c7b491e1c10051ffc0a961fc80fe39166e07e9466b0c8a921548601070f2387d0e2087124360836180d880d8f06cb81b380da40db7037281bc80dec07040717838d81c7c0726036c01be01c1c071a06e381c901b1c3fbe426a040800802888f4999810350860081f1fefa1421fa7c11d10a408ffe07b32cbd00f4c994d42830190808b007ba58552120472f405b01fe28b68c08f08511024021a110d0c866e0338819b419dc5ba6080086804341219b80ce20675033831be8200a3ff809823f971fd28223d0890840d42180207c082c3fac07b3224f862e6997e0268a14b4ca6c319c730a85081d2f27b48189e8cb723493f9f5cc2a142074bc851502440a67824481220090c192e4320831d83da4189d56e310425fca210f1855c1005081a854805bfa5e082fc03359915414811ffc0ab70d65233580a1027d6129a8c8a921548601070f2387d0e2086c106c301b101c7c0700037f02ad87eeab2a51a5c0fd647e343ff87ed207e95a0a829dc7c8a0fc65f9d210051874043e11f08adb87ff0319c730abd0e1d2f21ee90a2a22e40533a14783d643ff80b323f331f9801f79167cfd3a7ea007ac44df08ba86adc07ba589a81e990a289f5e087c051e6ad90ffe055b81fa5682a0a771f2283f1919ac322a42fc042a91c3e871046c301b100e0006fe055b016207e6e07ac57860d448fcecbcf11874043e058f0adb87ff010880fbc8cd60302b22a83ff03ffc7dcc85aa02d6816b816bc0b5f076701da00f1a0f1e03e101f481f4e0fdf03f801fc90fe807f503a9219b015dc04e50f03a38591c2e870c4386a1b041b0c06c4036301b001bfe0e1e06d3037b80e0a0720071d0fc0508440fbb42d03ee8829022e390b423ee807dda42a80c5086295f7581fa1166e3e4503f12bcf00c340f5742ec226f8184e07a556702cd4978e4c72808b0335e0b0b13bf0820b3388200a2e390ffc0fff1f5f229bc0a70053a03ed210200e9c866c0577013940b423ec37da305bc02e2238590d820dff6bab1df2470b21c310e1a86c1036201b180e0c0d9603680215c08908b7b024305958302bec0828a818d1d7b41559694437de08f4fae20a0c9efe080285490597210685f7c1005171c87fe07ff8f23509200927024a01254092c075803ad01e141e1e078e03c903c980f28879607970203c0ba00ba607472bd100cd80aee1f3d220e80844321943c4a337919be069402d00fa3d669e3e9003028628830b3e8e8302be7d8290277c95b108e16421a81b041bbc0719043d821e8090c04880f6901e0509fc09be183d8f06893d0171120becda20b42052042c40d28c7ae80f175ef50f7b80f0089bf1f210f9507cd086c10ef92f98d0e1aa0aa47870e16071b01715189e8cb74f2706e80ef92385d0e1a8d86036301bb81c7406284627a17e0183e275e16758f7d1e8dc2adc0c2c3e41430aa1934196e05c5470b2385d0e1a86c106c301b180d9806d07c8905706d070ab714933df79ef487189f1a8f8910a543e394360838580b8a8cba7bc106e8038c8a49820f646d616f4061c061b817110f028e16470ba1c350d820d860363037780e3206cc0368038e82636f41e7c380654472321b040d940e360314af7d5abe414817c0c86c103690376c1c2c0e3602e2a18a50cb405f8022c8279859d607825efa0144065e888a713ff8219865decc42156e1df2470ba1c351b0c06c6036601b401c74062942fc0b3ac7be80781461d010d020f6223e0c0a215e484c278d16d18cc5d166e06050f1304c21ed3af7287bce13460dcc8d86070b9df28296814a80a2c3de04360839187bb81952156e0708070b016d82e2c2de8186e0cc702e229ba10e1a86c10363037bc0e040706071d015e40b2c862942ca24b450aaa465e0c4006141edba267c64e88e164386a1b040d8c070203830391820c206d002bc81951111e8cc7024305969ec021b041c8c06545953a1998198e0e174387236181b1e071e037a8299d0a100635190f3d9c430a0f6780f02bd80436081ba01c8c172b136f052044df3d91855b8313d1c6e8e3a46c301b180dcc07090386813454ada17160c283d84593a238590e1a86c10363039180da00e3a032a218a10bf0f5267b0086c107230f5fc32a4385993a42de80b888e164386a1c390d8206c606c7838e80dea3d4c0c51052042bd077c91c2c8e17438621c350e1c86c106c301b100d8c0d8f0374037781bde0706038c839180d9806e6037701c601c9c0d960368038e80dea3ced42fc0f4a109843d3003c0a26f87a7c0c4f430a019517a920a3f0533a1904cb1414810a54099f0cb12223d0c7c04350783214600942129533790520430b0188009a2852d0295014580ca88cc704fb83c190a3004a1194719bc9e95a18800c3804d1428b06548627a26dd0c285cae0a40878044df8f4304f288c4f51e181954183e275e149303c597a2c07814bde826dd0f048a5609e10c8f5e8703c193370bd02468ba30bc0cdcbc2e18f605060c8b061603100f3e109a82926061fa7b480ccc3d021cbb0f068290266e10a3004a1068ba19b81a4e04d8421a8bb7c447c1e051874061c078b219510c0a063003c4aebd94f3805150f05062943142307c0c2c052047ff0ce1863940f0643c12f2a079628a9602ce0f3700f0089bf648904004290217190c280654461b8187009020f1643c0a26f80a3004a11e5aaf2f409688936024d0cc250bd23cc119ca010195d8606705e4c219c4348422ec10de04f857d4b07b868ba1a390cdc0ce6033681a0019fe1aa820d719bc53c20345d2482b6b210ae0449576fa18500ca88c76061b84b44256ac5aa0a4086ae46af2357d0cdc0cdf06730347c1a4e0d2603470f2600f0089bf0288024bd918414810984061404bf019510c383bfa0f030c8e4323218c084cc423464741ff81ffe3c67422501d641d7c0761076781db01db4076e43b801dc40e88866c05770139466aa8605085523b191c3c8710421101b040d880e1603920f1a853663c6843b2216980ae032b60ecd0b371790076699672f4b83ff03ffc733e0e8703a303a5c0e9a0751075381d500eaa87560757019b07884883a021103a790ae8f146171c863106332ef682d00d268694610411aaea297c171cbb7546472d6fd0c780c760360817611c8c9d7e0a408fff1da9217e00b423b711dc983a790bf405f9178e235991ace86b4435aa1ad90cdc0cdf0338833980ce80cfb068b834bc1a6e0d76033c01a500d3406bc034101a401a5c0ce716d18ee7115be24d742b90da0c0ea0bbee03a4225f8138c3bf71b4c238f90e4086c1036201b341b5e0dd706ef039180e500de7038602dec170c85b4032a231d8147e0cce4cd8a18580c38333a03a4a3a59137c0518025084d68200211d11ffe0508028301d291d2c9aae42a6b65e829023ffc137e3be44284014180e948e964288024bd9a542e396d308e3e471fa1c810d820d86036201b341b5e0dd706ef038781c8c07280377039381bce3bae42748319c09cc3b051de3a18f018ec05d8432a23099d9c43ffc776607495ddda14a814740fff074b213a0094204f0449704b487ff866c50a2a0654432f0cce80c703b741d2d051e0cd8a14540ca8861c753d05204647a3ffc0e9489cf0288024bc0968b34a025003a59139c0c7b04fba275d145e0c5e432b052987ff8cd5569460a5f04e30da600e908750459bb352829022e391ffe057419aaad26813760a5f0270827180e9287485d5587cf80ea08e9642508edd50c7805d85a51832390c580c6603a521440125e08a7025a248a42764d288c91414810a3004a109ed0fff1d668cd5513760a5f0270827180e9287485db2a2cd85eeabc720a408fff074f2ed4c0ea0bac81a918d45c0e948e964323224bc0a3004a1045f018d80968929709f1059a6b410fff1d6381d290b420fff1d7aa2b7c0ae824d742b903a796d06075042840319c760a3b37485521804188e0e1e4360838f80e4c39855d2f21455d7b4c7291c7c8720436081b100d9a0daf06eb837781c8c072806f381c3073dc052047ff8195175388c7602d801204147e246b4533aea79143e0514030e01d210e92a42613c68b68c20b68866199d03a590a3004a10cde2345d0d18866e066f81a580d32068502730120111ae13d614ae052e0312831180c4831ca471f238fd0d820d8607230393875ec0654463b3a9e82da0cbb8200214811ffe05081a5aa1384138c074943a4290984f1a2da30f9f03a590a3004a10cde2345d0d18866e066f8347c0d2c0699033b01a141a4c04e6027aa11701176105b42032bb3c0a24089f024c07845103c8abf66410fff056f815d049aeb6561d3d06056a370fff02748eaa81d3c857407ff81680693410411aaea297c09c209c603a4a1d214f081532521301a314f1a0cdf03428eabc75561d42114e3310592c221999774d45db4c43ffc152c39e31cf2a15980ae0368303a821684696aba024240ba95872301ca0ea4438f90e4086c10362039180e181322170d246b5cbd0e9684fecba884318016d00a2c0614065da39391b0c0e176ca13a845d2b217640c02e9de74f2860108552188874bc0e1f4388236180d88072903921d489d32217640c640c271d0da18d818ec0654472321b041c4c0e360627218582fc6866e068b81a782fd2398319cdb3cb9d2f02dec74b2ba5b0360838585c342e390c780c765ded3a57743736b04f390e460cca865482c13a53852b028fc3112195208028fff1bf921b040dca0e36071f019190a5a3a2d43108e23c0b288596441b022d8090c3a3c03a4a9e103378846c56d30d1785c72e8c91b0c0e1f0723817616d028bee072b296c44dd42e390dd206f804dd22fb82a542e391ffe0c4e430b0e89c64b61d260a4089be028c012843378b3cb468ba24b80cdc04d14693812f826b414811ffe0c87471f238fd0d820d8607230389c0ca88a3f0ccaa65890c42061c03a4a26f8094233cb4f73024b873068bce42a1029d82a8c3ffc1d2c8c7b0283064890d88070c039201ca873da3386471f21b041bae0dde04e78e7b80ca88a3b023404fc82da36508855218881c3c86c1071f019150c60347f0ca90fff126baf62820021481191e8ffe07ff826ec09c209c603a4a1d21625427840288054c9125e2426068ba1a310d1aa78d03370337c0ce22da30677834381a3e0d270359034980d3839b219882114008a4105b56c82101966560b36046b81288086c04144294a1361090a8a86065f8b76820021481191e8ffe028c0128445d4852959e5a2cd808a408d71cbd210195f7884360cd7832f816ec12160ffc35f3456f815d43c0aa4cb05730935d15dc042207fd03fec1db60f2703e401f640ff40ff602d08335c6cac368307eb2e0750bf00b7b72eb050806338645820021719126c049a02e6a1ad965148674045d9065846b8bf0d128ee2fe127c269e0a0c27de171c87fe1ca5219340c6005b405c3238591c2e870c4360836180d8806c006d7836e80dd00def038301c640e0a0e4e03900e5350c780c7b1c11230ec1eeea26942f0014b80a540516028a82c3d6f4e0f4f43da22279c2d410050c8a8a56325f07fe1c8981ed10a100c670200a2e39725e863c063b031ec7044865442f0839191c8e87244360836180d880ddb036c0361c0dd804e80278214a8c92c2e390c8ab82c071f21c810d8206c406d7836e80dc406e806f781c180e320e4606f381951147e19624533a64b917be2226428a0233c090c04680260120a85c7213a40902246b5c3e8e224714885ce02ec82efc177c05e11c81a2958147e38070c8b07fe1c7c03ddd0a0c04680322a38f90d820daf06f781c18c974e2dd0c2c38bb432f0e3b50d8206c006d7837bc0e0c1924325d07fe0372838581c7c0b864322a16c00a5a38d046c301b081b8c38d7426a01284098238c14268822ec11ae0f4f5767996a8200a9e704fec89a7421801035103ee30a0db006f8070701c68325ca226445b013504f3827f644d3a10c07182894717e1b84e9c5f84b35bbe411d10a4084501bc30478832a230ed1c8e8d860e35388f1c56819511c8e8d86036c01be0325c88cf02a5389a866721ca91cae86c406c781be41b6c192e4467b89485c72e0890be20bdf1c4d22438147e0b2f432a2753870741005711e0b2f44678e25029c4195208028cce4394a36180d8410361c1c8e0f46c301b101c8e072a3b7505c643ff0138870588f4f4319054c964a8b822468ba1844179e96c2171c87fe031b018f018ec0c7b03208e0890ca88f7742ec82ef80bc20e464723a1c910e4ab7a30360836180d8806c6037281bc00de406d806dd81ba40e340d870372030ec70b284e2027038539b5807ad83ff0d8a870a4852a028f0269c6d361eb614ceb7a705172130426941481707038444337019d40d08181b080fa12300a2212020b8c8ffe07ff819e80d4a06b206b305f8d08720b7702e6a2f6856b410010a4085c6448b8117008d8b28a067da17350cdc04a4033692c1852b8297c09c00645471f21b040e320e46039408898edd42e390bb08608470f21b0471741ff86d2236e542d8017040b68371007bbadc940ffc04811baa81ed16f92862c031901608700c8a5f1bacada610cbc10501c7d04745c01011e108a0dfa6171c87fe034021a090cdc0671068b819c00d681f9d03d6a14786fc4863c063b031fda8c42e390e0c0e1e072301ca00b2885d8432a22f9c66741481091805111bee0195118ec0a3f0c92010050b2c8e0f436201b6495941719171c8e464723a1c910d820d860362038f81c1c07101b4c2176118fe0bcf02cb222d8651412f8661505c645c721ff86f2c065447232391d0e4886c106c301b101c7c06d806dd81ba40e3407101b4c2321d14be0a56031b018f00bb08c3b02ec8de9c0f5a99bc468ba19b81acc17e3461705cd843d02459137488cf0963047442902114011ae0452023c24b700d00868143370337c1a2e069a6a350b8e463b028fc190e8e3e4360836bc1bde0706072301ca03d109924048b22cbd10ecc46a0d00868143370337c1a2e069a04b7a25b9148c04ea09eb047442902ddc008f0901f43402251c0cdc0cfb068b811b1149e25be0800852047ff012300a22046c467da19f919fe866e066f833980cda06a5035901a140d40040645bb81201150c0551455d85688647a1ff809c404e06d69040142840c72918ce0e3e471fa1c810d820d860362036bc1bae0e4603770379c09d00654432f028fc6e7e0a6744439ec7823a21481191e87fe050f814501e9e89bf0cdc2345d0d18866e066f81a001af4068506930b68c08f0864c44330cc910c24089e0265224b8279417e45e388d6646b3a1ad10d6a86b643370337c0ce20ce6033a033ec0d08069a035e01a081af60d2e06738b68db7d42e390a0c3386463d838f90d820daf06dd037780e0c0e4603940195108d00a3a0f3ba2459165e89fb443b021e817ce12c20800847442902323d6cea9aae471f21b041c8c06544240819786c2404784326218e009cc0a2716d281019113e826a6dc08720436201c31b28414184fd41ff86394338603da23ddd6cea3698452f829580a5a369c1b5e0321d0c780c76032a2d941171c8e16470ba1b041b0c0daf037101ba01c3c071903828d9550bb08c3b04430111016f6091642c936ae83180195116f40b86470b21b046caa88864b1707ad47a7ac4a86622c952125e04a16797040145c721ff80b0c8584444f02f1861568cbb44170393d137406c603d6a13041b9e04a104d3369a9b290e46825083d3d125ecf2e171c86464647218f018ec063003192ef6836021b091b0e8d8e4360836180d880d8f070b038f81c1c0729039201c49b4142cdd95b4d941171c85c102da0195118ec0a3f06672321d0c64058202ec22f9c2ca4100108e887fe02fd0bc711acc8d67435a21ad90cdc0cdf0338819d019f6067803410339c355c8b3702a683f59639407b45b09211d408b83258422904b70080c886e08290b36655705881b27a1b010d820e1605bd8b869b1f35ff84f7213e109cc845225b904744290233790ce08cdf03388343c0d042da3023c2146408b81216080287fe024082dec170c8e16438621c350d8206c40363036bc0e4006d019c30c7281eee87b45b09071110800847442180d8591a2e868c4347219b819be0ce6033681a000cec0cff16d1811e108a0046c4c0d822ec20341ff8337807ad428f19268200211d15e38854e06b321ad10d6c866e0338819d00cea06820673811e108a0328a445d810190862cbaa0ffc0481127322dec63e4af1c45c32bbd00e1887b4436201c818e54335c171c87fe1a818d7506b9c85991af3218a818ac0ffb43f021395aacc1ff86bb40fbf47df01395a5ac2e390be005d8513482ef80ca88cc7189f07fe1aeb23fd90c0ad6a26b5ed42210f62b6a0ffc07910793a1e540f1084e56a9d0b8e43ff0d69d107435c44315031581ff687e04272b55782d081ff86b7835a81a840fbf85c721be81c7cd62a0ffc35b607dfa3ef809ca1e19215507fe1ad583fd9ad7c1481146c08ba021c04859a4d02e3917fe0c070bb104e50f0c8c101aaec1395abac1ff86ae285f81ac2213941f7e85a06a1104005a0a8bddc6966359702032229814f604985ec105c6422f01289abfc2e391c2c870c436081b100d800e1e06fb81c80277e055842aca32390c8c85e402fa85d883ff0d5e81f7e8b4f6a11065a0b6d2e2d425a22edd756c1b381c2c4152171cb5754315031586ab21f8266aa8fbe58202d5949dfcd51d09ca35696aa1278413c7af3083790299d0a28c5ce6ab8356509df8c101aaf41b011b1c86c106c7838d80e2410796abb35480820b35585c7218a818ac3553421201814169e0c87485c87208200a1814169e60b60fc00fbe696b33554820a1c491b1e0d8e09df81680f0cc1ff81ff40ffb076d81f200fb207f103fd03fd81f7e8b8e43ff02d3c6a108bff0603817611c3c8710438921b040d880d8f070b01c901b1c2fc609df83f593c32b41504dd813806a22896f425107ad85c72d45c191c86464318018c818ee0c7a5ded3517639504f84523096f903285d8871f21c810d8206c403862fa28240b26d83ff026ec09c404e0025c225bd1e9e87ad44a330528ef9238590d8206c009dfb32f83ff02a58084434be44dd8297c09c404e0027283fe81ff60edb079381f200fb207f103fd03fd81e9e87ad5a750bd290bf02f1c42d0b40783ff01664166e0fd64ef9238590e1886c10362039180e4034da42fc01919191c8c763aaf242613c68cf7808008474429021019513e0a7a0219012603f3a8d174346219b819be0696034c819d8103c88d7044f8114808f0a4f64273028d8094213d60ffc34b943c883c9d0f2ad2d66968d2660ae0a9ee0a4089bf518b05a1693905a16963066d57ac326d9a500d271171c8c56062b82dec0b888e16436081c180b2c92d14487012192c341c810d88070c3be51079471d21b180e1a77ca66aa90aa56da8e1e83ff03fe81ff60edb03e401f640fe207fa07fb0168468d885f817a522cdc1fac9df2470b2385d0d820d86036001c080e0c0e1e072303939a3ec2de81476333a0802840d4200a2e3916f6087604678b6214b0c882f0295028fc3a98865442f8016d044d2176268a0b469685704315a4507fe059b83f593be48e16438621c350d8206c4036301b000e0c0e1e038a839180e4006d019c30c7281eee87b45a290ce119de41268126c4b72080087fe1a142d0ad166e0fd64ef9238590e1886c1036201b000e40338618e503ddd0f68849a19f20669c080cb3940336a19c10cdc0671067d8345c0d0419bc16d181eb508d888b605bd821e80a3c4c7e5e94b4075e392da3662f07fe1a128d04c7eb41481166e3415025a225b9149e2f1c46b321ad10d6c866e0338819d019f606820673b317868bab69998f41ff867ee3407178e025b91a2e868e4337033980cda0680067fb3fd83ff035990d6886b64337019c40ce80cfb03410339c3be49aae038623ddd0d880720670d07fe0ef921c310d88072018e50ce180f688f7759f58cf2d0a9ccf760800845219f2025b91a2e866e0336b3df82002bc710d6c8674067381019103e4bde0800847459e5abc711acc86b4435b2ca290cdc0671033a022ec08b8067503410339c080c92ce08f10400423a225b91a2e868e4337033980cda0680067f8b68c64b0846c423a822ec967c1ff8094004a404a3812840f5ab3b019d701f95530885bc021f25d9829e029e896e410050b8c8b8e59c8840f90a80339419cda19b81acc05cd42ec810350bb08877031e0b62117de841662d50520467d8345c1a5e04b84527814919c9c12057e1c11b109e8275a080285fa178e24b711acc84520337010350cea0877168c881e8283031ec3234100108028520434f234f90d4086a143370337c19cc0674033681a000d2c0d66034c033fc1a3c2da3178e012e112dc852419b5a1148b28c275908d884f4139d062957dc062882b8015042a8429dc57f416883a2c3ffc115e074a4240b25485c722adc178c29fa0b682eed0830a12280d821cc614cf05a16673090f11cd06c1313d06b4575a219c594ac38d91c7486c1036301c357d1410011acc86b4435b219b80ce20674068b81a480d200ce7025a21284128e097f175e040682341ee18247329c870b21c310e1a86c1036201b181c3c0df7071d2fbe8ef921c310d880df75fe705204647a28dc146c064c44bf818484c74219816cc12020a40851913dd052042890480868ba1a390cdc0ce6033681a0019fe08df4228b2618200217190cda0d6659c506120c9905204a99224bc0a200d174a37868c89da046c82e321ff80b9a9c2817ed32e2179d0bc811c8c8e474360836180dec0e36037c03838266612b505872b5e90c640c7f3113052044df854c9125e051025af2cfb64b1052056d18c9610a22bb820934207a156e06294314232dc654e85b659370e4685c721d995e742f2047232391d0e4886c106c301b101c6c0e0e0388018a565a005d842f1014f858742a380c78b5ea0a40842202b80caac656c0766595d83aed657a2eb4178e0591c41e89eea448b81a813944237a08b808bb63e50506063d8801c324498195e410a771957a17e40bf42f1c4d6222a1978cc591c41e88aa74e7f326497ce8ca940a822f1c154d05c5483785c4834f21a810cdc0ce6033681a0019fe2da364b33292080129b30ef921c350d8c0e3a0314aca0c31441a09916c2adc09129bca5e3885fa035b2bcb8d624345d0cdc0d1f06939a4f86b321ad10cdc0671067d81a085b4611b21c2cb2804360b218870b2385d0e1886c106c301b101c3c0719072301c600e4013fc611f0ab702e2a1711196e05b64830a1b04384411d10cda86704337019c419f6068216d18827423c410010a40891764bb0400423a2b68c08f088df548e2cfd830e030d977b4be7c200411d15b460478422e046c823a21481125e05100a9925ef51a2e868c521309e340cdc0cdf023c2347c1a4c08663c23092f02880c8e45b5886804683219b819cc0d17034901a45918433ed0cfc8cff43370337c19cc0d1f069301a38131c84b44250897f823a2bddc5f20bc660ffc0ffe07ff81fd81fdc0fef43fc039e81cf6076903b503c7c1f0e07d407ed03a99091ac85a5b6410021c3c0e4663c50ffe19088b6503cf43ff8606c1f7a08028ffe04b30c4bd103e3167441d021180848041504178c20c105c041603be21f7963c0058807ff0120463f20fc658f9216658fc42dfd7aa415980ae00ffe18f922cdc63a61fa648d6af1c46b32359d0d6886b6575a219b819be0671033a033ec19f40682067386ab8231418a55f6a18a2156e0e3e471fa1c810d820d860362038781c8c06cc06cf81c705fec223e1ffc317e576a0223d086031bd0314ac7201ecc850806338c8e82002bf0c32fcaf1c46b321ad90cdc0674033a8339c3036101a171c8e36471ba1b041b0c06e2037401c181c3c0715038c839181b4c06e603828389c632e31a905f786550643c2e3918ec063c032a217610c600614028b0617914ac050813be226e808b00590026082c390bcc1346171c8ffe030b0bed462d49ed2466382f980ca885d842ec861310a100f664c072bc711acc86b4435b219b80ce20674033a81a0819ce5bfe156e317343608c5d11c6e8e3b46c30363c0d9806d14de531700c510ab706cb81b3937941c181c3c0719072304ff03da40b2f4643a1994eabc14811ffc305b0240821d8626c07a65838811211f8c89bf1767818a50c5086ce46cf2367d183e06160360836180d880e1e038c839180e300720189104ff04ebc07ac4f690c4e108d4314242110c1cc3ef43ff860f407de42b80c43861cab116424c029e85a76b4821ffc15bb0ef9087b5ec9040052130b3ec59d6040656d1910b8200ac4803d8c18a2171c85f50a950d7a46bda19b80ce20d17033801ad05e387e760a408ffe623d04014f63311984ff028186106133f0ef90be70a95062958540c435827410011ffc07de42b80ac7161caaf1c4437906482cc8c8787ff02adc61d8077c483a21b010d848d874362a36395f1e06c106c301b100d8c0d8f06cb81b381c1c071a03920381c0e24046409fe0bed43da404340447a1224165e8598459f857982350c2a46172887a024481220090cc32a08e88ffe107a2bc711acc8d67435a219b819be0671067d81a500d041aa1183d8b68c08f08f6643dd2b3b411be88fe023f0bb5c18f60644463387e98200a10354ef886c24362a1b041b0c06c60365038380e340e07042ba7b48165e859842cf0579855b8c2ad277e86c046c3a36390d8206c406c78365c0d9c072403890bfd0447cbb90200c3ff983ecc288200c1005171c8be718272c2246142af8f081b308d42aa04efd0d8086c246c3a36390d820d8603620363c1c5e0e3e038d01c900e2413fc17da87b484ebc321e0a948def436081b2842bc10a020e886c257c7836180df0152a0a408ffe04ff028180ef8a53520e90599059b93a3894c85209838818a1609c8a8f17f5221d80b3cc1ca168cc17a60d011221c6c8e37471da1b041b0c0d8f036001b300da2711e171c8ab706cf2367d1b0c06c406f7037dc155e8bc614ff040157f88bfa8206cbb5008909ebd0314a18a110ecc13a0a40892f028804ec82002171909320498210b0401455b810350d808d8746c721b040d880d8f06cb81b380e48071217fa044987ff03fb920f2891f071d238ed0d8c0d8f038681b4567842e391ffc0fff06070c0990baa060d076d03fb90ea89079448f810a41c6c86c103601df187ff03ffc600a2ffd475f81e180f88874c448f810a408028ab702d00bfc4081a8a8f02ac237d91bee86fc46c301b101b1e06cc06cf81c700dc204494224218a50868841904cf04bc87ff03ffc1e3c0fdb43a92247c08522fb43c0f0ffe07ff8bf9c0ed407900753212356ca418a50c50afb508690558495e84018360236390d820d8f037d038d80e24befa10ec0a8f098384488200a2e391ffe2fd94493812501d1c891f0214812f11b7e86c406cf81c31678411e4091c0ab717e3abea10d808d87436081b100e100e16071b01c900c52afc602d001715196e16da5f68befe0b4a05c5499f05c48200211d108a00452203305a03be5062949fd06288200219b40d321264080d05c542e2232dd75d44a745c7438590e18870d436081b100d8c0e1e06fb838e80c52ace10c5110ab1a6d04014427040d8337019c419f606825b5905a502e2a4a282e2423795e607d3208008d66435a21ad95d68866e0338819d008bc0cfb03410339c5e60101a116e11e20d808d8746c721b040d880d8f071b2dad8697a1a610cdc0cdf0340019f975ec100510bc085f111f0c7a0bb10e36438e21b040d880e4603900827832a414810a24bb620a408d66435a21ad95ed2866e0338819d009180cfb03410339d79a411d10d68aeb44338822e8921479d05eac112253663a7e12cc912a0864081e433aa19d90cdc0cdf0340019f9798419b819f69e1e0d9c86c15e0904014417897654b9a25e00360838d891f41a093da815e253661d920902a55e0ffc0ffe07ff83fbd09ca3a9a0ffc0fff03ca2139474741ff81ffe072d42728741821f234989d71042838221c150d820d8607230385d790410015e60110c080d13ae24cd0474567e2cee833a029e8832c14f014ee1c2c576f22bbc0cdc2eb7467d81ab522188cdf0340ada3859d817150b8885b4264505c642fc817e82e6c10011acc86b4435b219b80ce20674067d81a0819ce2da359fd0e1656b5870c97852f0386bd064c8200235995d68866e041301a782a94387977bc35991ace86b643370337c0ce80d17034f034ec19ce144702a324108723123e832a28dc02ec435990d68866e0338833ec0d042da35b1905a6063388d050b8a8c8e42da038f90d82418609cc13d6081a8857534906c08ffeada782d90480855b843482e321aa00d580d6602e6a2bbd75bc21980a40848c0228aecb85c721b390da286c106c7aec68200211d108640866203305b2046fa12010cfc8cdf0d0b0e1e0723038ec94fc349d0d28866e066f833ec0d022da311bf0498021904c68332908083542bac8354c17190bd205ea0b190d66435a219b80ce20cfb03410b68c46f411d10b8c8c8f43ff03ff81ffe2e8a457b02bec0af8046e467da19f919fc866e066f819c40d0006a20356035981af406a406a7811e10b9a85e902f5016350b7005b902b8815680c988cae0ac30400429021719191e87fe07ff03ffc5c9408de423729e1c0a500a4702928293c5b4688a7045302bdc15f406804340a1a091a0c8d0743370337c0ce20ce6033a01a201a2e0d4706a701ae41afc0678067b01a500d5a0670035a035180d7c040642e6a15140bd205e805eb0163508288bfa425a212715c96064c45b7815c40ab4043a42b0a261c26b4184832c4100108e885c64647a33ed0cfc866e066f819b419de06800356035981af40d57023c217350bd20bd602f501635090805b9020a01931080c85b10453029ec2c0c100108e885c64647ab7a10bd22e0d467da19f90cdc0cdf033681a001a1c06ac06b3035e81aae2da3023c21735176c05da057f2b6840b6204064326219880cc2048542088b168200214810b8c8c8f43ff0237908dc8a4f16d1a22980d00868143412341d0cdc0cdf0338819d01a2e0d56035c81ab40ce006b4035f010190b9a8bb605db8176815fc85b1032621984162c85fc441384b48200214810b8c87fe16e60237908dc8a4f16d1a22980d0086814341219b819be0671068b81ae40d5a0670035a01631080c85ea041381735176e04b40bf9047442e32323d19f6867e43370337c0d0006ac06b3035e81aae047842c622c5d0bd405b902e6a1931176c05da02d88afe836021b0416f60e160b89083f041d8406850b2dae8427925782d4939a83922629823a2b68c11be88de42280117023c449056d1c22ec128e27be08e8a8b80a4108a602c02355d19be067e167e011d10a4088a6046fa1601122e1ca31aad050a16b6894d4275c4fe60800866d03400101908e8a91c046fa114023c411210d9c86d0436081b181c8c070d08089df282a0822f8162c85b849110520426f1e0087ff0b5283b5418a51c6c871c471da1b040d880d8f0360036fc0da213ae21f70e36438e21b040d8806c0070f036fc275c446a0ffc0fff0396a2bb83a0c3ff81ffe0e7b03b501e400faa0ea643d621ee90954051c04fda37791bbe86c106c301b780d8413ae12f5040145c72249c092825de0802844e03b322cec597414811ffc0676069301a900d62081e4f08a1595114c0a2616cf0400429021719191e8512169501329099284de0306025fd1a3e86904337019c419f606705a4704004349234990cdc0cdf0336819f859f8101a113e244859f90474568aa11e119be0680469f019b968c410c0447c351c0aa08ace158d0400423a2323d19bc0681069301a90080c898f453d014340aca8b5608f1097e09b3052046b321ad10cdc0671067d81a0811be891720b708df4453040693cc85208200217190d0086824337019c41a2e0670035a025bd36d0b38a089085a020a7278708f1050802830f5e82002171919f68cff4337033980cda0d66034727c6883e05cd82d013fa854b0b35c59a28ece03c681f080fa40fdf03fa2a6d850b81d780f0807be07c703e5d536c100108e885c655a5a159859608404020282258112e0ed6076b83b7808dc8cfb467fa19b819cc0d66034701a8012de95320db401d710b9a84a402f703ae90aa48a07053b8a6a43b2c10010b8cac4e429a814d814dc05cc07bd01f440fac0fae07db0201c0b920552434f234f91a7e86a04350a19b819be06710673019d00d00068a068f8349c0d740d7a069301a900d380cff068f025bd0970953203d82b205130c098704bfa1591337805b058a10474429021ff858e42c5a44330131008f089171632823790c300482022e0241962dc11d10a408c8f4309013140c98ac65023c2123011be845107cfa14214d4c11d10a408c8f448b828dc11bc8529422e01208197e09af095304744290213210ac885250289016c011bc8478422e03db9140e9e460800847442e32ae6858548491049303c1c0f18080602e5012e11a2e868c4347234790cdc0cdf0673019d00d000d3a0693033fc0d422c2d023c29e1c0a8c0aa642a921578157c263e0a408866028904c6823a21719191eabba160d0b05d08640498025c21a3119be0d2604c7a13190c14050c54db0c8f464b81fb9536c100108e88c8f55fa214300f8a047604778a314512aabfe02a9214f014ee055e055f0af0d54f2066e04b7a19b40d000d660203212948264afec12de9b68576b0d174346219b819be241b469301844836c10010b8c8c8f5536a18240c1405c815f2aaed412de8d174337019b40d002b64080d040055e1a19b80cda068002032af4519fe8ce6034701a8012de953202a92251c1ece8a7707bb2281c53521faa0800847442902a47008f08866028901230099088de46932104819be068c12df0cf7067d81a480d3c0aa642a922af814ee2aff0991047442e32323d0a1a060c54db0400423a214810b8c8c8f42f70209c513e040642e6a41180cda8cde4338218280c18066e066f819c419f60692069d81a080a8ca787023c2219945ac1719191e8fff05cb819240c9407fc03ab2ad685712866e068b854c80f6a850810038168553d410010cda068002032ad9056e0096f4a990563c0940094703daa1eb90f788a07061d010f80a3809ba437421b040de40e2f071b08f0c533c1a391a3c8ce6033a033fc0d421aae02a921ef114ee050614d48fd78200211d10a4088260413825bd0d1c8ce6067f8a471596429e809302416025c23f5d1a2e868e4337033980cda0680067f86ab80f788506535305c64647aac71172c0b970324819281dbc07fc03f3215c0567892a44f62a4b6034f4100108e88520559502a990d3c86a04350a19b819cc0674033681a0019fe0d1e145d8406823c2123046f41001150c04064336a19b81a2e069e0a9902a9d0f6a8a77028403f5d16f68d06080085c655488abc855f48d17434621a391a3c866e066f833980ce8066d033e0349819fe06a1157da15c04f828aa7495201244124c0a77157f826390ac0131a0a40852502880144953741e29551c10010b8c896f425c254c836d00492024c2ad08200211d10a4085c6429a814d814dc0f7a03e881f390aa48570034f234f90d40866e066f833980d0006a50352033fc55ac04784433012300ac488ff11bf047442902245c11bc8482048385698200214810b8c8c8f5551a15c04fa29eb7030503058182e060c064b01920555688270203219b50ce0866e0338833dc19f60692034f01ac00d040aa7453b8aac110cc28b720a5052047ff0aa810990851216cf0400455321a790cdc066d035281019082015aa0f800fc703f0a815820021719191e85ee041381019513e066d42e6a19b80c140c1707e3a351c0ae02b1e0800847442e321010080a0896044b83b581d8e846e42b8033ed19fe866e0673035980d1c06a004b7a6da0154c85ee0b9b0541154d05be0b890520434621a3919be0ce6033e0349819fe04c8429281440115c237e0800a88914628a78053788402053d010840864049802a9212e10a800d17434621a390cdc0cdf067301a001a4e0d3a0351035e81afe0676035201ac41ade0cff040f22278549605a1544d07fe120b0227c08a42a3b42d501e381f0c0fa607ef01fc50fc287b247e7a16f00a108d0608e8852042e32323d0ab429ec023c21519122e05ee05eb82f6811bc848204838241809b012d7429302898198c19320802852042e323ffc156e28d214e00a0550ab429ec02a3216f00bdc0bd702e2238591c2e870c4386a1b041b0c06c4036301b001bf40dff070f039180d9806d50368038e853ee840c078f03c981d1c8772455b0285815b4a756421a810f808cc0781494c0f0687ff8a7d152141d3a0ffc28f454f703bdc1df428ee1df70465050b0472823a21719191e8ffe05438a2d00b9a861102ef2159111fe0caf16cf04004290235991ace86b4544fa19b819be0671040f820f819f60d17034901a680d20096f4ac78209c0824097f02a922a9914ee055e055f013210a4a08de14be8a7005236a0560ffc0fff03c703e99436c1ff8535085aa03c703e181f4c0fde03f8a1f850b4205bc02e2238590e1a86c10363038781c8c0e3a51dd05be46832991144a8a66d1074286e534512d122670fff03b903bbc0e8a8eaf03bca16854c941719154e8aa6429e01735483685ee03370345c4b7ca610821ca5f91074042202d08a34850dc0ef703b903bbc1d5e9e6a25d684b5431712dc870b21c350d8206c6036001b408214a5ed40ac16a40b4c1dea0800a8ed468ba1a390cdc0ce6033681a000d320cff02032207c0b420400423a214810b8ca91b423509f4c5238047842460237911be88b604130227808a2045002a9229d80a7805cd45e78a4994ab49b8d27841005171c85bc02e2238591c2e870c4386a1c390d820d86036201b181b1e06c00383038781c8c070506cb01b401c7406f514950a4b452748538029d0595949b8a49c085893c208028b8e43ff011381db4076e43b322c390bb08bbf247d0f5f49b1a281c3db416b416bc05850fd126e320850fff0747216f00b888e174386a36180d8c06cc0368290a89dd052087ff816f00b888e16470ba1c350d820d86036301b001bfe0706036601b40520e28f4474722adc0868087b111f0401429022e391ffe0538029c814e80e9c8eef456d216510b2aa8cb421f018d8116c094703d4a146027c4100551a810360ffc0fff03f924e243a9442a891f4100108e8852042e326da012de85cd44a3017b8094a0552420321578157c066d4338219b80ce20692034101a4012fe04c842890120423c43ffc50b61d120ffc0fff03c303df80f92874c49c48eee8200a2e390a70053a07b7a11982cac10010b8c869e4350a19b80ce8066d06b303478358c9f1a12de8412046f2245d45b422b89ee4123023c414482644171908420432024c0154909708a87068ba1a310b9a866e066f818440d4406760352035bc0bbc855a040f215f82b2410011acc86b64337019d01a2e0ce70d6301019093012e2080085c6421102a9d154c853c120da19b81a2e096f42f70209cf4541ff81ffe27d1441d0108808421ac64336a19c10cdc0671068b81a480d20287242d103bdc1ddc0efa077da1d150ee40eef50b1286f14352a1b83b943bbd142c7bde0fe2875149c48ef687ff8a19c48b890460ffc285b143121fc927123bde0ffc285e03e4856ec77dc4e241ddc0efa50b107fe03b724e24757c16842712285410039df28290214180a10077643baa24bc0a2004b5425084b7112fe0611131d0400423a214810b8c87fe07ff03ffc4ff8281507a381e000e6807a643a423d3d0f5007a4448f813940cd805700b2389f050d3c86a04350a19b819cc0674034001a280d4a0d66067f834783f3a279d4d57091ad122e08de446fa22dc120e048202032103812dc84a942f7017b056b414810ffc0ffe07ff826fc4fa2073a03b203c581f3c0fce03f101f041f8c87e4074fa1f95123e04e5033609fc10a5a9f6e08640498096b84b8829023ff84fec89bf13e88935c7e341ff81ffc0fff03d321d2115dc3d3e4fdc07344f7d052043ff03ff81ffe09bf13e881ce81e2c0f9e07e701f880f820fc643f203a7d0fcaa7d253e989f643dc412044efa8d220a0c27d6051d0a6783792379d40081bd245c666e24f2a1de6080085c642b80591c4f82869e4350a19b80ce80d66068f06da012de84b842e6a126083e41001280a4a9618f666c60ffc0ffe07ff83d1c0f0007a643a423d3d0f5007a447a7015c02c8e279d4f7521a790d4086a14337033980ce8068006b3033fc1a3c1aae0fce83d190f448506063d816840a3866c64f2a3b9e2f7a86113057048149e1048c221b1074436021221137416889c4c41e4171c8ab72111200702d085c58341265580d0086824337019c41a2e06b43f3b0520448b822e846f433ed19fe866e0673019b41acc068e3f3b26e34e870401436004ef52c5c2e390b5205c4470b2385d0e18870d4360836180d8806c6070f01c641c8c07180390064891c7410aa064729d780c4c9ed245f3030dc0bb08c5f0ca90b8e455b90a783ff03ffc4ea6075403aaa2ded393c1711222e11ca4e5c100620e8a7154360212280d820e1602d485c483ff03ffc2022866c039221d551df686c406c39074937fa9cbd0a3c048a051d09cf14e6441d208028fff074fa1d251d2c8570137383a3d084a040d42d101b012522171216f69cb6084a10360802925d436081b001b5e04644dd305a94681040047ff82adc0d940da7037901c2008e48a67444f032e810ac85b6440f822bc080c97eb0e9507fe055b841d10d8086c246c3a1b041b0c06c406cb81b380de40e36092ea1b600e48048904878223d08689e30483c8ff683ff03ffc1df40efb43a2a1de50ae0253509d703b994dda26f10f9f0776821a088f937381dd110f40b7b4b21051e051d01dd14dce1dda277a245a156e8d720a4089be025087b98f74c1ff81ffe046a12b5899f04ce689fe052f829584d4007e4074fa1f954d4a0b7b0200a96194d7888470417010584b168f37448b21b040db086da471b036180d8c0e1f0723837580a0c07b8517201ea913748c8627f9264f0200a2adc0d940d97036701b940de00e360447a10d1081a885746c3a363909740a0e03620363c0c508629439201c48b05421e80f54a4a35175014183dc41ff81ffe05be134d23fd94cb21d520ffc0fff134a221ec0eaaa45a4895269113432586836086ca8200a2adc082c082f048b21b610db48d860363037ec0e02486e08028ab70206a1b091b0e8d86036201b600e0006fe4b6507fe07ff840450cd80ff603aaa1f950b7c087b4b9b25bd45bd814811ffe265e452b8433509ca04e10272028181d3e8749517503a594cc426474b5d0401420a810b148ae1b2a1ffe2622132c21d510fc8887b4c0b040153292105532a4273c4fb42adc46ba4bd61ffe264e12c80e9f8360a58b829023ffc4c5826400747a28184c8a86c10365042d87ff896b848ba0e965172074992c3298ec170e8e164360a5d9855b896d8156e0d97036701bc81c6c088f4533a10d1133e0cba12e68313d186e1952488c05c453140b878389123e855b897650d8206f2038407894533c14811ffe0488028f028fc14742605130303a7d1d2c8749428008ba81d1ea44605c3a97650d8206ca071b010054b9a042a432a220bc196e25e00859062992faa60492eb87e492f801ee10f54a2ea079ba4eb94b7e06c046c3a1b040d880e16071b01c9025da2e1e0a408500050303cbd4a6a4eba0802a5cd032a297650d8206ca070b038d81c7c0b87465b818a54b7e085744178489d156e0e1f4388236180d880700037f121b8200a2add2e842e390c1c0c1e083ca15b91c6c86c11bff06c006fd037fd2e141005156e0e47439221c951b0c06c4036301c001b0e0dfe0206a2ad8105e2b6a275c9024216507fe07ff83fd80eaa87e542df021ed2d6c1b041b5e0dfa06ff88bcc48b41b186eb419b81acc17361b5e748e0a4087fe12d2a295c219a84e0050308ba43d6c1481171c87fe055b896041eee850012c821478147e07ad517501e81275c86c246c3a36180d880700038d01bf9188c96190b4c232d0447a95e0080286c006d781035082c245a080285c4498fa3859082c48761474257b42d3017111c2c86c14aeb232d0447a95d50d820e1612b98b878360036bd1a6c2adc1b2e06f20384010d114ce85160b6d0720191d0474429021ff81ffe056602b80591c48d610cd0f1221a790d40866e067301a0019fe04784ffe812304a6089fe02810335c4a720ff603aaa1e810f688f77442384eb9147406c046c3a8cd40d8206c4036701bc80e100e1603920223d14ce8489028a81711170e865442d3107e9298a94d4275c0f3f3e7f06c04360838d820f24eb21ffe948a08008fff046f2237d116c045002288227c080c881f066b894714a40251703aa07cf874b494780a0c3cbe0a080a0e1ebd07fe07ff81d550f40850a03ff0944c1e7e1f3f0f4113ae436021b091b0e86c546c721b041b0c06c403630363c0de40e36071f01be01c1c071a03920381c0e2424f6483c84ad4216406284314a4ff03da411c03a9907fe03da23ddd1fac8c7b06339d5683ff03ffc156e24e647fb232780ea8866c057701394f35c911113fc0a5f029882958498ea4cb126ba936d48d6050a499f07fe122e22bb8142c3bee0ffc0fff126901d550ae43a7e0ffc0aee057307e583ff03ffc1d1e8aee0f4107fe07ff81fc515dc1d4616f60fff1232092bd0ea287e142b8014180a140a1603dca3ce91dec84220b2387ba90d4285a1033a04b44263e8d1e043d066f07ab4927d4944246a428501ff849361e820cda86724337033981aac06aa3365050a1e6f0fff1235891f474fc1ff8142c245c477da16840b8892d10f0c84c7d1c2c870d4855021d810f406c10363037bc0e040706038c838e8256a1ecf0c5104744290219b50ce0866e0338833ec0d040478424601140236c1ff848d607e5428301ee145d407aa443d011210d9c86d143608363c1c3c0e46071d842a827f818a20ae083d21ffe0e9f42b8014281d1ea0f448b907fe07ff8912c0ea2075552252916922e42add22743ffc142c1d161ffe245602830e968360926087ff82adc45d4074942d0817111c2c86c106fd037fc156c8d2a10f68bee1ffe050a1d1f081e495b867e870b28eec386c1ff81ffe22b011a401d440eaa8e9f4336016f80ae42433429023ffc3dee074542800907474b43ffc48268a570866a13840e92a41c436081b001b5e1ef703a2a8ba91a7417190cda8ce74337019d01a2e06b60a2386da02e6c1684f9e4385919f410010b8c866d06b304b74203422980864049825210fff120607bdc3a2c1001358c0406453d05528200a3ffc156e23e0424401478147e0a3a03a4a3a5945d40e8f51f821b041b740dfa06ff83878156c056e4859048d515b4861a038e21b101b7e223612f50401455b838d8246a8e1f438821c491b0c06c406c781c000dfc0d8e055b02b690a90103608028fff11d1a8efc1d1e842211ac21b040de40e2f071b0299d0a2a051411e1a30e8186e0749432a28b901c8e8724474b236180d8806d806c38103510fc8b72171c86284627a2ef8f3748ed814ce86f2437a21b040d8c0e1e0723038e8930c14540a2823ab4360838bc1c6c2372461b818a1189e8c063cdd0ab706fd037fc1c8c0ab6032a230dc24c015ba1ffe23600747a8e290d820e1e0723042c8247c8e37438e238e91b0c06c4036301bc41b7e06f40386825e912f68a6745c3a32e83dae28ba080286de037801bc81c2c0e360533a2e1d19740a2e51b408dc9186e06284627a8dbd216484ce043f0387d12ec8d86041b81c0056f41951246a92a00e4906284627a2ff8180c04ce04bb240a8f65c21fc187406284627a42c9132e0e1f4f699e6c855b8108846b086c1037901c201c2c7aae0cec606e1ffe0ab70360036bc1bf40dff055b08d280e92a2e4074b21005081a926045b9087f061d056e916d88ca10cd80aee027282ded19fc1870f3641698400e1712400e05a10b890b8e46dd0375c1bbc09cf04fb213f10bec12c208028ab70206a1b010d820d97037907bc021a41b41241286c6037a01c34f5641ff80fe207e54573021ec0b7c231e45330404520ce1122171c8ab71186843340890a2fb436721478147e06c106fd037fc0e320ab602b722b6917ce187a0ffc0ab7117888bed09c404e003d6a8c050d820d970367010d044741ff81b5e0916510a811a045d63bee156e04484944a1b3925a286c106fd037fc156c0b1f15b507fe052b81478147422b443d6a3ddd08448b92084422e407bba168408d04c7e33788d174347219b819cc066d0340033fcd574233848b414810ffc22c003f2a2b9810f605be066b88b2914ae10cd4503027fc1df68f7742d48231c98fc14810ffc22b44f3b01121140c050003d023ddd4448445a0a40866c057701394267e22b7450308ad83e963cde0ef2887b0f3b1f9483ff01f951df68ae621e507fe07ff815980ae0216b03f881d5544fc852c0533040451c8c8e47439221b041b0c06c406d381b780db00dbb07070361c1c0c228a4200a2e390ffc227f077da83d00f40a23745bd8178412ec910e0c9222808200a1ff844fe0efb507a01e812220097a45bd8648c4422245a0b44603e0b4289ae12f6897a424f102a8379237990d820d86036001b30e23c39190e4886c1036201b781b0e444214ce86c10de505a21df7220e45bda26685c722efc177c32ee0a4087fe1111888d50a54051e0487028fc147407ad47bba88e00f40a0f404ff826f809420efb4f73023993dd28da7436a21b55358c86c106c301b100cda8dd7072301bb80e18066e027401951170c8d1702da01968096a8fd64497029dc09e012560f6906040f011e62841b84b283ff088b41df6a0f403d0218103c0406043d4f04640200a23991b4e86c10360036bc95942e3917be30fa0c0877da0ffc0a570866a83d01df6a21b43608369cc07c36bd10ac2399122c86d5444381b10fac47bdd08c80887122d06e022210876043d07be825941ff8156e218c077da83d0219a07a050d58877509100a3f10f30195143e08e3e471fa1c810e4286c106c301b100d8c06cc06cf81b80088c897b44bd2716d127610d20c8c8c8e432d02e191c2c870c436081b101c3c0dbf406f0e46439221b040d8806de071f01c400c8ca037191d040150e6238f91c7e87204390a1b041b0c06c4036301b000d980d9f06f381b8014ce9dd212f70b8e455b81919191ca18b10dc21b041c3c0e46101ba19511b7c8dbf431d036180d8805d8438481c300c6478b2171c8d97036701b780de4097b501ba299d3ab205e51032a1119350a4ada09120b7e0487812284340064646472864840ca106149152037855b838f91c7e87204360836180d880daf072301b301b3e0de70223278c021a41919191ca065065b080dd3876299e16f6860a0cb40cb605c32299d0e1c8d8f0deb0e3e436081b0107bc85240c8c8c8e50ba219680c62063005c32385d0e188d860362036980daa628e42e286c1072313b5855b8369c0e100e160473a84585c343ffc156e066c109f2433509ca075102d0883d00e8aa14605bd885550d820da70384038581c7c08e745c3232390cb4845a080286c0070f03918429c0654507b1a7b85c728524191c9880062f85d883912363c1b5c603e0c4a10aa470f21b041b4e0e1604732243c2e2410051ffe1f310ffd882701d1e85a1107a01d15425a90aa470f21c490d820d8f06d383638d17c8054424e890e1054a239921f0391a422a21214360837781c3c0e4641bf0ab706d381bc80e100e16071f0239d14ce8b864647232d8160e16da156e2109436081bc80e100e16071f0299d170c8c8e465b018c82db42e39156e06c0070f0391841ee0c8e462f818c80bc406544c7d238dd1c748d86036301c240e1a78b20802872246c79a308200211d10a40842205030591c3dd4869e469f21a810d42866e066f833980ce80680034481a9019fe0d1e0fd30478823a21481171c8fff02ec282f40e8a842205030591c3dd4869e469f21a810d42866e066f833980ce8068006b301a240d480cff068f011e13ffa1fab424603a590a3c08de4257031e8e1d482a4341206545059a1c810d880de703860299d19742e1a171c8646464722f98196c06590533a31390de886c61c75090e051f823990ca886d546d721b101b1e070c039102e190cb4323a08a2237e0c0c05a14133043109012073471f21c810e4286c1036201b180d800daf038c8379c0e3806e004bda25e940fa1c5b4200a2e390b9c0bc70206a313908320956020d030fd147e245a08028b8e45bf0122820c28a67432e031390be81e29187f064646472817516fc048a1032880dd0dbc8dbf436081b1020c28de7065b0a67870f21c410d8206c4037901c9014ce8cb60ca90b8e5023a1b040dbc06f2070b038bc1c6c097b501ba2e190bca0710432d01b100e480654451f8331c14ce9caa0f370c4e855b838781c8c203746df236fd1b0c06c4038481c30170c865a032a216d9147e0632332b0b8e44bda80984bd42e391b4e86d646d721b040d8c0d8f070f01b800e44097b44bd21919191c85f602f285d885c72369d1b5c86c106c7838780e4405d843190c8e866f219c919be0ce6035681aa8d3d4243c091408e646d3a1b551b5c86c103620363c20c28de703910299d196c323a1c2c870c4386a1b040d8806c6070f039180e400e3a244f052042801aa8829022bb8267e1f4b05bd87e583fe20ee64fbea1400f9fc100108e8852042e32323d3f1a869e469f21a810d42866e066f833980ce8066d03400347c1a4e0d6606bd019d80d1206a4067f83478358c04784fd5a29380a440a0604ff81dd10eec8a3a0fda0101914f404310fdc81735126e081e447f811540aca877a4308018440b4c064c44bf04b44263e8c2f021a89af86170251809ac84b6424c097e82e32128810de04b6426aa136112fc8c2e024c85cd8200211d10a409f9d03ba2123011bc88df444f8114011fe047e020321048f9cc10010a4085c64ac78511c137c1ef2080d1e20043d011210d9c8d9f4368a1b040d880d8f3e2b040042e322e39254812a20f5b810192c8e84220fbfa14f014ee05cd4fb2077a82e327dd85c741719171c8ee64fab87bbc3d6e1f6a054fa15080b9a85a105bd817643c3205c442ec21c310c7806c4324505c645c7214f014ee05cd43ce22f3c0b4c1e190855017610c640c8e471f21c810d8206c4094101c302e2411d10d3c86a04337033980cda0680067f84ffc08f09aa83e7f045e080d060608bc844290d820e1e088d236fd0dc086c4036301c700e42489e1e5e85a105bd831ec0b88908c3245052042e3225bd12dc89bf024e214f01774159608e88c8f47ff82d5816ae05ac047701d4515dc133f077b27c310d3c8d3e43370337c0d0006a506b301a903e2486ce46cfa1b450d8206c406c7838781c8c0720071d9227822421125086a043002b4a41482b147bbc3dda866d466f2591d0cdc0cdf02110351c0d4c0f3a489f81121089284350218015a50a98158a171c8bee02fb1d4c85bd8168808c808e6488b85c4825c224dc2e6c1450533c29e808402a9e080093ff0950840689511d468b2382a9d14f47b020d429194433a010841a3c25be080289fb427e2273d225c8515020c819513d10861c0881093b38b7054205431e8a833886a986c306e985c72331c17cc30fe171c9ea8061fa2f98ea641005081a84b24e4506c28c918916890e8e3682002100809301d46492004b88200246502544101a08028e36471da1b041b1e06c03bd1040046b321ad90cdc0674034f0339c080c92a2054307840773444e0533c299d170e9e250b890cc73a9906000efb238791c3e87104388a1c490d820d86036201b181b1e0d97036701b780de40e16036c036ec1bbe071a039481c901bb40d8e04bb278b4187c1e843d0d1d540b9b0516388f065448308cce8f1b840185bf1e778243021d80910048902592299d3cee0654465d01454170c89cf032004fc863b8cce870f24088898c38d91c7686c106c781b000da2410a156e065c0c2b051e09b91079471ba38e920be0d86036301c240e1a1e220b8907fe07ff078a13bec8e1e470fa1c410e2486c106c301b101b1e0d97036701b780dca06f2070b01b601b8e072406c7025d9202213630f2323f6d15dc1fca0ffc1e2b457703fd83c5a04c10f1ca14a809140a3f032a2711d3c64134608029e340206a711d083478c2207210060cda101a196e05a1170d0a67448b21458830478a4200c16d85c341ff81ffc774e12ac10363c4c77da3a922e3a3c1e10061974788627fe12a13a8d0b87459d85b68200a38790e2486c106c781b381b1c40861c3c8710436081b101c2c07240808905788670dbf8e17852089ff8aa6870f21c490d820d8f036701b781b1c1d0e089105ad02d70b8783ff02bb80aea3efe125c04b93bfb0d16034a012a026c4779d0d820e1e3bed07fe07ff03fb821643fbe171c87fe030303fd8ea4c2dec2e241005171c87fe030703fd915dc0c4f471da363c0da2434a0ffc0ffe06cb81b381b4e06de0379038581c6c1dd947fb23fb90cd80aee20f307fe07ff011e811ec1dd10edc818187f7c7564e2242e39156e093a021a0711d088c86c246c3a36390910048906c301b101b1e0729039201c48202205d84533a2f7c0be005150667065482d08100108028b8e43ff075c43ae884300ec00299d147e090e02440122811cc044845c322b7c15dc057503a003b6c1e4e07d903da23bed1f7e860002ec2387d0e20871246c301b101b1e06c90392036380ca8840d42da0207c08388fd642a002cdc14ee08a7054fa1a791a7c866e066f819b40cec13ff040f04068200a40451c8e872446c301b100d920d8703880103510ec192421ef044642440335c533c1005171c8a5e029507564088c8876024482e191974040d43612361d1b1c8d8603620363c0e5207240389019510bb08bdf02f80cce855b8133421a418c032a41684322c18c432a435990d6c866e033a01a7819ce751a1b0c391e0d88383e165e8598459d8579830005d8832a22de866741001080c93ff2c210b8e47ff014283a220f664e910712838f2888609d72211c0d8086c246c3a71ed0d820d86036201738093c06de036c036ec0dd2072906e3825dd09801d16430e0199409648468122d10b2470f21c490d820d8f06cb81b380de40d8e0533a4eb80a28711e09b804b24b952243c09f4333a09d21d0c4cae10b2881c89768e7e1c8385c7273a539341cfc49d721b091b1c8d8606c781ca40e2405d8430c818e8bc1c33fd19cc1a82171c9ca60533a72f10dbc8dbf436081b101c3c072806cf81c700bb08619031d03139199c899f024484468e41a734814ce9ce349d72731c36042e3939b486c1036f038d81c7c097b45e381794e6441b001b5e1cbf0200a2e3912f6897a45e39cc585c72379d0de89c42436201b18178e05e50390038e831f019120d8206f0145d040d4e508106408340c4e4332891686df236180de228ba08028b8e44bda25e9395484cd0815018700c321c5b42ec21b041c3e86ce06c3011191b76041909651c86426701b041c6c313a0de48de743609c898337128386730cff871ba38e91b0c06c6037881bd0145c299e12760c270e4a025ed0dbc86c132a7044409d721b011b0e86c1036201b941c6c0dc70ca284d286c30dbb8362036fc38b625ea099c0c4e4e2d92638e2a871ec275c097b44bd271f10d82716e1b6e24fe171c8ab738731c6d424f025ed0dbc8dbe46dfa1b041b0c06c4036001b301b3e711e08028b8e455b8715412f49c5b43608365c0d9c0e2f071b01854189c8434030c811190bb0841922f9040145c721b001c3c040d425685d885c722adc0dbc8dbe46dfa1b041b0c06c4070f01c600e3870ca0a28093a0e210a678200a2adc0868040d443b044683792379d0d8206c40360036fc275c25ee20d8379e116c27ee0d808d8e43608363c1c5e0e360389018540bb08619189d04ca4264a13784bfc17190ffc05cd45fba35990cdc1ae60a4085c645c72323d1ffc09660d6181ee914761ba90df3a17e00bf405f902e6a141818ee19b146b321ad10d6a86b643232287c0cdc06710673019d01c7c87224349035580d040d7b03550339c0d820d8f032626b180d800dd706ef036b837d89b3f428a017380f4c848104df81848202a886602652259c361c18100ef9040144e7813f113ee841a081b0ffe0df0227f8140e05050cefa10883be43ff837a4883a021106b190ef8866d4673a19b80ce8069e035b069043420693a0800852042e32323d1ffc16470d65255290d3c8d3e43370337c0d000d1f0693835981af40d260326231dc33628a1f028a01e99137e061202408405510cc04ca4264212640930097f42e6a1019232889460617021bc0a4413621ffc0506063b86c84374684223681052047ff06e7d140c6d020a408c8f47ff06d543594963c0b23855290d3c8d3e43370337c0d500d6606bd0355c0c989b7a4311042a91c3c8e1f438821b041b0c06c4037901ba40e520dc70533a33390a2807a6426001224137e6b520b8c8ffe0db2817350a781b6803d32145014ce8de7436201c800c88862c063381fa50b62058825d9052044df8126425c42e391ffc0ab705e78511c0bb087ac470f218700d8206f20717838d814ce8c4e428a061582e32323d1ffc05f802fd017e40b9a8d66435a21ad50cdc06710673033ec1aac0d7b035501931367e0f664d50816903be42e3936640644471f21c810d8206c4070f0379c0bb08a67430c81450d94c3ff80c580c6703f4a29dc0b621ac4457f215042bc42adc1c7e872046c301b100e30071c030a8c4e829021719171c8ffe02e7017640c0205a403be2281808441b0e07b32677d0bf205cd46b326a850cdc33ee0a4085c647ff031980c888e3e439021b040d880dba037101ba01bbc0de70533a287c0a2807a6426001204137e1af202e6a17e42c781ad44a23821e83d6410010a408c8f46b321ad10d6c866e0338819d019f60692034101a401af60ce7080aa19310918086603090237911be84c8445b0227c12fe89fb420321350103e12c21ffc163c0b23825bd0970954a425001260136c11940f59052047ff03d990a02677e08008421211312460b8d052042e323ff813fe1a7942fc017e80bf205cd46b321ad10d6c866e0338819d019f60682067386ab80ef885a4353b047442902108835500478422e13b9820021481091808de446fa22ec113e101a0a4094af42460114046fc285835109a8f436081b001c3c10740c07a2e391b5c991f46c7817880e44323a171c8e36071f01919191c8cc702f10c4e851f86a1420e869fa171c86c046c721b041b1e0e3e0389193c8d04a1b041c7c0c760c8d0aef0b190400429023ff833ac077c4cfa220e80842083e0203219b519bc867043392339d0cdc0cdf0338833980ce80d17034f01a500d340690069701ad8142c05a40d1703d9934821a4e4517828f80f5889be0250812d52600892f0617025f826b468250d8206ce06d381bc00de408e64533a28b9090c18ec42232267cca6410050b8c8ffe02ec818040b9a8542054fa29dc0fd286320647238f90e4486c106c781b001b5c18a211cd05c647ff013a409cc1a1d42ec831980c0205cd4647215080e448a9f46c7829dc1b5c139f0fd30ffe0d08228bc147c07ac4250813d5116c08e646d3a650d0d820e1e21550ab70cdc868250d820e2f0d0321854ca642e391c3c129a33fb0401455b8365c0d9c0da70473210d0081a8418088d0b8e470f01ca0215405d84ca1818e811cc890f199d0ffe0b1e066e0337807a643d6228f80c380a160cefa145014ce86f2437a21b040d8c0e1e071d042a8189c8c2733bb0ffe0b948f668200a2e390a280a67437921b040d8066b608028b8e47ff010882c7819b803d3266ed0a1005140cde01eb1147c061c0533a1bc90de886c1036301b000dd00e1e071d042a8189c8c27335718710a410ffe0abc0f66828a19888290226fc0970896f424c8126096e415e057fc299d2cc2648a10dc08bf32c306e8070f01761081a887704af09ba8a0204018290226f80942051804b7a345d0cdc0680068f8349c202a897e021c04d58ccaa1b041c2c0b7e0b890b8e470f01ca020c205d8430c818e866741bc90dea86c106c7841840e1c1712171c85080533a1bc91bce86c10362038783244863a0bb1052047ff013a42e52994d4c76814180f5887ba44df010010942196a44b7a345d0cdc066d03400101908a851ee0800852044df0128412de92bc0bd48d1782c90b0e839417838200219b419de0406454310a9870fa1c491b0c0d8f036c03638caac19c433846540200c18c82ec410050d800daf0206a1700119e4a5a327463ae0d808d8e43608363c1c6c0e3e038918fa862721870260c2e391b4e8dae43608363c1c3c072202ec218e8323431d8324486c4036c81c700e540a3f02e0033393256649a0d8238fa324609164597a21d88cbc1b01275886c10311038f832341005256484014467840d838801c802154191a0daa8dae43620363c0e38072231f5046402e012b285c72369c1c6c180f483a221180d848d8746c7236180d880d8f036c01be01c1c07240389028fc32048c27091b18f7823201700122c887b04430313d256a0cc7165f10aa03232331c627410010a4085c647ff05d4031da07ac44df0563c285212e209a85f0a314410061ffc18a103be263490c0218da436081b001c8c1074032a2119018be08e64647236b91b1e1c8a1b4e0e3e0c0c232390e208c5f036201c9032a462240ca88516030a0630921548e1e438921b041b1e0da703790363814ce9074048708e68200a2e39315e86c103600387820e805d84206a231811cc86d546d721b101b1e071c03910313917cc191a0da40da706db81b941c6c0e3e049f018a5191c89a743180111008b4239e118c10361ffc0b370c4e87e9871f0c8e8c2f062240ca88516030a018c030de90aa470f21c410d8206c406db81b940de40dc70533a14780982093e09a30b8e472321c910d8206c4071f01c40215405d8431e0646829023ff80a2c06300c37a42a91c3c86c103790299d1474051e03dd21eb1137c04a112df0b8e4647238f90e4086c1036201c181c3c0de7038e0176114ce8c4e431e02f9c0914090e165f0b8e42e70309c0c0206320647238f90e4086c1036201c641c8c071c032a218a5189c984c05738c3f828b0317c191c872043620379c86a41001080285c647ff0345d1a3c866e033a019b41acc06b80350817350a840551453d029dc080c87e9440f8129417bc86360855018c8190e921d1c7d052042e321440137e092f0a9925ef525ae8d1e4219015800ce817a80350817350a8440fa09340a7a103d06c40e4910aa050b0323918be0654439221b101b0e1074023208e68200211d10a4085c647ff02cdc0fd290aa031903239190e8506031b01ee92fc6866e033a833ec1a2e069e0bf4817350d6886b64338819d00d040ce70240811e108a0048c0236222ec080c849a053d12ce82a1012900aa2896e453b024b85e7417191acc06b8098d05cd8200210050b8c892e024d02f3914ec040d4bd40207c0b9a840642a1019b520d015460a4085c6425c225b90a4812dc4252011480b9a8d664337034bc1aec0c5e09d90ffe060f85ef40f4c848d2f7913190a410c27030a05ebd1c3e871046c301b100e520724032a214780c380c762f070b8e42ec22f3c186c173d043d179f896c04068200235990d6c866e033a01a7819ce103e4543040687ff05e080ef89793032a239190e4886c1036201b381b0e1074088d0b8e451f05e210d8206ce0223241d10d848d86037481ca4bc2c2e390dd0072804dd217d80b80333a166c10aa031e05dd40ca89767451f014b4132e0646426e238f90d821ba208028e464723a1c910d820d860362038f80dd20d870323229581374895e081b0654432f028f82ea00ffe02e0033390e508e56472ba1b040d8c0d8f0379037581b6c0a6744dd224590a0c04a0045b05d243dd4345d0d18866e066f835981af40d6f2cc1052042e3225b912de89360523017351ace8cdf034d01af00c7013e2080284cc043d0147809b886e94375236180d8806c2072381c58081a865444af042a80c74054917df0a3e0ca905c0122d0ffe0abc01df1123c1636456f82b9c0aec0fc643ef258f02a6407a64b23855290d3c8d3e43370337c0d00069606b3035e80cec069806b785ab40f5896dc4218011082dd20a160b7fa1b040de40e36066b05c05133e43522df896ba2df704004200a1b00b7241bc886a410010802852a028b026580ca88e474392236180d8806e906c3826d9081a84a0040f825b90934101a0800840143892363c1b1c040d42408207c202a8406424d029e808a8207a2d7216c7083a033582daa8e1e436096c98b53a14582d9286c107230195110f4061c022321b451b1e0e3b2ca106ce043d044683602361d1b1c86c103620363c1c6c07240389040442d4e8516032a21870b2845aa50d8206ce043d0111920e88d8746c721b101b1e0724038916608290226f80970849a23290e1e07231660820023ff82cee16984372a1b990d820d86036003678088c887a0b2701eb12b1e101a0800852042e323ff8134e89a64497012e112dc89be0292012800f58967c436081ba01c3c0481028f021e8202a89ba4a28050740b9a8406425201150a35c1b381c6c0446426d05334b28417191ffc107443602361d0d8206c406db81b940de40dc704d3a2699125c093e4260a25b90bb2051e02e6a299d0948593e0d88379e0b8c8b8e4647a307c184e061402ec21951179e065e02e6a1931126c053c031685de8a02040688550c4e828287ba8200a14811ffc049a0206a12e110ee51220b8c866d4673a19b80ce8069e035b02a9d154c853c02a105cd868ba34790cdc0674033681a84aa54580808008ffe055b858012b769074421401b011b0e8d8e43ef21b040d880d8f06cb81b380dca06f0071b0371c0e48071208088583c0f4c84340a992223d1a2e8d1e443d819b80ce80fc6433681a840ae0550e14f42a9e2c18088f443d16098855018a50998581e098210aa05c72485c0c529304030a129b840f857d42b7690744812041d10d808d87436081b101c6c07240808943b830b014811ffc15a1468ba1a311a3c866e066f819d00d000d1f0693835981a4c06a10add01e990a2009bf0497857690e248d8f06c7041d0142c486a08e8852042e322e391ffc15c602e6a17640c2205d844c7213290c34097f443303f190944086f026c228d823c43ff82b7690744214056c90fbc8c1f02a201549154c8abe09950a16267f0b8e4261054cc12fc15aa02ec2309c25e886c046c3a1b040d880e36039204044215418a60a408ffe061b018680f588fc644df0128810de26ba0b8c8ffe0a9901e992b1a15330a28017351acc866e034f0563c0f588c36061d03f19280a14970fbd052044df118b87ff0511c0f589582470f21c490d820d8f03670363820e8523a0802840d43602361d0d8206c4071b01c90202210aa27f904004290217191ffc152f428881140091808df467da19f919fe866e066f833980cda069606b3019d80d30068e0350054c80f4c954a0aa125544080c881f0a99851400b9a8bcf0a2381eb11874148d07e3250143ef417190934147a0218813b10b9a8bbb103d040047ff02b7c15ce057607e324c303ef44c28553c10010b8c953c0a6e0101928f417360b8c881f0a99853b40b9a893604b722759128e273a22f810060a4089bf049784b88200210050b8c8ffe0a080511028d407a64a578532029c2881f02010547c0b9a917c29db0400429021719191e87fe07ff03ffc126c04b844b72293c148c052404a38104008240827046f233ed0cfc8cfe467fa19b819be0671067301a001a1c069606bd019e40d3006a403588353c0d4010154242a273810ce09d74317017701776062d02a90193116ce05ba02b885658200a2e39179e05d8461384874a734363c368c10051c6c0c4f4808a43e8392410010b8c94dc02e6a51e8a3fc14811ffc0936025c225b9137c04a003d62533419ac10aa0314238d90d8206e829950e1f46c301ba40a3c087a137504014290217191ffc14a20a5581735126c1450425c23879137c06c103d621b3818740fc64246821e8089093bf03ef210350ae0081f284f0474429021ad128a8518e08e885c646c72363c0e24145002408173525dc11e21ffc0bcf0a23851e80f588c3a07e325201103e14970a2887de8a46a38790e2486c106c781b381b1c13bf0246821e822441005171c85d848208309c081a86c046c3a1b040d880e36039204044314c1001080c8670433881a08090240560a40849a0229012e112dc8a4f02920129011be8cfb433f219b819be0696034c027384eb414811a2e868e4a09219b819cc045227bf04004290235990d6886b64337019c40ce80cfb03410339c202a8406448b8114846fc50c50ce2091724850570286b052045c723ff80bb2093602ec212e1186c09be0f59052044df025184b7c10011ffc0adf0573815d81f8c87de4a1a84f9ca1d442a83144509d080c85420336a41a0553414812544869e4a0486a086b321ad10cdc0671067d81a0811bc88b7202b049a049b108582002171927ce04064336a339d0cdc0674034f01ad8984c17191ffc04a50251017350f588d66461d019b81f8c869e280b040049e305208290226fc125e1403425c2345d0d1c866e067301a0019fe4eee0ae04a8a103e10360a40851004df824bc9edc1001083c0420080d12c5030e065488488b8e8200a18180a1413ac0314218a522e804484206a106412f486de437021b040d8c0e1e072301c848574148108a40a7a0553a1a790d40866e067301a0019fe1015448b88df82002148109708d17434621a390cdc0cdf0673019b40d000696034c033fc080c901542290245c13ac846c422e09ce868ba1a390cdc0ce6033681a0019fe4ef208028424081b0415081b0406480aa22dc122e237a191c864649d8831d832a413b10cfc8cdf0d310b8e462f818f02ec41005108e10360d808d8746c721b040d880d8f071f01c900e24489e161e1fa6186e0cce42c8856c845788e78200a38590e18933b0e1b132602e221715272a1074267f06c046c3a1b040d8806f2071b01c9020f20b7e0245019511974299e0802937642260113411ee047c076d0285808e48da7436aa36b90d8206c406c7838781c8c071c0391122789b0a41d10d808d8746c721b040d880d8f0379038581c6c0e3e039201c480b88907902d702858244e850e050f0a6789a6a1438143c0f8f050b0299d0de48de7437aa1b040d880d8f070f01b540e40070e0855023990c8c8b270b890401450b04cfd0b5a05c5470b21c310e1a86c1036201b180d8006d503681334892b921a82da10608427926e883905c4836081b100d8c06c0036a81b4020e8113611cd0b8e455b8424c53f42e39156e05c5470ba36181bdc070502c3216150bc829fa1c2c86c10360041d0979c2de832a41005084c10360b888e164360836bc48b417e0314c1508977c1440137e092f025c2345d0d18866e066f8347c1a4c097f131d0b8e42f904b18553a4a8814f4101a154e853c0b9b055848458d9f823292f485c72309c0c5285e109a305c64336a339d0cdc0674068b81ad8096a89360b9b0e16436081b00081a10060e1a86c6036804afc224412905ef4405835a44198314c15e057f410010a4089bf0497812d50970894702108101925b8866d4308817790cdc35ba0a881736080085c644a381290842c19b8336c345d0d18866e066f8347c1a4c4206090c090f216d12cd080d0431103d0474424d04af10842043104b7211e12482345e171c86284314a30d885644af0203416d032a4122410ec4a36151e103609340a7a0210825b9251c207a19be19da21a21006171c91970938054a886889168336a33790ce0866e066f819c41a2e06940348012d509aa892f12fd0406453d01084553c20f8150c2a9a0d881c420c508629430a0309c0ca886190bb104a1028c04d8885f0699843b0916868ba19b81a3e0d27217b06c11c2d081e425c248a033b410050b88921d1c2d05b420c3087b02df01121122c86ce43608daf8340047882448417c20c284484314a32dc0da090b30b8b0e17438621c351b0c06c40363037b81bee0e3a084b055985f38628836086c087ff81438143c07cc03a621e650a120a674379244f46f3c129827c41c7120d825ea216448fa080286c0043f040d837901c201c2c121414cf0947023004148284918a82002171912de84b5441f01084126c040648ca0339d153e867402a1119582d103ff8168e1f7a218a85cd434f219b86b341a0823c419b8340434790ce81a86171c8629431421868186e42b60842049a022b081e85e785d885c7242c80c528628430d01761184c0bc7032a225ed1c8c86c10dbd0698466f868c8855018a5215c18a21b3e921f4362011940daa239a080286ce436081b00206c2ad856d41190908415c00a822a7e171c862948e78628855b8171122bc2e1e197416da0ffc0ffe0906045747f7c48190cd84502096226da156e0d9e48ad86d08200a3ff8156e0fee08f621b041b2e06ce03690369c0de404484224a11c511cc887602440103508688d87436201c9020220a67428a02cfc22d410050d8006c806d7836e81c3c071907230404421a68d9e46cfa1b410da28d86036201b181b1e0da6036a81bd01c7604714473246f00c52862848e0043448e5419700ca88a2e430c8309c2ec41005171c8916451f81951184c05d842fa02f9c08381036091406650533a197032a42cfc236885c002450195114ce851508b509b6187f04014206a2e3910ec0916451d028fc0a3c11a6020e215200be205d8461f912b85c7217c84afc2adc0868919b048b2299d0a2c099f032a21994627c14a8147e0654430a0cbb85c7217c42a541ad82e6c10010d3c86a14337019d00cda0d1e0203220f8094425be0ffc0ffe08b903fb81fde91740224221d822fe86c1036010d38200a4429216487124206a363c6c7439190e4886c10362044e488541b39226844fe156e115d424302438121e04484367236790da086c106c301b181c8c0709037a01c3420220b8742e22299d1974422a22ac86c122850d86036301c240e1a05b6170f0401455b8365c0d9c06d206d381bc8089084494238a239910ec048805a7010d1081a845a46c3a14500d8843421c8c101102d1113383672367d0d8206c4070f036fc88d41c40859432e85c3c100508908418081b107f202308e6485c86d583892363c1b1c410a14ce8916428a906185df0c4f82d904788200a2adc12f4897b4314a18a10c2a84ce0206a299d0832083704ab030fd09142b6a2164097a481c097b8854070c83672367d0d8206c40360036fc0802897a44ab840d844f88df820f0117846f42adc1b2e06ce036f01bc80890844944bd225ed0910103b46c3a10d10d8804cd21a1103b12f506c406c3840d83608da785c7225d9083885e102f885d885c722adc0b7c087b022421b391b3c86d04360836180d8c0dfa06ff81c641c8c0709037a01c34156c101102e222b690adc8b8745a702f9c0b6c864d065d018790a3c299e08028448443b040d839204044533c1b106cfc1ff8219289c7027287a083ff03ffc0eaa84e41d1f040042e322a7d0aa085fa0210820f8842c19b868bc25f826ac16a0155c8df743620367c0e184152089085c4436821b18386c2e3917fc0c060bb105e20bb110a3171d0654461305d883388695884c0b8e84a38414836206d5832c8178830ac1b180dc025ea213a05d845f3018640c8886590ca90b8e42f1030980c888cc70ca9060105fd85d885c722adc14fe8bc602f0062982aca1561178c0be70bb107204362070c83620df785a705b6841f04068627a18a1177c1856080c85cd4673a19d035b425fc2634414083b41b0472342adc0c9a16da094a101a0e32087a187f0b8e430681838627c2adc0e1016da08028846081b05c54314a18a1196e06650ca90499131d06c41b7f047443c281e3823c419b834f44088723432dc32a4339c20341ad9080c867419cf0e4605bf0654871da363c0da204890891047447ff83a5c0ea211e21c3c86c1036701121091217120a780542209906c107230654856b2157056bc11d10b8c9046023c21fb81fcc17360b8c87c503e505cd82de05c4881e844885c7218080bfc17620ae015460802843c081b0401422421064206c10050d800e1e0206a1005171c84190256811210bb086d145e38363c1c7618a608028b8e44ab812b0081a85d846c72363c38941b043674112110ee10360800847443ff01f200fb207f10203211e10ce086710d05047447ff03e1c1fb411e20ffc0ffe080383fb81fde87f903e203f6c199e06690ca907fe0334019a80cd80ffb03e481fc81fec1952

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17560 21655 == neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17560 21655 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [3, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 2] (by decide)), ⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 26] (by decide)), ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 1 [22, 26, 50] (by decide)), ⟨(m.upC 18 1 [22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.sepC 20 (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 29, 9] (by decide)), (m.upC 25 1 [24, 29, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.upC 25 1 [29, 9, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 43, 51] (by decide))⟩, ⟨(m.upC 35 0 [33, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.upC 35 1 [34, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 45] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.upC 38 0 [46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), ⟨(m.upC 41 0 [40, 33, 9] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 57] (by decide)), ⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 42 (by decide)), (m.upC 42 0 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 0 [43, 46, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [40, 46, 58] (by decide)), (m.upC 42 1 [40, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [40, 58, 10] (by decide)), ⟨(m.upC 42 1 [46, 34, 58] (by decide)), (m.upC 42 1 [46, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)), ⟨(m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 59] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 15] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩, ⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [49, 41, 25] (by decide)), ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.upC 57 1 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 0 [50, 42, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 62, 50] (by decide)), ⟨(m.upC 58 1 [59, 62, 42] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 50, 42] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [59, 42, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 57, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 27] (by decide)), ⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 57] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 62 0 [60, 58, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 55, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 1 0 2 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 0 1 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩, ⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 26 0 2 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩, ⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 43 0 0 (by decide)), ⟨(m.bitC 43 0 1 (by decide)), (m.bitC 43 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩, ⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩, ⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 0 1 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 1 (by decide)), (m.bitC 6 1 0 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩, ⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩, ⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 14 1 4 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩, ⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 1 (by decide)), (m.bitC 20 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 21 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩, ⟨(m.bitC 22 1 2 (by decide)), ⟨(m.bitC 22 1 3 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 1 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 36 1 3 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩, ⟨(m.bitC 42 1 0 (by decide)), ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩, ⟨(m.bitC 45 1 2 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 0 (by decide)), (m.bitC 49 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 2 (by decide)), (m.bitC 50 1 0 (by decide))⟩, ⟨(m.bitC 50 1 2 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩, ⟨(m.bitC 59 1 4 (by decide)), ⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 61 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩, ⟨(m.bitC 62 1 2 (by decide)), ⟨(m.bitC 62 1 3 (by decide)), (m.bitC 62 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 44 1 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 0 26 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩, ⟨(m.pairC 8 1 41 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 41 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 1 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩, ⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩, ⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 1 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = false) (b77 : f 77 = true) (b78 : f 78 = false) (b79 : f 79 = true) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 132, 155, 156, 159, 193, 215, 249, 251] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| pos 66 ||| neg 77 ||| pos 78 ||| neg 79 ||| neg 96 ||| neg 107 ||| neg 124 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b78 : assign p 78 = false := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b38 b60 b66 b77 b78 b79 b96 b107 b124 b125

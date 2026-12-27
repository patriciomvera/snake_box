import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)))))) (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417992841)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120900256599719085723467916))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10671579283) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 55528088969221) (leaf 55528894275589)))))) (.fork (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125906229436549) (.fork (leaf 30239724216359) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127550160291368085226799238)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 101716168335497)))) (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027)))) (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184553) (leaf 1531963)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 17248559293) (leaf 17248559289)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55531042021381)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 136616439954784637960077444) (leaf 136617030286623793684693124))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 44535120437257)) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140421)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 121509793849485)) (.fork (leaf 121509793800333) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))))) (.fork (.fork (.fork (.fork (leaf 64327672045651) (leaf 51132995624981)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 51132995510293)))) (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 119311307415701) (.fork (leaf 1761367) (leaf 65427317907539)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653084887)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804250415255)))) (.fork (.fork (leaf 135804116066455) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212121) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 1892455) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 127008828350631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084202577))))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 70926084153425)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 151125025727869210456785108) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4276551)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4292945)) (.fork (leaf 4342097) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4473289) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 12214296630)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))))) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 38656098346) (.fork (leaf 38924746820) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))) (.fork (leaf 39864483934) (.fork (leaf 39998783592) (leaf 40401535092)))))) (.fork (.fork (.fork (.fork (leaf 5538369) (leaf 5620389)) (.fork (leaf 46847615557) (.fork (leaf 5800635) (leaf 48324190793)))) (.fork (.fork (leaf 49129595467) (.fork (leaf 6079197) (leaf 49935000141))) (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 6243057))))) (.fork (.fork (.fork (leaf 51277341265) (leaf 6259443)) (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6349397) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x40066ad210301ddd164a080088fb428d23ffc9a888817022f0241c0e500749074f83a980eb40eb7475d81d80919c84d9026d026d80e98cbdf77b308fb431ca3ffc99ee89ff0280814080e620e6603a801de01eac0f5703d881ec91ece07b407b703dbc99f00f5b5ff181ee90cc44cf942f086d0513fc06ac46ad23579198e06650335033bc0d340690033482538827c89bf058782c7c0b2007b043b42466c99fa4d1142b1015959fac2b5c08009eeb243101e8508e009da50b8a11a41034896f02a103cbd152e9ece429a81b301ebc86d2115d078c828d213e40f42bd5f0f193d73827d054634e9051a47ff92c31161e4ce3472b839681d2c0ef603c121e101e1e078824eb2148410de077c61e5aff8c823c1e2a0802847e428d23ffc99368826020a010e009140916039b01cf90e800741074381d108596cca2039c32bdc7fc605e405e306d050e8c86ac46ad2356d1abc8b1f066381994199c066a0395239dd19ac0cef034101a680d4a06c5066d01a040d0806a806ab81af019f40d8603348fec923a8416e0d720466c146e051e04fb11c450ac40565039d226fc129cdb1e0a348591058f01d190e548e77427e443e8200a11f91ffe4c7d420b01188118c08c70244012241c9e0ea703ae21d781d7c076103b1021bc0eacbfe30763a2c7c1d1e87595eb9214690bc249224da0a1485fd9414691ffe4c61439e03dfc0f800fba47dd81f781f7c0fbf2493a136409b409b7029081e710f22894e027f021bc0f98bb1b5ff181f810cc426d11fee0edb828d23ffc9898852e039a81f090f8807c507c781f20919c89b70290821bc0f78bb1b5ff526d05163e0ed65fd90f7e828d22d790c728fff25a8130bd0b720c1e060f818400c2407b802da83f19919c84d9026d026d80a48051c029083cf90f28cbdf04a703e7976540591031807e887ff930000fc20fc7073d83d980f820fff0260108010a348fff02a31033d13fc09bf200203ce909b445934da0a1ab11ab68d5e4663833380cd40cef067d019a474fe0fff0f66a1db90d908d9760b701b240d9807a646e781b600dcc0e3f02640a0f8864a1e4a0a34cbe2439a01eb01f0c0f8e24672136409b4052403cc23c6d129c445a42a312fa40f92866204ff07b3515ae045517bf23f782f28215810cc043514fa2cac015b43dea0a34cbdd43994abf82a30ff8dfedc11f90c74cbd04503814100f7248ce426c825385100bfe307bb21989a5b41469972c85461ff192d4d0cc40b1f25e081dc41dbc48ce657b8136409b4203481c9051a45af218e5098009fe25d922f6817b605ee05ef01f940b6205b423e8a136a405c146997444ba823b0b0f2d09b204da0da0b00107f643cde0a348fb75fd906d048b2689b7720d051a45afa18e90a42052224673164d184c0c27030a03edd376ef3160a34cb8f246723e7d0ee2859122c607e9828d2136409b409b60523814700a42086f05afa3b5d1f360f9f03cd23c79879685e125ae81f4113fc0b1f07cba21583d9aa139436421b3919de867a436483678198e06680370838981a3e06b225b302f3d0b8a05c444bdbcce85af22d7d0ba805d502eb01711405209671e2d8f47901421ab11ab68d5e4663833380cd40cef067d019a62134ff8c0fd24159919d0b5f431d23ffc0bd80bdf02f8017c80c880e7f07c381f980fc488ae028d23b7d967c84d9026d355b828d3164d84d2bfe3257b81790178c1b4147e7b261c0d588d5a46ada3579163e09bf066381994199c066a03ed2335819de0682034d01a940d8a0cda033801a040d0806a806ab81af019f40d8603348fec982dc1ae408cd828dc0a3c09f607a7b1c45181c0ac7237c87ff43cf52b2c960e8f8703f312a9076fd2c0d1efe0fbe25520edba57fa3bd81e1e4aa40ecb4afb475381d8495483a3e1ffe4af507e301f0657b52a8c28d52a91421c253895e28e87255b872a8260026fc95d0852e07ad03e3c0f903bd65ff1c1e2843792b810f5807c607c708ff47ff2862e827d047e431d32b61140e050403d7307507fc7163e09fc4ad4460f12adc3b8c1469919c84da25671287947fb03027fc64159433140c08200214691ffe040a021c0393c1cae0732039a81cf01cf68e7f07431233909b204da072f221bc1cdebff57ff1051a47ff92a910a5c0736075383bd80f580f7f03e0a3e1c1f1c4819426d0253809fc23fd1ffca18ba0a1413fa550c26d8179d164e0802851a45afa3ffc942684d9026d026d8136e0a47029092a1d12ae04ac072d03a580ef2078003c121e140f1040eb456d81df17fc64a2e0f150b5f431d329f10b800bdf02f8017c8190e064403a083af9aadc3ffc94ea8eb607dd2253810de42060f990fff250d929a81f8e073e03ae03d980f840f3a6100a1519ff24100508fcca4d420b02318118e048803b103a69843885461ff183b1d0cc44a5a058d3a9482f086d0587be06ac46ada35790e9c8cc70667019a819de0cfa0334c06d8200a11f9946a843c043d012280e8842cb43050253885488adb056d01ce10e749b41435623579198e066a042b033bc0d34066981534a2d47ad01f2077ac85461ff18ffa90cc5041a08fc863a6511aff8c8b1e866225122281c0a09078e892b050a10de0f9f03d712879129d076a1f3e094e11febff983a001d780f6a07c403f283ced10de3fe41f370b5e431ca3ffc93ac4a042503217b017b40bdb02f702f780e80075e9373459342f0ca0383ef49278200a11f91ffe49f6420b01188118c08c70487812200eb88ebe03b1494087ff927bd0fc4c9f007e7aff8e134c198a4ebc18e91ffe49e464eba19880cc00cbe07e381cf81ecc07c23ddd051a47ff927740e7c07e45ff1813f221d5276c0e8d163e0a34bfe3027e1099e21bc18ba4eac1e1209a4100508fc8fff24c9a158893888416023102318118e090f0244012240eb8875e075f01d8a4a142d790c728fff24cf9249c93668bda05ed817b817bc074003da81f100fca05b102da1202c3f0c11f91ffe459364d6212280e7c874483f30fff24d383f1c1ecc07c292710b5f431d32339184c0c270643108090acaf31a16be863a47ff81700190e064403a081f8984d2856503ea22539a5042d7d1ffe495442e0017b00e820ebe03f1315b48b2685e124c12475119f48cce06ad86d06134c21bc0f9c9b4142f202f18179c06ac46ad2356d1abc8cc70332833380cd40cd6067781a080d3406a50362833680d02068403540355c0d780cfa06c3019a4233623c30637b2574815407da462d101b47a7c1469146e051e04fb013e41e9e8c5a058d11c443ed42d7d924e494e42e101d100ec512520802847e47ff924fd082c046204630231c121e048803ae21d788b2685e12491421c87ff924a80fc2073e07b301f088b26c2014da0a1ab11ab68d5e4663833380cd40cef067d019a41ffe3b55203687a6823f3233909150a3e1ffe0e7a075b03ee91f7f233a0a34bfe302f202f18179c1b414763a1ab11ab48d5b4357235790cc409fe066381994199c066803350335819de0682034d01a940d8a0cda033801a040d0806a806ab81af019f40d860352019a435c80e8f48cd8475091cc8b0f058f905b87f20075943a730005146e051e2388a1588159c05650563830388df20eaf44a7026fd90d42538137e0ad7028d3236509f2074e644d0e1750d9806f6071f90382072c100111f6c0aa02b701d6579fe05ae42cb02c6864823d175d1d047e431d32215164e0594039e01d681dfe0f7f03e003eec1f7c45936443aff8c0bc80bc605e706d050fc086ac46ad2356d1abc8662066381994199c066a066b033bc0d04069a035281b1419b40681034201aa01aae06bc067d036180cd21ae4244483b6d233611d4244908ebc129c16b216be8e1a438721b240d980710071d0f47ddf4c1469161e0b1f20b70fe401f5ec001451b8147a388c1588129ca7fa0a34c5910f9904006441210322c942d790c72c84f42dc8307c0c20061103a103afc0f700f8f043783e797fc607e8433101dc113fc0ad7045702538137e40cb458782c7c0b203b9847db2178490b43fbb4f7587b390d9806d8038601c381c7e432f63709aa688cda15200a940cc643322331c0cca06a50354015e111dc2bfa080088fb640ca102008140439021d021d810ee0732039a839f8080a4593641e839bd8d18458e0a35051a42a30ff8c178c1b4145e701d150d588d5a46ada1988198e06650667027f80d3c0684068b03618129c09bf205c3208d181c201f49d584d1828d218e515ae367a039ca14d4154ea77d030290028320c2d790c72c7d042dc02f6817b605ee05ef03ae80f6a07c402d8816d01dbcc43b42a30ff8c1f9c866204a7120050ac405651b3d0fa7a09f31f45137e0b0f058f81f658fb8119b23f9030691adeaeef46638341c0d14ea6a0a348a3b05230149442728cef433c2331c0cca1bed4ab2a34f80a700896056b8d9e83d9a8fa7436422a9d0d92087e39b10cc6433221999198e06650667033bc0d080d16067d0ea6a08c5075605b411f90c74c7c14503814101d3e07ac07ad01da58f8abfe38513051a43d73105109f910d68d1a8546235911df00ed445935ff186d05179c0bc60356235691ab6a034066381994199c069a034f01a101a2c0688069d836181dac471d433111e9088fb1e860ac4056504a7477d842b02538827c89bf058f900101db48ece456b818e58efe853e02a1029f8151e0a9e1b3d01db14efa076644c7019053d9c9ca9432901b3012ee86f4037f0381c3d7889d7054f8d1fc28cc2a5d0a6a367a0ed9040045af31d850a5c0a5e052f814c00a62080f02db116d90bca07c94331027f88ed608568ed30b0f056bc1f784a702b5c6cf40f7a62caa159423a89b27152f0401428d22d7d8b26bfe30da0a2f380bc80bc60356235691ab68d5e466381994199c066a066b033bc0d04069a035281b1419b40670034081a101a2c06a806ab81af019f4068806c3019a423a81ae408cd91c790a640a660533816f00f94866204ff022b8129c413e44df82c3c163e41611fc803df91e8cc001451b814788e228562060701594158e0f7b637c8c8703ccd1c6c83f08b0f82f70662238b02c680800925711f7051a44f7828dc0a3c04f98ded0400447db1c0c42e2c6f202348233c0974081a4242a1508152e884e42b91b958200223bc11be1b3d440d212c40a70083b454ba15f1417d1bc911be046e8de708ae058d02b7e374c227e2094100111f6a17142348233c10348485444f0150a35f42538827c89bf058f900108dc007a55eaf8790a2e5863a856b91b3911de08df02370f094367a848c236b22638afbc3cb93dd61ece436601b600e18070e071fc32f8200223ed42e28469046782069090a8542235f22278126c057e57ce815c81e6c8565152f06395e1f824dd0c828c4f02d007fcd0ae40571057302a5d0c10325e080088fb440b822f8117e046107530ffc88b268ec64da0a19880d588d5a46ada331c0cca0cce067781a940d500d860747303650c728b0f058f885c50eb0854802a502bb915fc857e42bc2329c191e40aa77b31a2e0b2309c20a34c684429701ef1881407ca432f4455828d316dd0bc2086f07bb90775161e0ed7633c227bc13fc3c408b7304c004a7014698cce865c032f029180a4a1ae4620f10b31163e09bf07cbb003177a83d601e8f051a45af218e58b7642cc433102c7c0b200f9762ec117a01e8e84700dc9917a50a1c463d451f8475119ee867c467d219f9198e06650667019a80d1c06c50348034680d8841801e7c21718830204e00277218940c82a5701eda0f96820022d790c7284e2230081e69145e4610630d084e58c0ac0d30677a19e10cf2862603128331c0cca0cce1e7c2341c0d821c00466f01b1819ce0b8e02e301905387cbcdd0457a42c40804111222d8885703322333d0cca0668034201a401a361c3e37fd0639431d30f903d9c86cc071f819150c8c06414312821584272bb404677b033027042d79133645ec21f20215842728cef433c219e5198e0665066701a301a3e06a6034b0138083003cf845c702e3e20ed07801f2cc3201e3d1eeb392f45df22f1a266c37263dbb1e3d079a4dca025e84da308260a500516031d27b398b9086cc030e1ae9828d218e909f20f4744df87bac3d9c86cc036c01c300e1c0e3f22df214580c8a861c043307b350d9086c90370838dc0c6c89e603160ea0c2634296d142c0ad7865f051a427e4436a22890749e35d116a2c9c14691eeec5b003e4a19788a4c1daa0a34862e0331104f9161e0b1f03b531671159c094602180f405375e8d36469ba1994199c06a606738a0bc22d41469129c3db4056b827f867e8852207bd215954195162a2c5d102cf0850f890cbd142e1eed073e0e8a8729432f4451845745858200a11f9104c0916039643cc828d315210cb8065e052306b911b0c8cce0333115e10e94421c6293bb98a2a5a15187d1e3b98458791535129c456d22b403dd80fc1073e0c748c870322039fc1d7705528ac68732039a81cf01d0d03560c74c55d22ad21908190c076082a90ea607ad01f020a55155d1d3e075a81b3047e431d3154482948b2702ca23b0823f218e9140e050483a90fff2108876e8f080899c77b30f960800851a47ff914b9102c045e074f83a980eb40eb7475d81d808a680755456d913091d1c84fc0763216460fcc15187fc63b98476322c3c0cc503661ffe452443a501d71843885461eb922c68747c146909f912ca1ffe451d478381f8984d285462259bd72823f218e91ffe45084593816501dfe07c007dd23efc129c450b42a30ff8c7ae487e04587819891d841f311db6c45187c5051a47ff91370898489ef227ca3bbc0f028f0e220583bdd129c0764427e113b83c4c1469841c894e227521cc81d0c44ec0737a1ca509f80745433101646071415186d0ed18a10de43d75ff191001161e4287023f218e989be8a07028241dca0e7a1988892b03560ac43c7a2262227bc898e420e44a702b6c15b444c85ff191001161e4287226621ee61475073d0cc408ba224ac0c8a1408f9687ff81e058817130e896512c615b63bde89768748077783c1c881644a462288764a25ba3aec890e886f88f144b22258b102584d28b1a1dbf062e88ed447c2243912b1129e0e578827047e431d23ffc89488a07028203d6885123d9a1ffe447a44a7112710a5c077a03e4111fc3e55124d1e1c0f8e03f4b10250cc40b0f04ff10fe4f66c2d79891485ba03e4a1988827c8b0f02c88cf703b5421bc7fce43bf83c5040047ff82058102e0e9f075ba1d801d8cc409433102c3e09f42b5c1ffe078103e0c20e83170ffc81ffe4459429703a9c0f580f7f03e0a3e1c1f1c094e222d2151815ae26fa1092215941ef4876a478da112010ac445e595c06a9577a42158657007984dfc2f7e84378f779ff1909a410de075688a5075403e29114476b43b5d0a348fff027e110f10e780eff03e003ee91f760fbf03e630791161e0b1e07d7b10f868783bf11e8b42a990142215a0ebd10e910de3e6e3c200fff21002899c84043bd620eea2c3c883e86ac46ada3579198e0cce0335033bc19f4066908ea021bc10ac04005747211f1119e04690d70212d901443d08304c1f4828d218e5143c04700e2c2ed010a4c84690312c17da1318f76877b413485af22dd91ab4866503420345812ee269a0a8cff9a77ad098e1ffe43fa42a310ff08806bd720eb90fff22002f5c875bd03498796b9065e9e877187ff8f5c873dc899e1fc50351a6043ffc87cc845e03a483a7c1d4c075a075ba3aec0ec007554763227f80b2241db20faa3ab90ac509d28268086f87af06c15dea213b87ff83ee984c61f82474e86f04378a1b241b2c0e370388838f9da543ffc1f3487bc03e701f300eac0f9f87893fe32107221bc1f3f0f2e0e830b2e7ae407ce03d701f30129c3c60456bc3bfa0eeb0efd0ac40ada21378f96858790eed1ece3d721eb7051a61c7a136409b409b70523814900a4243ad21d70ee600f5c0f9b87593b980f793b980eab439f4331025387730287f03cd23c7913fc1ece436607b350da422ba48853b9803be039bc0fa0bd7b44a70ee600f348f1e43e828ff409fc050a1ea5021587afe3d1e0a34c2d703aa81ef00f5c077c07cd839bc85b288ae04a702b7c86f00f97458f905f10cbc04fc1df88f458687811d4042b3d1b828d22bd886c4079a44dd90da10c5c0662190ea27bc09f20f474f672145012f426d18411051a60be22c9909f80709541db35b828d2266c86b6417c432f013f07a510c920a34863a4302018b80cc4321d44f7813e41e8e89bf0f6721b300db006e6037481bd80e18070e038b038fc1c8e04c8219290cbd142c0a5b428b019150c3820195b3d0f5900bf49ecd4433012d4362206ca431b2365813ce09e6027901bc5b68411f90c748917428a8296d142e064542d482d695f3a2cfa841a11fa0a34c17c427e02158c99c146985c042ed216f03d1d09f23d46029330bf885e4889b2188a331c19de08563787063946630343c0d180d1f03608716185b821d848b60263809c010ab4234819052aca8af70324029dd0e2c14690c7288cf0284023d919de8cc703460347c0d8204e01e1590ab847da121520060cf74a4d3d40828d218e513ec046a1e9f8149911ec8a0f0507033bd198e06c1216e0641823803d1d79a0968a85ad08fb467b81a01ea3c6bec7af705f2115cee6279a086cc037301ba40990050a1edda25987a924053331f0f7682f90401423f23ffc104e0414021c010f010f4048a0394039980e7c8740074381d1085508b0f215c21519eb9414690e708591058f01d191cee872a432f013f068829cf31e7201b010cd40cf6042b40d0a14fa1364129c0ad7177a10a857fc7099e0e8c89fe6ef9429a42b11099d7fc641f90e8d4294039d3099d7fc60746456d41f982a8109bd0a8c2560458d072a856bc1f9823f218e983c48a07028203dd90cc5078e1cdc075407ad01f000f9041e17fd53bd6028d309bd08bc0e9f03ad03aec0ec00755613a216441d8cc2071d1d051a4747309c0840e3b1a0ad507e68446421c2113a18b80cc44268443787cea133221bc39c509891f7e07cc42c8c1e4a101a2c3c0b220b1f0d7da16401f3e07ae1e9c0f4bc13fc09bf042b010d410cc1ecd436421b291b2e86ce4364836580d980d9e06cf8373c0ddc0dea070d01c501c6e072206eb0379c1c0c06d8037301bf81c7e0e26054f840b8846c0ad763f9051a427c83d1d7ab6098f1c908592408fcafdd445b0112971800a1602490daac52dc21bc0f9807d061053d7b828d219700cbc0a4602928ba558436886f0ead086f039c1084d161e1afb5e4e0253815aecf7283fa41ff83b30fff07cd22c69d8dc21be0694f6ed0a1409667ac342070a351ece43663d69827e3c779ff181f810cc48ede83c8886f1f3f0fff04378f9a83ef03efe0f243ffc1ecc87b603dcc1e484ff41f583a341cf87539038c3e4c18ba0ef4146914760520052306b91791806c146c321b11198e0cce0335019b819de0666033f413da0e9c1dd84a734b7a0e7a198a09f41598799101460cc5038e5101056a83a83dda0ad8f3b20cc5028e0a34865e82a92e8e44679bc084dd0f3b833134b7843787cca0e622c3c163607e903e503f3e0ad4100111f6851a574aa80a10d588d5b435723579198e0cce0334019a819de0cfe034a81a941af60cfa06c301a900cd211d420d0a237808e008db040d215b8090a84661747210688352139d0a4d051a431ca28d80a2004ec0fe421905191e18c2080088fb428d211f111ec8419040d21084832e8a1f22b11bf7447da14690c72a0284356235691ab68cc703328333819de069506bd81a4019f40d86029324040141c06415013848582353c8f85af217580c4c277e562e19060fa0c15f1d8da6d05137e06ac46ada3579198e0cce0335033bc19f4066982d911d408cdc161842b07b350ee48d9748ea01b3082c20e3f03d52f1ac200ef57a0a3484f97fc50ace0da401e810f2c84dc7ff1094e4569051a426c81368136c3fdb0f41051a432e0291835c88d8646670199882940fcf03f4c0e8a0a3221bc0f9cc1401dbf413e43b8a21bc82803e7e129c1c0a8191119b058d2a8784ff41068200223ed7938116c022d2116579a4891a0819283a8200a2d7d1ffe095702560256c1cb40e9603bc81e000f04878503c401044820a85e1208b8ffb10c5c066204ff10419161e0591058f81df10ecac0da1dfd085650f3051a44f78df550a34862e033110419163e0765427c81dd9137e04c64370a1b240de0071e6dc1094e81b740fe20810f4783c54198813fc094e04dfc0a38587903b881da051a43c5219787fc6343c1df881df1163c0765477f2f4a039e608567fdf37d642c88f5c83be503a50cc4ffb281ce094e7ff3094e04dfc05a8e0990cea0020ece84a7026fc6ef9032270d4071c5c3ca36581bbcc2ee137f03227f646d0608bc072803aaa253813fd002242fe1b220acd00721ffe3d3b1f3511d47fdf0fff07cd2ff8c3f24331c346499e81f3cc0090ee140c42051a14b81decef4e129e0eee03bd09e39ff3d02f850feee720a8c40ba07751002476750011816a1d961cae3fe51cbd078480050ad71e0b21b301b2e0dc60200a2d7d3d9a895702561015826342c5a000c1001163405351e77a11f134bc2a5e08028b5f6000101810a640a66039a83a980f88409342b10f0590d980dfa1e1e2159603a5023078c08ed6458d01ef10ad4284d782d05e1056b8f0590d980dfa071d0153818de863843de21854368286ac46ada3579198e0cce0335033bc0d3406a5067d019a480e637801ef70535203503df918b40f46476b22c68233611d47f61040042c403b5923360a9742a10206908d21b3d459785798200a2d7d77388957025602b5c0ecac05403be2ef790bc20b1a78c10bd777bd0a1a05f78996828d22d790c7289461e4e0f2947a56c034200a245b1198c866443332331c0cca0cce034a81a781ade06c5068b033e80d100d3b06c310068131c1075200dbcf885af219c919cc8674433aa331c0cca06680335033dc1a1e0d3a0360834f80d8c0d2e06bb02638803410751e7c230690bac0bea3a090589801d05d68007051a45af21718171c1c481e348526822d21165206a0440022081130844caab877c8f5020a348a46550f0512403f0b1a7ff73ffa1e302fecd15ae88221336fef2395287667ff03cee518eba3a0ef00f57133d03d6d20843c6042f0a1db9ff6bff782603fdb84378ffa9de9c100108143fe31cdf0400440b8ff8c3aac2c5c518e23ea1dec078a5ff1a87f829701ef17fc61f2a7d1e3bde7fc6fa3e0980feb67fb485467b590400447daf3bd08f888db046f239c8587bf21827f03ffc7f780ec603a281fa01f9c07e44457025380ee48b1a1dcc26d050d588d5b46af2331c199c066a0677833e80cd211d408cd8fefc7aba3fb00f55052a065f8f424f66ce9fdfd6c146916bc8639460f818400c2207a8427cbb3e858d3c729e77a233d0e6c146909f23d7d5d1d047e428d23ffc115c1ece436601b601b6e06de03730375c0dec0e3f141f0fe000fc20fc6073d83adc0edc8b1a1d3b8296d0a280a2e03d32245d09f2048c7f1d051a44fb23a99dcc26d050d588d5b46af2331c199c066a0677833e80cd2104648ea0466d0e1411f97e2e8a4e1fb7899ed163e3f6c03b3214303d9a8866048ba1b297ee08d96036a847582d43cf49f8f0fda576aa8b0f1dcc21785f19c100111f6bf58445f811801d740ebf020303a6d7eb28b0f1dcc26d057d8e86ac4a4d20b1856bbc16933da10010a348b0f058f8ee610bc23f3d473f01d08080a0730473b26d0508e006ac43572331c0cd00cef068d8215808f8a171451d011a809c0fb1e16bc86395f91afcbd183e0610030883ed9767c847002a40466d15fc922a0cc93f21423f27b350d9086ca4364836580dc206d50793214303974f36e1e9c07a80da0afb05119ef3be0a3484f9058d0ee610bc23e3302850f17823f218e914b6850e028a028bc145c0645448ba19181676048c1f83a178477308b0f4cf7051a533da2c3c163e3b985f7aafb4d09f2073007a701ea01d3607a54da0a6cf508ca049544470f17847da14690c728e8e039483b691d9e8ede03b806d051ab48d5b4332833380ce00681034201a400d500d8f067d03618090a86414d72011c40c4a05a1065722bfd0a841c3e10e4a14884efc100111f6bead445f811801d740ebf020303a6d7d8e3b1b4587a1db8da0a35690cca06840348070f9059c2c3c163e3b984da0a1ab11ab68d5e5e77a8734198e0cce033501e9519de0cfa0334811a423a8119b0e04047c9f51a396d3d9a86c846cd21b241b3606ee06ed81385f48421583d9a86c846cd21b241b3606ee071b8376c09c23e90079301e5016343b984da0a6f000f208b1f79e7061c41ad040045af23ffc129e04a90255025581cac072c03a401d281dde077a077f81e051e0c0f0703c303c38100e0b6e03c4a19887b7285e104ff0f98909b20ee64f67225380d9806f60f66a1b211b3486c906cd8f56c0ddc0ddb02708142841ac861c3de5051a4dd8022b8129c3deb1f2c21d9109f20eeb5eaf8ee69ef627b390d9806d803730375c0dec0e3f072701d910a34863a5f13a28e823a8867c433281a403d9a86c84364838dc7c720a5b428a028bc1dd6864544eda1870187e18da149c3dfd458f81df97c6633f81dd7097a023f27b350d9086c9037081319142c091744538e2d17216263e7c480eeb5ead8ee6823f214690c72bdfa4283029387bfa8b0f058f81df908e00a16048ba16a07bb48cc7068f81b043dec89da506026b90119e0510061f823d90c82a0d1033c219e50b30066506670337819fe06b90248a306917d4221a7b5a1cc012203c71852da28b808fc86d8048ba12303dec8cc70677899ed161e0b1f03bf211c0f5ecf79c3ba415880aca21dc59c78efa828d2876d161e0b1f03b221df97b7c3dd90775a287838e884700663833bcf5ec23ed08fc863a4f6721b300db00db7071f8f6f1149c0516028a81915122e8646024602cec3a089cb10242a331c08dc0cef047b21194092a888e1dcd051a451d198687732142821e4f342129c09fe1ed922c3c7b668ada6cf53dae1df507645ed683be91634085665610ada5bdf051a47ff818b80cbc05e51ecca1cb00e940eee077781de80f02878604a7014690ec884fc02c7026fd44ec2d790c72bd87460f8184018fc0c7f03a103afc0b6405b5063b831e87b1420f87731051a44db82b39eb8cf611115c20f677313d8007ff81db91db6f5ee115cf37a785408fa423e211a4e0443b5d129c076903b881ca81dbe0e8f1e45a2c3c115ce41a41f00c5e46bda35f9394a8cc70667010b9e43c1b600dcc0dd7037b06aa943f42d7d0c080b9b0bf5101409950f1e4f75bd5b84a707bac0f2c847e4285025987a940a5b428a87b350d908d97436481b301b9e06d803730245d0990088e693105143dd90966022484ca90cf0485834aa1a59198e0cce0663019e422d8f3a60d2aa86374fd051a44a33d2c84570ee611ffef4c2129c0fff07cd21f610aca3c8a1dcc22c583b742c683b7415987a563c861daf04307993051a42b302519e53c4751162e0cf74663835ec0c648631431083118fdbca0b0637c253878c08b1b0ecb0400447daba7411f4932b08f90b5e467ba33e9198e0cce06b7835ec1ab606314319230bc3f883a8516ed063a43642365d0d9206cc06f5038fc200e72de0800a02c16bd0e1a438721b240d980710038f038e916542d7916ec8bcf53ae86ac8453849e831c218e9137e23bb42030d5e4335087297474a0e514b4283150f10400428d225184252a20911f50cc64334a331c0cd40d7b06af213782f2bc78820022118e1f4100508fc8a5b42860e42c122e84c642d4010a18a141001799a23ee0a1409664bf90966098d04854222224bc106cf1861634f036794a2028794f3cb10fad051a42f086d050c6c86ac46af26fa11c6e871c4663819a809f206c906cb033bc0cd207a9436401bc01bbcdfee08fc86620637238dd1c7486c90366036b80e1c2878207f232808b63c2383562356d1abc8cc70667019a80ce40cfa0334bc90828d228ec0a400a460d722f2301b0c86c44667019a80ccc067e08b6268485af21720171c139a3878146a0b18f1821ffe07e107e33c8686633c749e3b26d050d588d5b46af2331c199c066a0339033e80cd2108777f70e7e03a122f582c73b1b858dbbfa9e2aa8ca0843c33e83536f0ee0b103b6a08fc86d8037b01c300e1c2110122f09fe04fd87aa847da14690c728a36028881448090aa7840c8321880a353bdd4803a38fd0d980d9778b5097a098d08ae1e2baee61deb47b357730a1fe0a34a3281e252149435c886c143622331c0cd40672033f2684831caf08d35368cf7433f286cc198e066a06b781b1101ac19783e841469144c05a1126f284b0f79040043388339c19f406b406b701ae408b29072134202fac0c18a0c305ffa20694204efde0c4a190619ec866a0360018c577f018ca0800842412ef063951940f061198e067206b789a110c1c867e50d982fa895dc33dc0d82ef9e0dec070e086722d6d08fc863a5343a440d196c7342080088fb456708d5922a222ab10b706e1908b488fe081902468692620b642110206908a4a0f30cc91a9b4d09051a432f3a8486239fd6847da121510fe10324457a1590229433bd19ec9ff00663819a80d8006324ff49fcd8389038e881c418e54d08a2b6365f0cef433ca331c199c0cf70673a6848e2904c684570ee6050fe3bd8443787559dcd8ef5510de1ef209fcef4a08e0c85e3d9e99ee0a34bba11dd92136409b4086f03cd23c790c749ecd43642365d1b34bba6436481b301b36045c0285025981b9e06ee06f5038fc1bb60a5b44cd228bc0a28064542708326906b4ee700a34886f07ad81f410cbc09bf056b83b5d10ac1ecd5751a365d0d9826874881a28bce6bcee7010de051a43e8213f076bc2b5d77d43e3c1f3ca5764feb0b5e431ca3ffc0a8c3b1b460f0307c0c200611063f81d081d0e0ebf03b083c3c0f700f8f07df01f981f8c894e04df81469768889ef02908291810ac051a5dae21dc109f83b76433107e8828d213f00fd085901db7215880aca2f9d0fab0ad717ce81f553d9a853503642365d2c168794436481b3017cc050a04b3091081b9e06e602640996828d2ed200ee084fc027c81fa10f509ecd43642365d0d9c86c90366036781c6e0e3f0713040b80c70a13318df051a433101fa109f81dc247fa3b3b03f42cd843b8411f14bc813ba163e077059b78fb684ff01dc110ac1ecd43642365d0d9c86c903660367866de0e37071f838981f6c902e058fa21b8200235ed198e0d07068f813f80a141eed080387bb10a2807a84e0c213b9084825da0a348b5e431ca3ffc752885ec05ed02f6c17bc0640073f01d001d74075e03c201ed40f880fbb03f2816c40b680c7b03f0a253875d884d9026d0291c0a480521079da3c9975f00ede442b3af582b1015946cce3e9e08008c1646b7a1ae5198e0cce0663019e41a6e88be75701bf9079daeb6175bc0ede48cdacf24198c8fce4663819881ade3abc0c19051a4523069f11ade8cc7066320a2828d2eb3513de0ede427e013e41f9c8f4e4331014503fd43c9a75940fce59e48ede8200219881dbcbabc0306235bd0d728cc706670331819ee0679069b84751117c15880aca33dc1a340fa7828d2266c7542865c032f028ec148c052507e72215813fc0ede5d518eaa0137e2def553905620306235bd198e1bb537db33f442b12aac8d3e235bd198e0d07034503b79262e851a451b827dc09f204d04d43097787ff8e4180fc40fc7073d81cf81d6e075c03c101ec81ecc07c207dd0e47c137ee9da4030474250e2a19a08028b5f425a812d142c4aa25c84c1a550d2c8cc706670331819ee067947530fff41a9047e45afa18e91ffe0856195803e9972cc0f3a42b48e710743208660f66a1db90d9086ca46cba1b3973be86c906cb01b301b3c09fe0370837a81bfe0709071b81b801bee0e06071781c980db00e3f07130e424507c102e052dae88574820636432701915187605c44300032dd0b540a16122f047e431d21810746a8c570315016040b040c070322a1585143640220c7485924e5b211f916be863a462b018a4195e065802e22151412fe053c02b0a1319116c05d208622125055b42d7d0c748c6f431c21938426606455ceda78585270293c0a52052a023f22d7d1ffe08660f66a1db90d9086ca46cba36690d9c86c906cb01b301b360d9e06ff81c241c6e0722036a8379c1c0c0e0f071781b601c7e0e0e07130e77d205c39e2445b0223c122e8518049d8836573d205c4430e018d917740bbe0ac30b5f430202ddc186c05f6060388774d84411f92188848673b9051a47ff8ba203f2440b9cebc2d7d16ee0ba704bf84c685afa18e973908516065b0196411ce0c6f431b230ec0c3c05c4456f016490a882c3a16be863a4322ae68c28cc146916be863a47ff827bc733e8a4e029501db909f804f903f221e9910cc04350f66a14540a2c1c6943642365d0d9c888f036481b301b3c0dff071b81c881c7e0e260322a40b80c38059e031b2c06cde84e639116e08b6028d23ffc3d9a876e43642365d09f806c9036601f911bd40e3f08622a0f8d53411f90a348b5f431d23ffc3d9a876e436421b291b2e86ce427e013e40d920d960366036780fc887a64368037a81c6e0726036c038fc1c4c3909141f040b811768a5b44478285c122e8645462b016a8196e863643001bde87ff87b350edc86c843652365d1b3486c906cb01b301b3606d00377037a81c6e0dbb06eb038d80db006e6071f8376c7212394a45278261c721a88b65a91047e431d2e480131e39281c86a22d8111e38b4048ba86fd09c20a2e026aa131012f6098606030191572688a56032604e8831d23ffc14b6864e15438a5200fc88636431c2316d160e0581093d051a47ff813f009f207e443d32a0f83554e2d20890e4360a348fff026c813681e748792442b07b35656006c846cba3e990d9206cc022401b400db03909022a815a445dc26180992135608fc84a504a3891784a702b5c715838ae1a310c8041ef607d6075703bec1ebe07d403e903d780e7404fe04df8e2c90cc4051a43020215810cc04350f66ad0b10d9086ca46cba1b39553886c906cb01b301b3c04f906cf81b400dc20dcf0377037a81c340714071b81c881bac0de706fb838181c5e06d8037301bf81c7e0e2603d22a9d0153e102e10ee29228716688b61c5a0e300098c897e02a28a9d855f411f916be863a430202598096a05fa022521711124c09271ac29bd3828a1ae19139afdd828d23eb90cbc085668cf0e4f19008eaf8200a11f90a3485501b3c227bc0a4205220523028dc6d0e3850420a8105808c408c604638122009120ebe03b1026fc0a34863a4747a13f009f20ec743a72198870b0b85d436601bd81c7e386a1c3ca2f58187604b5185da1bb91bbc86c906cb01bc00e3836d0431b2315813cc72de16be85c4438821c450d920d96037701bc470da09eb452da285cd8cc18e9149c051641dd063a44bf018b00bd204f6437821b240dc20e370263218d90c3809ce35630b5f46ef81bc80e2430bb61b70b5f5430a1b300de40712071d083c8205ca13a70888e6703bc83d68414e0f76433107b350d9086c906f5026fd1ddc2d7d0c74b82242e00170417be05f002f88321c0e820b7b028d2e0d850ce3f3e0cc409bf0f66a21980d9086ca46cba1b241b2c06cc0368037fc1c340df71c1281f69163ea10a15ec054510f41638828d22d7d0c74b7ea42e102e18184c0c27030a019080e8805be1bf6a19880ee284f903d4a7b3510cc06c843652365d0d920d96036601bb81c6e06d50378837dc1c0c0e2f036c0afcd0c6cb1fe057b013140988de46080084015bf9020b9084004be040d213d908d2874e0800882f19000206911be85c60a3487e9427e0771828d2df410cc40cbf03308df890f9484fc1dad0401423f218e96fa60645471fa1b301b2e37d7421e021e977a47b350a348765427e078a828d21f8109f83b6e08fc863a5be422c9c0b280e7a03c001f01a8bcdf000ed00765076b01ca810ac09bf1a2e34a0828d213f009f209bf1bba0ddf050b2a838142501b300dac0dc606ef81bc80df80e3a143e8a1505abc8e1a470f21b241b360e2e038f036986f0037a303c534a08200a2d7d0c749ecd44ab812b012b4095b020882dfc0eec84c65a608de4518b40c6e44f521870d58411f90c0805451bc30245d0a2a045402d4027a90ac28c56180f047e42430285808e804e8463304f68200a2d7d14cc0a6769130401423f2209c0828043c043d01d196bc222ee08028b5f5b82a14c814cc0a67073703a981eae041202de02df80f948f46458f83df910ac37101bad0dc8d220a317e5b8c211500d9206d408e908fb423f218e9149c0514028b014540f3286454323016706e58317e42ac222581bfe87004380a1b241b2c0d9b06d70386c0db80724048ba2d69355e9b29424602cfc08ca0be61b98a11b811be10894242a14e019ee8cc76d4f210b50b8a17f80cf29108182f047e43020223c116c091746d7a36581c0c0e2f359d371d09ce2dac90d923718445b3456859d0285835948a5b506d07008302037a81bfe0714052da1565142e050a0bf3047e438f238f90e4286c906cb036781bfe0e06036c8d1fdaa64100516beb6c71b4f2255c0958095b040f0104416f4078a43bb21640163e36ea1b682db810e3c8e3e4364836580dc206d50263211d10c68051513d506f05b64a1b24111e0da7037081bb811ae04c6431a84ea831d2db416db009ea462b01915142e183137b9063a4527014580a2a0645423a2187036021b5209ec84f44633818d0149c04c6524404e883782d1283794100508fc863a421e021e8087c081b040f81d1911768590058f81b410da286c906cb037d80e04071e037c81c01ac8c18e9273886c906f50386814b69ac716b5063a4527014584202275a1ffe0cef034d01a940d52047a42a6216680af82bba65942f9d03d5211f93d9a86c843652365d475e06c906cb01b300e120dbb070301b6068b49f5842d2816701674198f14728917828d210e01c9e0e57039901cd40e780e7f074301ca509f807454331026fc4af0be7611f6851a5b2e210e009080e4f072b81cc80e6a073c073f83a186cc884d9026d039791cb6845502240bbd17bec21580e52aae359fa219700a5806621a3387458200a11f96b80357f420a8105808bc046204630231c08c80488024481d401d7c07620207010406c868a570803a1c790d9206ee10698e97828d2d88c1d8e865e1b1881469137e36390747ad8d54a443a3d0a34919b5a1e213681d348e97422435d684df814696c4884da074d23a5d08aa0448045da1b451b2c0dde027f20d39a158e8f83170b6b46bd4b5fc04df8146913fc35e1045da3a3d10ac35d602af0a18515740e9a45ada1b3009b40e1a438401c481c7432c1036481614205c071e03aca18e118deaaae18098bde8426631b343a72150811bec05e0a348590058f83a3d685684d9026d03a6913fc0455045da1b410d9207101af5a2938145ec0ca6196c2e6137e35d41430a1b301bbe06fa071d027f841a6d6b60da086d246d321b240d980d9b038801c781c740e1e08171c14822a8d6cc45dc14690c748590058f83a3d647a84da074d23a5d08aa08bb436821b450d920d96038101c780e00201b1ac186458200a11f9104e0414021e021e810f6043e0245024580e82074404dfb59c8368236990d920d9b038f03878e714d6891b2c0e1b0e71240800e3cb4a90364837fc0e2834a50ab30700038a8d2940ab48559459b34a9845da1b410da286c906cb01c080e20071e037401c006b161cba68be859c05ab01915157cb5850a8b0b5f431d2d60c0c8ab58102e222d3c0c0015820b380bef0ab50bee04b389978200a146916beb521426c81368148e0524028e028f86ada853205330299c1eb407c003e281f216bdcd58d0e92077803bc81e000f0a085603b2ad19c54801e2a16be863a5a9c0d56117be05f002f9019100f3c8f274f67a3ae823f218e910ac354a4503814141e349ecd422401b210d920dcf35970917459d1aca8f66a1b211b2e86c9036601b401c7e2a1f08038d4e86a78a2ba07978d19c3d041e3068ce1e5a13fc23a15f39047e431d22c9c0b28059503ef03efc0f388791422402d7d08aa08bb436821b450d920d96038101c400e00056042ad21809018411f90c74b50f4593816500eb4078003d881f006a2c23af16b5065c033101f816878351048cd8edb94a40edb8200a23ed08fc86395a71227fc0a020502050303a780ef00f5703da03dbc120c063e042b01da169c6865c0295014b00cc4100743dd21c791c7c8e3f4390acff10d920d9603660367808aa06d006dd8365c0db208bb42230223c105c910d122f342b694134cb432e014a80a580662065f8198410ac063a5a69a1d241d3e0ea6075d81d80f774d34568c63dda699eae6f1dad34cd5a338fcf9a33810d5734c215868fa34bf43a483a7c1d4c0ebb03b00ab8d68563a3a1376b59640741fa608fc863a5a5aa281c0a08077907ad03dd9137e09fe3dd934911a56ad0ac1dbe077103b281dc90b20d10a6954b4a05543876584dfb4a38200a2d7d107e210014f71093089490cb85afad26d0b82047e4f66a365d475e06cc50ad349743b2a2b7d696414302654ab8d0ee287e956f82d2c82002d2205af4100516be8a66053381f140f900ed65a158ba91a41c2b1c46743019119f08bdc54d411f950fa2854048ba11500b502afa0802851a45afa18b80cbc34641a360d1a514cc0a67075301f140f900412076b26b251376ba1668560edf04dfb46084dfb4679a32ad5e821a821994fa411559c5c3a7c52901da645ea85650e73076568bb0b5f5757855883b883b586594d1665f3a2c9a5f3a086614ed8772823f218e916ac059c19c7238190e088d9606cd836bc1c7c0dbe230d06c9036601b400df00dff070d0431114f6ade2137ebe760c7286324318a84dd185c844668700b5e4334a4dc4ddcc2d79198c86694663819a81ade0d7b06af018c50c649fc402e492e29900876c847da14690c72b3f444ff814040a040a06039883a780ea00eee03bc03d581eae07b107b381ed01edc0f6f0483018f81eb6b3f903dd219786800919b4663219a5137e28930663819a81ebc8d6f06bd835785efc06324797a30bc29f6539a65600f5e59fe226ed7bf43cbd34f0153f29cd059067ef047013b509bf14498be747af4100167b8840c04a7839580e940eef03bd03bfc1e0c0f0703c303c381dee89bf19efa16405f3a0efa42b282159307c14690f12865e4cf30b5e431cace9d16de05b802f602f6817b60e7e075d01d780f6a07c407dd816d018f60f9b59e48ceec7e7414690cbc21450d3e235bd0d728cc70667033181aee067906bf0466c34da18c6163e07d959d786fe467620fa7554e215942336a5770c190550042b2af099d5215941f4e885604dfaaf08306242682336bbbe080088fb59bea10200874087607278395c0e640735039e039fc0e840e86117aa39bd0aca073944df8ce1810ac2f7e072f2ce310b20be7616ac0555157d1a440e8b0e1e56a1a366c088c0da61177051a451d86b91181e06c243328345809a42f7e1cbd0b5e431cacd6d0b720c1f0308018441d7e0f9e59b081fa1163e0fb6442b01001555c3366040d2237c0a840afe46a7ac044354411a40a70057850e2a5464352c100111f6851a432f083f126d2a4fa0a34b261197681d540f5c07cc03e703e7c0ef8075603de01f410cbc09bf197a821585d468455198f821980802847e431d2ccc9090c3334436481b201bf60702038f06af4105c8a9f100d819151176883e050d93c183680bf7845dc1005665486c906cf81b401176841e197d844a823f236b81bec0dfb03810245d153e05a8051702af965b2cbe20802847e431d22d58661486c906d7037d81bf60702038f088c9153e201b030102af90c8a842902a2a2cec160cb4d60802847e46cf81b401176841e04938112965f6884f0f66a365d47ee86cc05279ab78200a20b909fc8fde16bea23255298abe9965021585d4684551587211185a862d5b3d9b32e21972acb9c65c68ef603d632da83a483a7d96d41e281eeccb6a65bc146a0a348ebb07c383f3d0cbc294848cda721995f4215996c42c189ce4cac0656ab271028d2cb250a5c0ea707bf83e380f92865e195c06fe0655e8b36657f2a8714a401f281d8e07e903f00c9dd166ccb02105eba1e137e2dfa3d9b0cc649b88331c24cc8d7b195b863284cd9a4485af216c097d414691ef40fae4757019794a4415416c3c100111f6847e428d22d790c72b277452f0297c0f92854c432f09fed0d348d37434e22b1c0aca1a4d0663833380cd00f7a467b8343c0d1406c1034b019e81afe11d40318a18c911f4847c430a830b8119e06414242a1948144c0ca6024b07fd9125e0c17428302f98131c13b802690245d137e07984447ab0e95438c9cc5b0e29481f5d294804dfad288200223ed16bc8817045f022fc1d8ca17710b8a33bd19ec9ff00663819a80d5806c022c30400447da18e50c5c0590058f8c8f5102e08be045f8118411fe048103aaa1d6110ac217150bb233bd0cf08ac702b28331c0cca0d4f06ab01a9842be8a8e057724ef1191e15e208d221c40234814e0577410010a348b5e590ea297814be053107bba1ef9644c893f08ea233dd0cf88cc7033281a680d500d5702a622a5908f00ac742bf0856047da15310d34869c4663819a019ee067a4fe9085663f90455028a3139874d211540a28c32e080088fb4360a1b091b0c86c4466381994199c066a067781a401a34067e047b211a4119e046a0e0f2121509c0042138d905654ac10465025a04ea84bd014504f54100508fc863a58ec8c74d164e059402ca83ad80f0007c003e623ebd16b4aa8715570c3c061ec0e1a470da6d190d920d9602b281b200e0007d244df8c6cd08400542041721531088c05340ab1075103bc83d68137e09fe0f75a3bb85afa18e9635685c002f882dec0f9c87da55570c04c61e030f6154386d190aca07d444df82d7963668420046f815080a988534053782dd963688896022a8213909721e7a21ecc6c20800881a4417ae3d98bf222ed0a8a86d043648df697b6826fc550e311958d101d641dfc0fb707bf3008820022d7916beaaae18098c3c010348420046f81508512609fe187b015310a680a6f05bb2c6350b840762168387d68200a2d7d622e8a66053382e1c0ea805bc07bdac5d40f329105025c8c5f9112c213a117686d04368a1b241b2c0702038002af916ac156208aa316745170c5b90d9206d0088288bb823f236b80e040917455fa269c09a8b30e6272315b052da37a91bdc86c906cd81b501b4c0475045da6afc9ce411f90c083141436481b401bfe0714045dac494357e044802fc82abd16ac0abe47032381d0e088d9603660366c1b5e06d606df0245d08ea127a0c7486d4038101c7808ea201b09ce2286c322c25e862400a5b428501810624486c906ff81c50624a05f90557a2d58157c8e064382a36581b3c06e50376287e831d21670193e2abe0dc806ea50fd0dea46f721b241b3606e40375036996a4c3e7c0f7804004200a11f916bcb00d420a81188118c08c7020701040121c075643acaaab8103488df02a10a24c13fc0eaf58098c30161dc8896022a821391d3484b9187802dd914de054c434d21a71198e0668067b819e943cc146937d2873616be863a586a8c3650a2c2dad045da1b410da286c906cb01bc00e20071e0380039180c8a859c180d8171112fc874a14b68dee46cd8369982e418e9149c2dad045da1b410d9206f0038f027ad142e6be612f404f4437821bc50de486c906cb01b300da006e506ebad4983a72c05c60f0309956d6b0b9825a830ec27542d7d0c7488bb436821b450da48da64364836580d980d9b06fb01c080e20071a038f01c940df20700071d037b8205c0a5b583fa2ddc0a8a309b0322a316c0c9c18da169e0c060ac30b5f56d6822ed0da086d14369236990d920d9603660366c1b7e0702038801c780e4a06f90380037181bdc102e052dac1fd16ee097f025a84c685afa18e90b888a7b08a801915169e45ce16bc850e05270c1841d34896f16d6822ed0da086c906f3037d80e0405195076215150ba804e20e2c26fdc198e0b76434d2b6a85178c16d0e2086c903680b6b445dc2d7d0c74902e181921120608a8b771823a1b240e34071e062d819150b380c3602fb019450c6c8e4646cb071c8377012d44e7c2d7d0c7485c444bd81808606886c90377013a50c380645471f21c811b2c0d9b06eb0373907f41b900dd483fa16be863a445da1b410da286c906cb01b900dd4071e037c81c001c8c064542ce0c06c0b888a7b04bd81808156c89ae45f7898f88b7017d855b42b1c4674abca112c04550427225bc74d419b119b48cc70332833bc0cf8a1e66010877c554e2aa1c0aa0b4b20800af9d154e03e5d555c081a4210027f85faea3af17cf011f93d9a86c843652365d0d9c86c906cb01b301b3c0dcf0377037a81c2e0714071b81c881bce06d80373038fc1c4c248a08170bf755fbc091742d40145416b4a10c14b7088e1e3d047e431d24311090c2f3a0d598b5a823f28ebc3d9a8435036421b291b2e86ce4364836580d980d9e06cf81b841b9e06ee06f501c501c6e0722036a81b801bce0e06036c01b980dfc0e3f0713011d449140a9f08170be785f6410c442432f3e823f222d85f5a0a5b44931ab7823f22d7d5f1c04c657d081129122e896702d4017110ac08bbb157d047e42430249d7c7c115577e427f8475e0b5f4f66a10d40d908d97436721b240d980d9e036801be01bfebe1e35f4146616be897f42ef02efc213a056142d40519836c03898205c220757bf8431156f085d114f72c9e08fd04550f66a10d45a86b56e0a3485250d7221b051b0c86c44663833380cd40cef0333044f50cfca31e105e2e8707cf81df00eac07bc177483e5d1f2c84691543829d85dde2e8e04df827f80802847e5795a1150114c0455041721b210d948d97436721b241b2c06cc06cf0373c0ddc0dea070d01c501c6e072206f381b600dcc0e3f07130245d0990102e045b0bce816b4849410718f1e831d21810169e0b560322a286c14b69acb0d94a18700a3285fa431b213c835ea13a25dfa0a9f177e01e6916bc86040f66a21980d9086ca46cba1b390d920d960366036780dc20e3706fb838181c5e0e3f0713040b85e1c0abf455f22fd8169ebbc616bc8b5f431d215150ba80bbf05dd82ef816ec84c642b0218d90be804ae05a781854213680023d9e1bfa3d9aa3f71e3d09fe10ee240b91c4c8d9e03671ecd82960401d480c22ee182ea0fd180f0d6f435ca331c199c0cf7033ca879823f218e95d348662176f22c9c0b280e7a075b01e000f80ba8a0802847e57632209c0828043c043d012280e820744039c2bb44137e22ee0da086d246d321b240d980d9b038801c781c740e1e04ff1be5843781eb80f9c0f9f03be01d580f7809bf0f66a1b211b2e86c9036601b401b9e0e1a036c01b985d4c0b5a5756a89cd116cb56e14f685d10ab5047e426403c79089008bb449d0883448bc2ce856f23c7a111e438234881e6a0f988b5a470d21b240d909fd608d2154517472e9482348aa1c2a8a2e8e174a021bc3e842d790c648c2f061702dd94030545e0d588d5b46638333819de0cfa2a2b065e348905461543ae84822aad6d84df8b8f50a540662065f819845ca4ae7b54a40f768200a11f90c74ae6f1737210f010f4091603a081d101176a4060c8b29480f952e231735aa5203f04b6b052900401423f218e90f1407e90322a1c791c7c8e3f4390a1b241b2c06cc06cf01b401b760d97036c820b9114c084f045da223cd5a410055b0e2d8f075781f581ef607d207d72b8240fa810075458038f90e4087d146cb0366c0b4a0e0606ff0b6256c342d7d0c74ae2242e0017040be005f103a083af85c642d870fa905500234814e05a1e2d0e03cf223e908aa067a433401a700a98853e055fa7fe07034a5207e7c100508fcadfd420a010f010f4043e0245024580e8808bb436821b451b4c86c906cb0366c0e04071e037c81c001c3c2e0957040a5203a34b61c39d415400c749ce242c80b43c1cbea01b0322a16700ab4ad440ab12dec56f6a154168741b211b2e86c9036601b400db40dff070d01b601c7ea242166cb58242a6102e43b92d875a1d0401423f2b6ad082a04160244012240ec42de216c38eaf85af22d7d0c74855016d6211a40a702b41047d23a6919de867a422a8331c0cd006ac034e015310a7c2dad045da1b410da28da64364836581b3606ea038101c401c4e071e07230387855101ce243aca150416ec85c502e223a5d0c04097b084e840b80ac284d84322a178116ac0a4e0633912782240e9794a40ec78200a11f90c74ad9a4593816500b2a078003e002d691c3486c9036401c08105c88a602148abe96c721de41eb42d334200a2198105c86c84364837a813fc8eee5b0e3d7e5b082d87077d81f581ef6aa36114c0429406705654ceb289314fa0fae8200a2d7d0aa02d4642990299814ce07c815a081e6508aa1105045da1b410da286c906cb036b80e04071e038002af942c615625abca859542a0b4f90d980abe436b016a0d8dc115409aa88bb45270223ce85c1640475e16ba08fc85ae4e74a855823f218e90d908d97436481b300da006d80373038fc1176a2ba04478263c122ea1bf42d403019019422ed09aa8448131f0adf1683ad3382fb0a7b8200a38695a7c86c904279083823f238691c3c86c906cd836b81b4c08bb44478245d145c4e7215be1bb542b28a5200f940f7607d72b41c0f1407e911fe8b4340fb888660f66a1b210d948d97541c213f80d920d9603660169434ba06d006ff838681b760e06165a22d6956f0059c1472a293906ccad055780146a15ec1ecd43642a0e10d920709164d04004200a11f916bc8b5f4331027f8086a086615e30b120593eaaae0df40206911be0542023e233bd0cf08679433d285b9198e06650667019a0158e066c066f8353c1aac0d67035c81a700a988534053782dd956d22caa424b0b2d03d9a89570256025680f100eea422a8b30c122e8dae46d7aa1f50d920d96037083758098c89ae426aa18d417ec0c0605270305d17cc4ee2111e0b3a045da1b410da28da64364836581b3606ea038003878135c9aca455d8b5a823f21b211b2e86c9036601b401bfe0e1a036c0ade048bc2d790c728fff0228821390bb005da060ba2bfd0b488c7617d72c9c57ff088f055716338200a2d7d12ae04ac04ad0256c0f100efe458f8a165509406cc06e30377c0de4070603840131915bc2c7e07752aa2108aa0e1e426aa366c149c0da60e85a223c45dc11f958e88465162b22d380b4c04ea4d7423198142c8702080088fa4677a19e10cf2867a466381994199c06680663035180d5806a606b381ae40d38081a42b70b17420ea0c17505c8beb8200229bc0a98a1c54423810980c347ffe0a3484650235013a935d08c660527027a80b0c877642360287838b0949a08f90401423f2146916be863a449f8128423a89089467ba19f119f48cc703328333819de069a068b01a400d500d57068d0356c55e42be94232811a808ec2a6c02700affd12ae04ac04ad81e2016fe0efe458f816945510a8594e748a1501c3486cc0364837181bbe06f2037e01c180e10071e03928131935d084ea456f02938142e0a160633016190c8a9fbf448ba27a80938115e05fb01dd91dd4896f418f0401441721b211b2e86c9036601b401b9e0e1a036c01b981c7eafc61f6e8b1f407528b8153a0a2e90f20899b0224025980a1442e608008401489e885c53810042502120153114de2bc715e9820b90d908d97436481b300da00e1a036c038fc51702a745175040145afa12b012b40788077523bf90eec8455058f814505094135620ea540a0800851a4201011a40a702bb442508475119ee8cfa46638333819de069a035281aa40ccc0d4756e30b5e431ca23e9376aab410677a19e10cf2867a45638331c0cca0cce0334034bc1a8c06ac03530359c0d72069c02a62ae540adc0a8742bc22bb90b600baf064782fac60bc100516bc8b5f42a082dd90b8a2b73041721b211b2e86ce436481b301b3c06d0037c037fc1c3406e60713029ec56f02b7903ca83c59131e05c4430121bf822410c4844782ce8359488bb42af0b5a8200aa8ec5afc18e51ffe0469029c023dd379e056e378d0a6f0a990400447da146916bc86394df40aab8103488df02a1011f119de8678433ca19e9198e06650667019a019ee0d0f03450337819fe06b9034e02638110c054c453782dd920ea04b9060ba6a193a08864a03248144435981216080088fb428d22d790c7284020234814e011f495fa0677a19e10cf2867a466381994199c0668066f833dc1a1e068a03560335c19bc0d26035301a580d38054c44c70ac4016ecab160242a221c0a22083b429322e5c12be0509464b0579847da23f8113e200742cc018682bcc2d79175e691a08fc863a422a822ed0da086d246d321b240d980d9b06d7037d80e04071e0392838581c3c1ce245932169416b48b3a02ce0245d0c8a8a2e08b9845789ce42b1c0a802a6a0a348b5e431ca2f6817b6078403f2816c40b682ae2426d03ced512c3c9a50707b360a348b5f431d2aa9d0cb8065e051d814941f9c89fe0f66a1b210d948d97436729a2d0d920d96036603678163e06d0070d038180db00e3f071301f65205c2aae1103aaadd08d208fa4677a331c19ee0f26550402fbc17dc21e34dee864582002206911be047c4677a331c37da0f3b515d0f2686632aaac3334a4283064331c199c0cef067d28798200223ed182ea14506b7a1ae5198e0cce0663033dc0cf2495e0a34aa9542b288efd4ac085250523a14587d383bec0fac2a871546aaa3852ea3eba0c5ca94652900fae43310a9e53d9e1b62163e4102080088fb428d2149435c886c146c321b11198e0cce0335033bc0ccc067e24af297507d727b3d538c2afd169e301e08fc863a458f9fd0837301ba40dfc0e07054faa6982a10857d0ae415321e3e89fe0f66a1b290d9c8d9606cf037dc1c4c102e10ee22c7c08fc8b5f44330922854a40917422a016a0157c856045dd8545887a220d828d21368148e051c051f0a9101e6c8fae477d81f581e3e866204ff245c952001e280f40a8960f2d040145afa1988544e1ecd44ab812b012b40eea4773a11205466a8971b5d047e515d21b410da286c906cb01ba80dd004ca452701430397413560d908d97436481b300da00e1a036c0a8751e7ea2ba0f2b2838458f8a2e95430a13b19ef08fb423f2a1e50cf08665067f8a82016b48596059d0245d092c048544678124510fc431211f6847e459f8a17908fc84960d6ca245d112c10f41177047e431d22c9c0b28078003f027b350cc406c8484f8b5a823f218e90c5c2887056f8a76d164e0595077f81e001efe0fbb07df07b35512606c843e921b240f2286f806ff811200ab4855845f70a7b828d22d7d0c74a9c642e0817b017be05f002f9039fc1d760f0707c381f981dbe9ecd427e0a5211b2e84da036623bd94700a70853248786513b0400447da11f916bc8639431d2297814be073403a903bd81f0c07c607c701da90a989ecd434d21a710d908d974663819a00d9206cc067b81b040cf40d7f070d01b601c7e11d4047d211f10c6490070467830b8090a8641424b011b80ca4091743df2191516767d620800a98043a103afc41f8877046bda1b012a8a8cc70335011a4119e0cc6067b833d8206ea93210350b5e431caa40d529e297545ed839f81d740fa742b2887451dfc11f90a34863a544983ab81df607d6039c8a5213d9a84da03642365d1b348f36478fa1b240d980d9b10168373c0ddc0dea036c038fc1bb604fe04b30401c14b68a2e028a028bc122e84e10322a43d041d213a2528c1ecd46cba1b301c7e28b80803a91a82002a50047dc100516be895704ad0395c0e92a49e5262063246bda1b012a8a8cc70335011a4119e0cc6067b833d81034848548ea1afe8200223ed185c0c2f100c0499926e2151748e8049549b043b9d089028c6427f014280c2a04ca431921ba52a8a86cc02328377cd74411f90c7486c843652365d507086c906cb01b300e120e1a06dd838180db00e3f14760b2686b7a1ae5198e0cce0663033dc0cf28e8a08fc863a43b881d941dbc1ecd544981b210d948d9743b621b241b2c06cc142ca1c241c340dbb070301b601c7e0b26480387d6116ac0b3a02ce0245d0c8a85180862211500aaa049e45830abe828d213f009f4076a03b881d940ec80ede03b807b35512606c846cba1db10d9206cc142ca1c241c340e3f05932401c15ec1f58459d1a9791cf847c8200a2d7d12ae095a04ad83b9d09fc20d64285011201bbea3aa09950f37515d079085afa18e9170c0c26030a01e553d9a84fe50b928a646bda1b012a8a8cc703350331819ee0cf611cf93548319218c50c420c460fdb8499923a812fa44cd993384a783bfc1e0e0f0e03b228ff533cc1b2513a47b350d9086c944eb055002b288bd52b042d6908fc85a8048ba223c11769aaf42af015e8d6542c3c0b1c202f476f81dc41db607654411086f0f5d086f0ef9098f09ab06d94e74a36780e42401e23a884e608fc863a436c01c3820768b2702ca0b5785af218e51af68d7e4663833380d5806c1035c88c5060dc13f076fc18c9185c0c2f41b70cc70663116c8387038fc200e738a090a85a8386b06c8436481bb906b438fd42bc86e44174401d415c1b6081fc40f45adc1c091c0c86c906cb038681c7c738a37bc18e20d980dfa05eb854e8375237590d920d96070d036bc1c7c88d21ffe1dba08fc86d80387085542d7418e90cc00cbe0c8b1987200f18f008f3278c46cba5a210d9806d8071f8858c8674a09c7bd41b301b2e9e3211f6891f048d0aee83161bde836c01c381c7e2233219d26f013f901da910de0f77540da6b910d828cc7034d02c6810ac2a5e11f68b1a13fd81f2510ac1ecd454ba1b211b2e869a469b21b240d980cc70332838680db00cf706a7833781a7c06a613fb88831090a8596056b888a516b48b1f059f89fe03df4146909f805e54249046e0afd08cf05978aee909e8401847d26b7c23e4100511f6851a455b89e3d161e27cf42c882c780f9287be43b5221584f02065e027e09e601e36a7ad021a021b80f30a7b7041721b211b2e86c90366037a80db027cd53e18331c090a869e4ddf0f7753c1277b831ca353c0d8206414329018843d788afe428a011c03d1411f9092c046e048ba11f10a180cef452da331c0a280d4f0e4387a2847da33dd0cf88cc70332819c819de0670022ca979423e49aad19ee867c467da331c0cca06680339033bc0d2a069e06b781a101a2c0689022ca11f14e4e898e0238025dce54c217c0bcc17390e3c873cc399e26cf4260a1884feec9e2d0ad4268b13af840187bba13004f0c2783137ca6ff93c12771831485c482cc8c9787bba10c03b542cb8185c277d4d52057685f502cb82a943ddd4cea8a9742f2834dd0f928cce058f8339c40706ebe156e27654d7221b050d888cc7033501a680cfc276613788f7782b526c58200a9d701eee8bd702b5070480868086e105d0cc70d630546137c823ed0a348639538f89cfd0ce48ce6433a219d5198e06650334019a819ee06b50360834f81a5c0d760320a2fa818348aa742a922ffd08820c962f3708fb428d218e508b2845a422089c55198e0cf7035a81b044cfc048545ff8190509340bea060d21ae10d7486650334034f81a5c9a1a0c72867c433f219940cd406b6036209a50320c18e50ca40c76137a0116508b48441078da9c51198e069a4de308fb467b8341c1a3e26ab10c80121512ec092f138021b300e240e3a0817031bd4ddc0c3f0dd7a277c18b41e8a4dbe7af20a3487c9432f017944248858e0ed526f503e4a17940b1899d64dda8ce74667034dc4ddc2a5e09bc3c6e08828bda16341daa0a34845a443f03c6d09bc076a427c81e8912cc050a12f7097f10d9806e6217508fb467b8353c4cfc048543cc224bc126c21b7428a016940f4487be4312858084b3014292f7418e50c82a6ab0360a1b09198e066506b781ad817fe306e11f686c143612331c0cca0672033801aa008b2a67e0229224bc126c0f1b43cc213704d6286cc038706641343c1c484194a1381111830fc0b001efa11f6851a431ca99f90ce48ce6433a2331c0cca0668068781b041a7c0d2e0320a14480a4c898e1003a226c090a844102480aa6828d218e518ec0bea02a923069192c0bff44cf052686cba5a210d980b4f10e0910382a9232582934100111f68459422d21100088271d611f690350852045a836c23c2856da13f820022d7909501fae0f130400428d22d791ffe260f42970297814be0530029881cd80ea40ea7077b03d580f580f7f03e0a3e1c1f1c0404040782a6d0d348d36469ba1a71198e06650667019a00cec0d4f0360833781a7c06b9033d035fc35c8262f426c81368136e0a47029081e611e36894e027f0917411f6863943e4a18c50c64876a423e223e94c64064143108188808e488fe0221015d0553418e517d40c8f0aa506394d2fa81e117d40bf6078da190520480655065301e6115f604dc03df216940a34894e0d5282b5c446486c90368038681176887e05532165816b4866203e4a1da909f8849208008b5e47ff89695129e04a80254825580e58074803a503bb81dde077a077f81e051e0e0f0e0dd825e38200a2d7d1b2e0dc60389040b8098c84be04bf020b90b88841e041f030ec860425e80a280a5b46f521bd90d9206cc038803718820c24bc229444a8677c1469129c25db44f78295c13fc0789432f25d0920c014694b9e07894f66a365d0ec886cc027e038fc200e7eba3f5c1d920cc406394f66a1b210d9c87644364836780dc206ee0713014d4205c0a9b434d21a71198e0668067b81b040cf411d412d90582d17d40ee64320a869c48841dd20a3485210773223e908ca08cf0f7b0259841a6850a0775a131909e27bb20a348fff12b003adc0f64238712c5217d00a6c0a9b434d234d90d388cc70332819a01a7406c1066f034f80cf41ae4126a2291c0a42256f12bf10a692c103ffc0edca34d428d28c79148e0521477f051a465d032ec0a4895b611f68fff03b7223e9376a091a0885059047f113621adf06c846cba1b240d980e1a036c22298597256e855b8a9e830d0c97820022d790c728641519401b051b0c8cc7066701a681ab60a9b51c58a9a847da14690c72a43f44ff814000a020a06073303a780ea0077807ab81ec40f680f6f0240024180c7c24ed44db8952509bc1e324a66853603b4210010a34843004a30935115368a46034d234dd0d38a0450663833380cd00cc60673819e810349c1908b5051a43b4210c0128c252c44f78291928ec1001469a869a469ba1a71198e0cce03340331819ce067a089ba116908f8844031e1051a50b701e3149ea84fc027c81ee90f428662028502598469a840045af21a691a6e8cc70667033181a9e0d560356035dc19ce06b905bb244dd08b4860e42ea021f808800be6040d22669372406e943d821b30163e86460a348526434aa1a59198e0cce0663034dd18041469129c09bf12438215849a607ba432f093500ed0851a427e08d3516bc869a469ba1a71198e0cce033401ab00d720d7f05bb24c9060dc14d8b174198813fc1ecd421a81b211b2e8d9a436728e840d9206cc06cd836780df00e1a036c01b980dfc0e3f0707038980a6a0a7a054f82b78205c0a9b47eb23f790d348ffa066383fdc1a740d5603fc83fb8156e063a47ff82a780b480ad71114a3f5d0fd8a48a03f521fc10fe287f247f323f9d0fe88fea47f581fd91fb48fef43fc01fe91fec07fc43f723fed169e0b5603ff219151fb68ffe030e015c07efc13214884263e3908377a0a3484da0523814900a420f2f43c621da110ac246d44ff01ee90a6a0a9b434d234d90d388cc70332819a01a740cde069f019e81afe245b11f50535054da1a691a6c869c4663819940cd00d3a066f034f80cf40d7f047d2916c0f74866212211ecd8319215d0185e0469122a81108842c100116bc8fff119721a690d388cc70334033180d400d560356019e810348b76423e2237c08440b47424d0ad7022aa3f791d09ecd8200223ed0a348b5e431ca9051117c08bf024083a3942ee24194523814700a4208f64677a19e50cf48cc70667019a01aac06ac0360836380d72069c042b02a6d1534853605bb22ebc0bb220ac060b232b9052c21590bb46b910d828cc7034d234d842b01469473284d9026d0291c0a48052104a708ff10cc4240751b68f769202a3e68cc386d091f388fe81f9e07e903a301f800f94078a0f76900791f2a27f91f443b1d47ce3a3e34ce7b3608fc86c843652365d0d920d96036601b401c0c06d8037f022ed153e088e100da1b591dfa3e691b6236b91b6877291e208f04478023db11ee08efc0e540771076da3da91df876991df8edf8f66a11f90d9086ca46cba1b241b2c06cc0368038180db006fe054f88efc1d9c8766456b81154403608bb4f5e222390da48efc747c7ba871bc1c39114c8efc3b2c3b590a6a23681537079e51d70f27823f218e9140e050414b7047e431d22c9c0b280e7a03c001f000b589eea1c3506e910dfa1430111c13320d981ba608f8a3a611f5097a430f0400447da233808d04caa473611f21b2e9afc46b90400447da237c97ec4bec40d4100146bc23ee08008b5e519408e2135c886c146c32331c199c069a06ad82a6d15348536053702dd9150c206a463c8d360800851a44db88ca0210e237b118f08d5915368a9a45370211c40d414690a4a1ae44360a1b11198e066a033901a680cfc045a454d21104088042e2469aa31116bd0a9b5180214d91a5c100111f6869a434e2331c0cd00cc6067b819e808f888fa4dda932b836421b390d920d9e071b8389919048d3135368cf7467d2331c199c069a06b78356d06e414d454dc8aac22cc2d79198c86664334a331c199c066a06b7835ec1b0c0d5e0318a8c145bb48ced41d08be7411d119b4665069a469ba81e1198e0cce035601b040d72810208008a9b454d214e4d66c100116bc8a9b454d214d814dc8be2411c8bea031ca199941e8a088466702fdd051c1640205c886616bc8639434d234dd40f08cc7066701ab00d8206b90307217d017d4811e0d348d37434e2331c199c0668035601b040d720d7f0318a8be516bc863945d701880414a305a0800919b054da2a690a6c0a6e0a50881a90bf0b7682a0029fc80d42cbc5534100111f6851a47ff8102408140438021d021d809080e4f072b81cc80e6a073c073da39fc1d0c22b9426c813681cbc8e5b44a7021bc3d9a8866036421b291b2e86c906cb01b300da00e1a06dd837dc1c0c06d8037f038fc200e0ad74593102e443722ba054f811f908aa2229445da8374122e8a2e02d4012790ac08abe4583018082a2c1121139c253810ac22a145690bea10d286418f66a1b211b2e86c90366038680db00e3f0803a22983392339d0cea9b2f4663833380cd406ac069b835d9047c1469161e072951482197835c887454360a36190b220b1f0663833381cde8e76434d0356cda34899d451607454331026fd14548595137c89c9450c074550b2a267831ca16441cde8a6f0b170582d3d9a8739504b02f9c0d908ada0320a86801cb686c9072f211200da004551177226f03a2a27f912e4146909f820db5060a7721198e06c11133021bc737c2d7944be2078060da2a690d7285d935830b5e505082ebcd2fc2d790b220b1f0737a39d94472a24205f30306d15ae1ecd4367236781c4c102e112302dd90d588cc7034d02a6d0a6a890e16bc8baf10430881c39cc2d791ade86b94663833380d580d3705bb2150454d42d790c1c9a5f46b7a15048a1416b942c62d6e1bf60702054f8560854d22a6d11f4847c441d0109440d411f915ae0b5b45a7816a04382245e0b4a0b5b470d21c390d9206cc038f038e818dea2170c710c6f5109863885afa18e90c540c57425f0b5f431d230e8186e05c44314864582861acb8200214d4203a2a9a11be47923f787b3608fc863a4f66a21980d9086ca46cba70490d920d96036602c7c0da00dff070d037dc1c0c06d8071f887a0122e90c442d40115016b4a1e342ce015540c8a8abe43000545859d0223c16b4855a42af08bb823f22d69167409174862211500aaa158238247b363d9a8ad7382520a5183508fb467b81a00090a88db126f046c42e3062c09ed051a4523847513634306e1abc9bc04335019a48cdc18e517f606550228093782bc223e939c61a9a11b611f239b418ea435e245e08fc86d806eb8245d145c08a7135f06ce4d5f05c490c3228b8f5e47af1145c245e19eea1984663817d0e6dc18e91b5c86d94364836781c6e072110808c6e8812255190ce419d53854866a05fb835d860dc40912a8c801e0b42089b126f040045af212a40954741216bc8cf7467d2331c199c0d6f06ada042862d20bf8200223ed0a348a3a0513012150872043a08b1094608f3051409e9047e431d21b600e1c0e3f048ba6aac2d641b2471bc2d790c7286314319217243f9a8ca6182d21720a35051a4747285c542dc8a4642b5051a423d2148847bc33bd0cf2867a4663833380cd006ac035c81a7106e4146909f8858608fca1480c75150a1041160b831ca3ffc15fc857e465385a4828d2149435c886c14a4d202085ada2ce8ccd411f90c748710438921b240d980e1a036c038fc219c8b5b459d01670219e245e0c728640073f03ae834f89b1a23a904014e128219c086c20ba198e0cef08ce1bc38df00b5f85af218c50c648c4623d10b5f431d218b018ac05c4461b0645847da3d6c0eaa0e6f090b051a44a3045b023e417f014fe157208008b5e431ca297814be0f5607c303ddd152ca078434d234dd0d388cc70667019a00d8206b906bf9cc4831095668517016a014b685ac5065863a847da18e50c8286c24362219940cd40681033f204b88439b25830e064585d302e7831c4263c4d74175080ac2d790c728c1f03080c5f83f4216307cf43f390b183e6e38682d7a0cca19c216be862c0637a177027b419150c3813a60c748cb6032d0561864d099a831ca199941108cce05fda0a385afa18e90c0804cc426523278e42c223872dc823c307481c5060c36586f5c18e90dec0e3f3d670966028504e8828507928285025984e7c18e50c748bf60653032dc213619060ca02cfa1c7420bf42f40c6f820021469143c14fd13b5089a02260bff90550639905c051a85afa1c481c7405c44637a1738637482b831cc13c1146e277a0a34843004a3047a828d213e44ed41469146e0a3a4041064906470aef87ff81504fe4c829118ec207016bd051a427e076985f506419031a06d86c3064188cd8ede85af218e5175e0bae05fb82a690c82869c4647019a01afe317a0d828d864663833380d340d6f06ad8812860dc33190ccc8cc70667035bc38a6183a198ca07c0ccd0bea029a82a5940b481e216bc8be702e5017241536a05440f10cc70667035bc1b0c81ca0d348d374663833380d8206b90d720c1b8990202a85bb280603a021ab216bc86394320a7721198e06ac0fe682dd90c64913f204f0b5e4360a3619198e0cce06b7835ec1ab612390c1d0b5e431ca2ebc17ee0a964d940641831ca1a690d388cc7033401b041afe064146530c5e849b848585af22a6d36aa2a6a16ec8bf70c83040048aba10888b4c2dd917ee306e16bc863945fd817f00c82902716ed0b5f501b863a8220845a86130309c637480c4320c27f83b942a7c55f46a1c5ad42fa830742fb82e2416380b143b6a0a143c7e14bc0a5f152d20181837047013bf202216bd0622046d818c111ec89c609dd0bc702f10b768fed0e8e8200223ed0874087609a50b4f06030560850d9f9b85af218e5401a06414360a3619198e0cce06bd8356c394c18c616bc863945fb8329816ec9ffe0c63051a431ca1a280d82064142ff0144826946a8831cc6be031cc44ac3564145008aa097a026c237591b2c06ca3d9b08fb428d224b899dc3ffc126e8afe0b450b5e467b247790cd40bae0360063182851eec85af218e519de8679467b2331c199c066a035601ae40d801fc70c6304bc4318a44ac683c100111f688be045f88f68677a33d9198e066a0fe6a1b00fb0c2d6d0b5c8b4e37fb0b5e431ca1ab00d827ebe14fe2d1a3f741002194c0620091c0c1785af218e5191c06160e530c17831d21c780e4a73aa39068b4e2d1104660248a106047d42d790c728cfa433f233380cd40d5b0362045d05bb4100116bc840c04a7812a409540956072b01d200ef40f0604038203816ce0b6e0f74a123009fc1f2b3f350b3b0ca308fb428d218e509c40a160fc1a13680ee89eec428a074391dd68cc706bd818c50c440641436121b110cca066a0348019f8f79c7d783ec007744f5c223ed0a34863a432907d9814b68dea46f5a1b241b2c06f0038f039180c8a8b3b0f9c2331c19ee1ef608ea012151dd68a2604bd07400fa0c7d5d0a280cc70775a35ec0c4418c6396211d42fe5051a451b07cbd0ca41f554f961f5782d28b5a8e87074103ba418e914b68dea46f5a1b241b2c06f0038f039180c8a8b3b0f9c2331c397e1d040775a1dd112f41f41493406be8319218c50c2a0c3f0328a27b917cc046c042b12d5831ca35bc1af606324318a1854194c065145f30c17831ca19050d828cc72fe9051a431ca31d80c8c0a160f8ca28f8147e06480319235ed198e1ef60775a7bb10a280774442b1887847da146916be863a4f7907bdc1dd692524663833dc1a4e11d40242a4f700a4c850e02888296d0ee88dea44bd01b240dc806ea038801c780c8a9ef844b3012d4131e05c4430084d6842b1e318929823ed19ee0d1f0e360485828d218e909b41ede0ee906454f678e3f852da37a920247b360a34863a4f5ba1368148e07744773213f83dae8646028507b350d908d97436481b301bd40e3f21df06394f662331c0d821d0e0320a19483d7886cc06cb842a0200c33bc1af60631461f87ae10ca406220775a25e80a281ebc436601bc813dc846c042b047c831d21bd81c7e1ce114b708563d1f04fe0f5881dd110ac69120c8a851814b7047e44cd877f510ac1e3d0f47a7a410a0c1e9a0318a18880c420eeb43bf2145014b68dea4364836b81b740917447302d38e4ac23ed08fc8d7b4aa2a331c12360cf70e87012153972296e3d02795a0c7286414360a1b090d888cc70332819a819de0d7b0348019f80c6291d43afb06394f3ca331c1acc0d6f06bd818c5194c79ae0a348639467b847503cce86be46bf21994199c0d67034b01ae40a4c8656060ba21bc1dee856517d7051a431ca18c90c6286540310814990efc86964bcf82c78199c0ef7433c823e908f885752559051a431ca791823a81d44466381b040c829d49029321a591a5c8cce0334035f80d74741a0c728cf7433f2331c0cd40d6f06bd81b1025b2306e0c728c760f0e076b83b908cc7067b8349c23a80ee6428502598227c88fb428d235f90d8095454667019a808ca0696067b0149908f8850e024c0296d30620a2746f52273d13ae6fee0c729e0f4325019200c648d7b4663872780d6a0c1745ffa2b1c10de3bde3c1891d449298cf7847da1469185c063246bda35f90d8095454663833380cd408cf067b81a5819ec74420c729dab463b019183b9e1103487701b301b2e0ddf0eef877a53bbc840142b283bdd08aa08bb420f0219c417477210c1c8cc7035ca33dc199c11d406bf021583bb618ca17d40ee6477d21428e85c18e50c2a0c8e030721ae51dcc8cce0285025980cf209d6423288fa82b1076b810ac1dc84663833dc23a8771e39c018e611f6851a431ca349c3b6806324318a32380c1c86b9435d233380cd006790697011f10a4c84ec024c0a2786bf233380d72060e45f502b6877d418e50c9406482a0f08fb423f214690c729d714283028fc3af085620ec62331c19ee06c10e870190514b68dea4364836b8122e84960242a246c10ac08fa4aa2819e50c628cce065301ae460dc18e519de0d6f06bd8306d0c628ca60320a1b090d888665033501a400cfc0856047da5bc808f884854e3617188eb92331c0d2408560e7a85bc8284c2158e93c18e5394e1d5e48ea233dd0cfc8cc70335035bc1af606c40318a1905194c0c1b42b10742c1df4886f39b908fb423f214690c729d3642b1021583a888cc7067b81b043a1c0641452da37a90d920dae048ba1258090a9828431ca19500cac0631489f8c1b847da14690c728cef034a835bc1af6047c42932306d0c628498027603298e7fc23ed0a348639442b0749d198e0cef034a835ec08f885264318a126009d8065439ff08fb423f218e519ee06c10320a743814b68dea46f7a1b241b3c0dae070f8245d16b6849605a7012150efc88cf031085514318c1215267611f20a1c05140e5f8eeb823f24490122e8a2e088c1c8b8318a329860dc18e50d1406c139551546183711530a4d051a431ca19050d8286c24663819940d2a069405138526830c811a8e5ac18e519ee867e4663819a81af606c40319248ac318c32dc322c36b90db286c906cf038680e42738a0cca19e2359018ea143419161ade0d7b0307232383194159477bc35bc307438fc3556433a0da022ee08fc86c846cba1b240d980dea08672125052dc18e50d0a868646872331c199c0668036081ae41afe0c1b4307218c90c628ca62389050c1dcd0639468f81b0413b686220c8308a7122f0dea424b1107852da285c322c18c909ca86be43328d1e831ca19f10cfc86650335034580d880641428d217f88484142877342eb85bb410011af68d7e46bfa331c199c06683929063946b7a1ae5198e0cce0360835f8be84296d0a143c7a08ac127a198c0cf7067381a70103490870d4d82a69108e116616b68a5b470fa36786f7c189057f44dc48cc417482fc43658371411f90c748d974b4421b300b4c06d8071f843393556245e08e00624023e269a4318c6cf840d41a281a3e0d7702682276d13b485fe02380c4e828d2236c143e276a0802847e45afa245d1b5c86d8436481b301b4e06ee06cb820b912ae095b0d74213a10c3c235e08008cc6040d225bc11bc70021b0c6b920dc28dc646e3a1b240d980d9b038f01c38219c8e3b38270b5e431ca1718171e0c1a42ff02ff80c828a9e064b101685af217584bb419c90ce88cc7033401b041a5c1ae40a4d048c122f0cc64333219a5198e0cce0335035bc1b0c0d5e0d72110b85af219c9365e8cc702fa114d85afa1b3938248d9e02f5017a01c4c17120800881a421923319198e336e106c23ea16bc86394308018484edc16b9358c2d6e0d908d974b4421b240d980e37071f86b18867426ec137c3c5a0800851a446f0236c10349089466321284df341a301a3e04e013b5091742d31aab8270a1b246ed426ec79dc26ec3cc410011ab486ae46af219940cd0066a03480346c0cd26fb237a41002103484e0046f09da825081ab137808cc72de50b5f42c8816b916b69ac642f4017a82e2430ec2e2418002e24100516be863a44ab812b012b604e844f521870d7cc6ca4322c3318350a206a0c5817120800863947ff8237c08ec081a429c015310af80aee42bc2323c2cd411f111f4846e35b708fb43562356d198e0cce0677833e8dd9c19a81abc2dda2336901836830469029c1add8242a475008dc11f209bc3b9a080088fb428d22d7914bc0a5f029881cd00ea40f5603b523ddd0f7c8946021802a5d0d348d3746638333819ee0d4f06738121508b2846e049b057e84dd079a826f0f1e828d22d791ffe08df02a10226808f885a4052302bfd18368bae189f0400447da146916bc89460db42331c0ce40cef034d035bc226e845a454da2a69108e0837040d242250cd2892f0227019a808f88d5e052306d1814de0c1b45d7908e847da2d79198c0cf7035601b04090a9ae40da9a339d0cea9b2f4667019a81a6e0d76054da2a69183685ca05d78b768200223ed226e845a444b824bc10348837041b02a6d22c611ea22989b2436830b5e454da2a6914de054116ed0b5e42f202f185bb4225c242c23ed0d588d5b46af2331c199c066a0677833e80cd2048548ea0466c08dc11ea0ce486754663819a80d820d7635fb061c0ca313210d35069a46638cf78227045983562356d1abc8cc70667019a80ce40cfa0334907282d284748aa30cf785afa18e918ac062c0322a17111c7e86cc0e250401471ba1c710d920d96036403778105c88d635ff063a43642365d0d9206cc0391038fcbf9c1b240ddc13a2096c275a11b411f235c8183a0d9838fe0b223b5e169e2d6a18ac19160d1406c1080586418200a2d7d0c7484b605cf81748105c863643288365d18ac06cc071f86458200a2d7d12ae095b139f051a431ca32e883b425e826ac236840d4233c08dc12161536916311f508df02349089828d224fc08dc0937434021a05198e0665067781990233611f2180e2afe0a80206a119e124612cc132a111e156234881e66224c2d6e142e441a0c7486384637a326c0cb01916199c0d7e0c63088e0f1d0d9e1c4d0401423f21b201b5c082e42228917823f21b600dbc110c122f0494059d8296d0a2c19160c74849545ad2286c88342cec322c11f9114e0514048ba285852dc11543cc43539199c34fe17348d5f43582331c0cca06c1035c1188847da1469094404a0090b0401423f210d4105c8ecf476d21b291b2e85a506cb01b301b7606d808622245d116c693e0b38191634fa100208008b5e431ca1a280d580b76483a82f78283e134a16bc863945ed02f6c60bc2d790b6005c50d39821bc7adc69b916bc85ca0a8522b38a1dc5138b234100108f888fa4a7b91e48360219a867b411f91b2e96884366016a00db010ce459b89178888060e821291e48200a20fc105c86c846cba1b240d980e1a071f8401c137e0b5a459d015588624145411cc127a1ffe06b946bb233380cd40d3703511a4585db138282a60acf8200223ed0a348b5e431ca65f1127c0946051d028fc127e19860cf92102808740876073f02018080a11e00d12a68ad0b6005c905f3966f831ca5595198e0d7b031923238ab5c48c8343815654663835bc1af60c174319230b8ab4c2d790c728fff02d80171424868bfe0a27a331c1a5e06c10320a48dc0c649863435f235f91afe86650667019a01a0c06a6035801a840d720d0e034e0183933ee99f445af23ffc0aa205cc0567a1308928c23dd15ce0fff0b2302cb8567c2d7923a88cf7433e233e919f6867e466381994199c06680335033bc0d0a069a06b7835ec0ce00cee0342034581ab606890362018c50c6486150ceaa16c4922c100108fc8b5e431ca18e91ffe199545ed032380c8286520310017f820488622031082dd90ac407a243df2297814be0736075381eb01efe07c147c383e38101e054c023903ddd11ee8b1e02328263809a495f7444fa25dd158c04c247bd212b813f419990322a1c790e4286c906cf01bb81c3406d904eb22958142c0b5b45a7091782ce0285c219c90c513ad0b5e431ca4f64182e8bdb23c30b4f16b7047e431d214540a2c09174322a1b651b3c1c860d921c7a08008b5e4254812a81cac080e09c92475117fc10a30cf9040045af265d5100e080e05b382db8c43c2d790c72993a0cab0658432668bdb05ef016c40b680c174c77a35bd0d728cc70667019e408f888fa423318bf8200223ed08740876073f02018080a16f10c43a2fe822804dfa080088fb45af218e517b411e00c99a23e908740876040301014090416f10c43a2fe826fc8d7b46bfa331c0cd0068a034e01345176c086f0737a55882a64100116bc8a5e02020203c16cc05b62fc3040048f0011f111f49922423305bc431de8bfa09b882069084804220b792331c0d1413bd09a306394c8626460323417e909ec81905185c62de278e13ce131d06394c8721928131c8d0f466381a481af60509427206328bf484ef8c82c639131fc17e90c82a331c317e8be731dd051a431ca1a541af605264319214488e24100116bc86394325063b9198e0d7b0319217242ad204690c77a4dc426fc8422103518ab2f9d08fb45af218e519ee06c10c5fa12150c8285b00497924a8200223ed16bc98cc49d48121511b4092f046d811b8246418d2466383318317e881a42d8020e8b41418e51af613280318a18c90c90597a0a3486394bf484f640c8298b7430b062fd198e06950994014990a2258c211f6851a467b81a280d580485483a8144497f414690c648d7b435f235f9198e06650667033dc0d8c069609c40526820022d790c72880e04078626117b40bdb063d8305d1ade86b94663833381aee067906bf011f129ee18c608008b5e45bb247800d588d5a423e2331c0cca0424046f8237808440d7b068b01af0201653da08008b5e4c2d2297830f817ce4254812a81e0c181f4c139874820022d7908120e7e05bb247800d58950511f50400428d22d792f9c84a9025503c18303e98294289018e5119e1545047d218c919de8cc7271306394319235ed0d7c8cc7033281b040d8c0c970c830400428d22d791ffe17e14254812a81cac072c03a503bbc1dfe0781478303c1c1e1c181f4c13860a50a1c05120c1e2331c19de0d7b047d218c908ca0615027f1836831ca1b040c828c2e03192233caa2c3b990a1404de04b3027590ddc8dde4364836581b5c071e06f5840ec9cdc14692f3e149a11f6851a431ca28d812360508047d25fe0677c23ed0a3498100319235ed0d808cc70335033dc0d140cf60242a11f10a22092f133f08fb428d218e52ffe08fa4677a19e5198e0cce067b81a280d8206960242a144409a0939f0a4d051a431ca30b82fe48a36027205fd1198e068a03608461c26841a48284c1944322c14690c7297e90320a14480bfc05264268248b034ac23ed0a3486c143622331c0cd40695033f179b8200223ed16bc86394be7a102808740876073f02dd9249406ac46ada331c199c0d7b06c30478431945f1008008b5e431ca2069198c9198466382f6817b60d6f182f0400447da146916bc8639429883e182eae979c461705bc9198e0d07068781a280d8206414289017f82f3e0526448d828382a8a08fa44c7018c50cf0867a4268218880cca066804bba34181a1c04b2098506964667019e48ce430b8bccc12150a22149a11f686394bc6019050d8286c44663819a819de0d7b033f011f12e3418c60a34851202ff05dc02a8a08fa4318a33bd0cf08679433d21888198e06650667019a01a0e0d0f0345034980d2c0d0e02932263809a0897742612271c284c14692ed68cc7034901a54b82423ed19ee0d0f03450121511f6851a4baf014990d2c8cce033c8478c23e423ed09c8098e0269224bc08f892680cf108fb428d218e50c648d7b435f235f90d809545466381994199c066a067b8343c0d1406c1035301a5819ec047c4467812150a22092f029325ce80c8285fe21c513aa0c7306394b95018c91af686be46bf2331c0cca0cce036081a980d72060e481204eb8320c23ed0c728c2e0b8185c5d198e0cef06b7835ec08f890240318a19050d88866a033f0121511b6046e2cbd08fb428d218e519ee06c10242a19050a221024435c21ae50d7486650667019a01a4c06790697023e92726149a11f6851a431ca5bc9198e06c10320a1448204886b9435d233380cd006790697023e91236149a19de467216bc85b002d8816c816cc0b6702e28548423861198023e223e92d5616cb4200223ed080a08df046f05a35123616d10319235ed0d7c8d7e466381994199c06c1036301a588dd42d790c2c05c90b2984f642cbc18c6080088fb440d259180872043a043b021dc115c124a0617818e51ffe063246bda1af91afc8cc70332833380d5806c1069f01a840d7210824320a2f9c182e8bfe0567a2cb82aa4100111f68b5e47ff82e580b94150a4319235ed0d7c8d7e466381994199c06c103630339c0d2c06a1035c846e8182e8bfe0b46820690872043a0457814e814de2b3e08008405046d1630836601b6081dc1b211b2e86c90366038681c7e40be080088fb428d22d790c7291c3023e223e908cc041c0b1821444125e08db0237059b50b920be70b19018c924944c8e2cb286160b29818c52cbc85fe060ba35bd0d728cc706670341c0d14068602611247831ca19050c5086c2433286bc8200218c92c9a86c0420e019a8afdc35ed1afc8cc7066701b040d7249160c648b9a435f2199435843ffc15ae0ad61f3508fb47ff815182bf4162e0b1e212101cf68739456b95e08b16211a4080094e71035047e436c0381c122e8454157f104316b50b5e42e493c5847da47f4242c15940be8582e080088fb428d25824103496234483024fc238623ea11f6851a431ca45811af68d7f43602331c0cd0066a066f8341c0d140d2f034e033d8153688fa447ba2b38147e04a10b002281895642a6d221e183a198c866446638199419de069a06bd81a602b5e23de0a3486c04afa219a814740cf611f50ac70914a443c54dc267d09a08bfe113f0d7e46bfa1b01199c0668033501ae41a1c069c067b048a40a9888f7444f82a1d201a94f00238025dd12bc44ce080088fb428d23ffc233011fd08e18489d0870043a043b0395c0e64073c073da39fc1d0c0806020284928129c15ad047d223dd1474124345ff056d8246e063246bda1af91afe8cc70332819a01a5e06a6034e01531150e857c0af106c143612331c0cca069a06bd81a600a98916f0c6304650a28014690c72868a069781b04246e064143192191817ce06be46bf235fd0cca0cce0334034180d4c06b0036301a580d720d0e034e02e6924520c1742a6212b8150e8af6056f811a82ae88a3a051f84035192e8596072da12c1137c04480285025b80e6089fa0860230f90e30871946cb01b300e140b26219d051a431ca11f10af812514a7e21305192c04ce0a4d156909bf1243831ca17f820ea90a10c83068a0356041d42694146916bc8fff0a822331c0cec068a06a7835580d580b76483a84df909a284d246bf22ed80bb404b80289028e8199c047c435c811c92452057202d20afb86638d6f86bda1b01198e066a067b833d8a8ac100116bc952c441d05411198e0cc6034501ab01034907505bb212e42a60151426ad08fb431ca1404140c134211f686394a91a1404140c0906031e05079273450ee24cc8bfa2a2f0400447da2058117c08bf048383ae81d7e4d86198e0cf723a911d008ef0475047d411d82a068d7b46bf2331c199c0cf709a981ae42674305e16bc8b9602e5018c9227e183a198e0d7b02ba863282002146911f488f7451d010884d3430bca7a42d790a920b96083a8c1b846f14f583140631846f8628831921af90cca06a60aed0400428d2189015f4047c447ba28e808381109201b1450198d0b5e4a68a216823368cc64332219a5198e06650335035bc1af60670068b0357824520631444f82dd920ea05da09a3051a45af2526528228a3a050f052c428f0866506ad02dd920ea14bb02a621764176c0a7f0318a35ed198e0cdf03451382834d21a71198e0668033b019e81afe047c4318a31182394100116bc94a102a621a690d388cc7033401a280d58067a05bb241d408f884b9021104d1820022d79150c042505bb211f10d588cc719df0400428d251c114740a1e0a43a52350d588cc7067781a6823c411f216bc8b76483a82a18182e910f0a990b5e4a3c219941ab40b76483a84ca1182e8cc7035ca19d8199c0679069b835f8a3a433b80cf00d36035f011f10a988631457d0472820022d79283c8cc7067781a140d340d6f06bd84ca00a9892290318a2dd91ab48d5e4332819a80ce00684068b019a42844108e444f820690c480afa04cfa23dd12ee841c09850cc706bd9160842d051010d148d174663833380d340d7b0348835e80a98863142a1042b8314450880a98869c4334035fc8b0429bc08008b5e4a0f2331c19de0d6f06bd84ca00c1c863245bb215241ab48d5e4332819a81a2c0669029c020690aea08f74211010904cfc1001108e0426133f084609a10b5e466f81a280d580b76483a8134909a084b902ed0227d0c62913f24530b5e49fea331c198c068a03560466c28020b76483a8153109a0869c42ed019a01afe18c616bc8b76483a82ed82684100116bc869a06b7835ec2452063143192172427cc85d905bb235691abc86650335019c00cd2119b054da181824868847113f054c454b22168233686060332219940ce00d16044f84d2834b233381afc44fa0a34851202ff0305d1ade86ba4663819a019ee0d2e08ea0526831ca343d0d128cc70334035bc1b0e46220c7286480319226391af68cc71a1f04954368a36586db4331c1a1e263a1ffe06a6035501668577418e91b5c86d94364836780e4407210803819150b3819460c728c8e03248576850f0977864b0576831ca33dd0cfc8cc70335035bc1af606c4060ba18c90bfc06480c83049015dd139808fd100714b70cc706b30beb86d7036e8122e85a8022a049e82720509828d228e8127e11d4433e219940ce00d16044f900d836091e1847da14690a220a360242a123864bc23ed09a284d0424d089f85af218e50c62863242ed0188009a2868a468b2331c0cca1328436111c4831ca33190ccc8cc70667035ec26508d86238f0b5e431ca307c1d7e063248cda35ed198e331a23c023de16bc935645d7018c51af686c04663819a819ee0cf626a911d008ef0475023e418e5198c0cf703608363823a8133a08ef023e9238e88fb428d218e51afc8cce034b0233c090a8498024c814990c94064143100cae824c05268200223ed16bc8baf05d7018c51afe86c04334019a80d380cf602a6223e9107408cf040d22368242c2d791ade0d7b060ba2eb8318c19051af68cc70d83063946b7a1ae5198e0cce0360835f80c8286200c6308fb45af218e517b40bdb05ef039f81d740f3b460ba35bd0d728cc706670331819ee068a033c8466c23a8047c447d2233c090a8498049784d2840d211b808cc121608008b5e431ca18580b920b9605cb8186025c4119b096aa4b5c1034842502a621a691a6e869c4663833380cd006c1035c835fc96d418e5198c86664663833381ade0d7b06c30305d0c628ca60c830400420112b9831ca4b15198e0cf70360847500c82847c433ca33d9199c066a035c81b00182e8ca60c6306394677835bc1af6047c460ba18c523a88ca6033f219050cd41b120c729291095004ab1198e069a06b7835ec1536854c460ba18c5158e49f211f6851a467b834bc23a80485424c011b80a4c86964667034dc8f5c14690c7284a10233023e919de86794663833380d820696035c819050a4c8656182f08fb428d228fc250e891b048f023e91076867843328cd7831ca49a4182e860e4563849d9198e069a06bd815310c628afa065302a1d0c828698433286c2847da18e519ee0d2f035a8121517fe846e065302a1c0c62854c48b10d7f835c219941a4c1426080088fb45af22dd90d588d5b46af2331c199c066a0677833e80cd211d408cd811f111f488cf08f284858663835ec89f429bc1734854c4543a15f00af0846a0961051a4289017f8921c40250c4425de16bc918a0c730b5e426921a291a2c8cc70332835bc1af60d5a060ba18c90b922dda16bc863942e4818580c82851a4289017f8182e84d246b7a331c345418848f0c199435442ff8158e306e080088fb45af247502336047c447d2479d198e0d2f035601b0416ec9210435f235f91afe86650667019a00d8c0696034e11f1820022d790c728631431921724172c06160320a17f80c420c17435ca33381a6e0a9b42a622b1c084a2a1e16bc8639467ba33e90cfc8cc70667019a81ade0d7b06ad81b108c6446e8090a846e046d0206910740a9b42a622b1c543c30bc5bb41001236288da0234881a849790e28212854c8617064188e1a2fe80c728cef433ca33d9198e0cce033501b040d7206c0239108fb428d21284127e12160c728cf7433f2331c0cd40d6f06bd81b10182e8631431921880191c190616bc8cef48a122d7919ec91844335017240d8018ca11f6851a431ca246c091c05264289019050c2c43c208008b5e467781a681af60631431924685199c069906ad82dd9172c0a9b42a622b1c8b8423ed0a348cfa0242a1284119e23ea0800885a042f081a85af218e5198c86664334a331c199c066a06b7835ec1b0c0d5e031922dd90b920616060ba17f8320c245d2114191616bc86394677a19e519ec8cc70667019a80d5806c1035c81b0016ec8c174319217f80c2c190616be909d43001138821282be8543c2d7d0ba2457e08008857042d881a828d22518159c0430023e22a6d0cf486680d390b764617863285d306518200a30180ac28cb74215016102a2c233c242c2b380860113748968a9b834b233386bf42b388a6418e90b380c9f156d06ac16ed10580834041c90ce486754663819a80d5806c106bb108f85bb2331c3564305d221035fa185c18ca08008666033c8206911be23de177c32de0a348946021802b3822cc1638086206314261234390cd035fe1a6e8cce19cf0cc71af70cc71a3f063a4302109e85f7865182d721670883418e91b5c86d94364836781bd40e1a03908296d0b5c8b5b42ce10d8823f224ec21ae8a5b42ce037bd0b5c8d9e1c3f0a9a435ca333869bc213c0b50127a16ec85f40c1d04c212ef0cce0d73101b122f0b4f0c8b0f7b4224078e823f218e90db006f60387038fc219c891745ada24ec0b520a5b432806458793a11203ea42238111e3c7e0d9806f614b70be7192f10e114b7047e431d21b411b4c86c906cd836b80e3c0e1e048ba19150b522d6e131c134a145e191608028b5f42990299c1ef68b3a02d7242942ac432d8322c11f90c7485a9049d8191514b6871e43648dea82d486458387038fc200e16ba16be8712071d0171118dc8bb70c7106cc1bbf047e436901b60201022ee13ac86ee46efa1b240d9806e40374813202654100111f6851a440d21215108e04a008b308fb448f0247c64bc1001084c042513b5051a450f013e427742198086a20ba0a6c2a9e21081c02088212160cca0d1609a10d5b46670d8683648e1a864d05f985a7818002b0c1918322c2d790c728cc648342331c17b40bdb20230b5f45cd8174031c414482684409084142d7916ec8a8748108d5a828c049e82002401847dc10010858407a153c2a9a1b2c386e0d9020ba16bc8639483e22f6c20ea90270c83051a45af218e50c188c1b45ed032ec320c2d790c728bdb208f0400447da146920b8081a4226010b008b2903502510485828d22d790c728cc64333219a5198e0cce0335035bc1b0c0d5e209908fb4217040c8206a12160a348b5e431ca33dd19f4867e4663833380cd40d6f06ad81b1020480641465d8409c18368bfa16ed08fb47ff81ec8242c16a048bc2c683b4440b8263416945adc2d6d0b5c85a8059d0917823f21290094c245e205c18e211f6902b0c73051a42500226c22cc14690944087f08b5100716b70b5f45eb017a42e2431fc242c23ed0c7289070c83051a465d82f9c30741469197405fe183706650d310b3602b405ae8217081a8577220d822141b246d742dd910348d5e4335066982fa055282fa0b7684470145448bc1b24364435bc30641469141e04f80a4d051a426d099f828d214480bfc269a08a8245e200a18ea2004206a197e06610c8b08fb43332333819f41216

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15711 19806 == pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15711 19806 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩, ⟨(sz.holeEC 16 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩, ⟨(sz.scIncC 9 1 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103)) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b68 : f 68 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 85, 90, 113, 137, 145, 152, 169, 181, 193, 207] := by
    by_contra hno
    have : (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b42 b45 b56 b68 b72 b76 b84 b90 b96 b103

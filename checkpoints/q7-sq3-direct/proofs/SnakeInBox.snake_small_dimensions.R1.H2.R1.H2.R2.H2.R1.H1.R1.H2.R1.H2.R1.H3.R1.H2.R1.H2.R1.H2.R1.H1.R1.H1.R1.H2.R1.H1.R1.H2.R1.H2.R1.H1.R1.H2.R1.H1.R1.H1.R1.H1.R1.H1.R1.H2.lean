import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541666164743) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 1155085)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 25840603750407) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)))) (.fork (.fork (leaf 114910844559503) (leaf 120899075936032527735685256)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 48932092846101) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 2080595979) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)) (.fork (leaf 88521223397517) (.fork (leaf 121506840682651) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160291368085293949090) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 26940786663433) (leaf 57727649128487)))) (.fork (.fork (leaf 26940786647049) (.fork (leaf 57727649128485) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 97318390243469))) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391)))) (.fork (.fork (leaf 61026049810447) (leaf 61026049777679)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 64325524299827) (.fork (leaf 29140480991253) (leaf 64324987412517)))))) (.fork (.fork (.fork (.fork (leaf 33538661720085) (leaf 64325524299813)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 34638307581975)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 1531963) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953460897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 97926681115941660810297348))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 1630279) (leaf 56630687948871))) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 114912455614661) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132458688525) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232238784583) (leaf 61029271347279)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 1712209)) (.fork (leaf 53331750412365) (.fork (leaf 132505178579145) (leaf 114912724066449)))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 121510330785989) (leaf 134705007206611)))))) (.fork (.fork (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 134704470319253) (.fork (leaf 134704738771093) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426915254295) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 135804653068499) (leaf 135804116164807))) (.fork (leaf 118211661586583) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))) (.fork (.fork (leaf 1777753) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 70925010329689) (leaf 53332690018337)))) (.fork (.fork (leaf 70925010313305) (leaf 53332555800609)) (.fork (leaf 53332287299617) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 7718363235))) (.fork (leaf 7181459491) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 64328208785445) (.fork (leaf 107598678076773038304034852) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 66527500754985) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205353373736) (.fork (leaf 1925227) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 148706731317236538923385004))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775)))) (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311194236051052899713198)) (.fork (leaf 149311710749391465442033838) (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)))) (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 69826975162423)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 66528440393817) (.fork (leaf 66528440295513) (leaf 66528306077785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768245)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 141304224768221) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067180253) (leaf 139105067180221))))))) (.fork (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686273)) (.fork (leaf 141303956250817) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4292877))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661)))))) (.fork (.fork (.fork (.fork (leaf 4342045) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4325663)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4243773)))) (.fork (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4260185) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4260207) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))) (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4325757))) (.fork (leaf 4358525) (.fork (leaf 4211071) (leaf 4260223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4424193)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11678146606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))))) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11544059948) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161460944936) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 14698250284) (.fork (leaf 131952938975276) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 112162266251316)))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13691740236) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13691805772) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 14698512460)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 37716295688) (.fork (leaf 39327498320) (leaf 39461732434)))))) (.fork (.fork (.fork (.fork (leaf 39595999320) (leaf 39730249820)) (.fork (leaf 39864483934) (.fork (leaf 4964915) (leaf 5046879)))) (.fork (.fork (leaf 5128809) (leaf 5210739)) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 5456529))))) (.fork (.fork (.fork (leaf 5538459) (leaf 5620389)) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 5866179)))) (.fork (.fork (leaf 48861127243) (.fork (leaf 49666531917) (leaf 50471936591))) (.fork (leaf 51277341265) (.fork (leaf 6267475) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffcaa125585453303a3c0ec80f16a9bf0fff2847231e8a9f8d4fd2ab883f5c0ea8077003cb01f241f9c2646684734a38a9f885a405a701694aa130acaaa84556a2ab5a39e80e940eaeaa755561aacf0ec703e083e5ea9d55578aab48e7f03ae01e341e5f549a0c32077203ead53383a883b6c0fa207e8aa4d508e463d14a38a9f8d5092aa495540aa668ece290b1698a84734a38a9f88b4e2a8483b98a42c1e02a11c8c7a2947153f1aa120451290b2637a9471542417ec075203b703c9c1f1c0fcfa4b95533475314239a9f885a405a70163625455424aa5a8e8e078b81f100f994d7aa51c55092a9321cf01cfe075103ab525caa849547d1d76079103ca01e60a6215406a11cd4fc45a715424aa2c551543f101e05a6214ccaaa13541eaa1255122988550fa947154240fbd4972a11cd4fc45a715424a6640efeaa030fff286a87e187ff94239a9f88b4e03b834c5c75b54239a9f88b4e299f52a187ffd4fa87ff953c5095c0740075d01e240f140790079301e551e5d4a8e1ffe54e643a503b380f1a0f7f03e083e780fa20fa743ead2a387ff9537114cc0e8f03b203c581f0e07c603e423e5a98c43ffca9a00fd603aa01dc00f2c07c903f001f98a9440eff69474da8a86a9532117ec075203b703c9c1f1c0fcfa54754c1430c83ab81dcc0f2f07cb81fa2951d52e91d3c0ed703c881f100fbc07e2a54754a22a53152cc0ef40781075b03bfa950d52a91d1c0ec703b283c5c1f1e07cc028414a3a8f3d527d0eac07722988533e8240212341d5e549f0e7d508e4255014caa2c41005a11c866e2a42215540aac053127fe1524d08200e864507cffea94715220a91a873c03a893fc874bd4a38a67c8451076d947b83af542390cdc0ebb299a4ffbaa2c212a00952547d473f81d040eb94c42a8f2545c422881cf2988423fda51c0867073d03a985ab6090e4346233d81b6c54612a32a16305b4c8dde437821b880dca07240717c828a847231e80cdc48200e99508e433710b040b1a43b49d675459298821d46951c3b6e951c3ffca11c866e290a1513510ce073c074701d380ea253471d4f0fff29a8951150e820f1703c901e59a67d50421ffe543503aa01dc00f9207e107e7150e0a86e88e605ad94a380b330aca09b3504e1ffe540e1dff0649686a950c1194e0ea6a4975422426c950a4a6bc533e2a0703ada950c1201a51c048d29aa9423918f4066ea82304806847231e80cdc528e2a0b2283ca832848da825528e2926a1d968d454a381d0c079ea80d326fa49b508f260e074c87ff81d069aa43ffca51c540507a3a1e881d0c079e07a303afa92443ffca11c866e22b413b48a6e2075403b801f240fc20fce07b7216a0a6e80fb742b4023fd09008b964324219251ffe508e463d019b8a51c4f54299b227f8157e0560055b82aec0a0a0a0607ab21eb990228cef068b01ab81ace0d7603608361c0db20aef29d2acf4110bc0ce7433aa19e90ce80676067b14e040d0a0d2f06cf8369c0d0806c80f6e082180c848c86431222e7d0c600caf032b029d80bd204c807bda2e3d0ab484de42dd02dec4a1409670487211e5123e08ae0cc1a9a2c0e188655437101be01bf40e3e114f091ea847219b84c5e047a447b346a908c808ae29c082bb90c9086496847219b8a51c0716471721b881b8e06e1071f01c901cdc0e760386838ec4b8e25c005a3219550b74066127d922e3d192cb9fa7129064947ff942390cdc0c5a1c39a195814ec14ee07bda31d80caa915d250b508e463d019ba9b65423918f4066e286a94dad0af32082a11c8c7a033714a38a6b4058d29af01420a6c28ede9f03508e433713fb69a354a380eca0f8f028451e3824034a38091a0ea603a62b56e847c3c5c0f2453440f2d064947ff942390cdc06500328819481d5e0ee707eba14227b7d4a380ed34972a11c8eee45a701420a11c866e9f1f508e433714cc91d765334078f331940a113e3ea11c866e9edf095b2935247da98b94c99a654857916ac82d6ca51c095b8131508e463d019b8a1303eea172e86496847231e80cdc531845fb817f05aba531b284c0fb685ad82c589d314a8aa51d49721dbc0ee702840256ca51c058d26e5c5488200a1201a51c094f0254012a80aa00aa702ab02abc232286894345234591a2e868c433a019d819de0679067b034bc1a760da706db81a000d5406ba06df833b81b1c06b406db14b51082408a7022a03b781dce0817024403ad90a10058d05ad823ed0de886f5437b2f2140dc40dc7037281c901cdc06ec037801cb8201c128b5a490b97696722eb81dfcad5d29473ff585cbb4b250bb00781694742b98200a2e5da11c866e294fb4a85a54684b002590142016b6058d22913423918f4066e02e302e1ca56a44bc1e3d04006847215e40ad0208b057793f950f088ada1038a1615999805844447a102509e804b5020a84e9a9475248a9474095a94703bba91c5423918f4066e29470c9bca52a0eee266381df19b671cd208028b976947a12c009624e9b1e0f51eb4200a2e5d1ffe0ac60563815900bb20e9603b303b3c0f1807c003e103e7c0fa007d207d301f510fac0fae0206949d109540ef7428402d6e93441420a11c8c7a0337149ac1dee8b4e27f8215e660e42d6e20bc1c598a121c62129e058d0573a1c591c5e86e2037281be01cdc100e081593f8e763c23fda4908486076303dfc0f8a07ca2929212a8a42c1de6a11cd24b42d202d38a42a1de6a11c866e9f2f508e4337014227cbc2e59a42c524142e701d401db40508a3d7523d43a681da81e3f488a172cd23845cf01d540ee3488a0800d08e6910948bca444880f03ad212a80a6548520800d08e463d010181cf6975c02551423918f4066e02c6894649fe336f60a11479e0800d08e463d019b808100e7e075b81dd92d3804aa02844f0f85ad81421ff9c100111fe8fff022881148114c0e7a03ae03b1c0ecc0ed6076d83b7d0ee451ee03af21420a3de508e4337147b108f28685468721a210ce80cef067b01b141b5e0d8706d707b709996858902c5094643b4547b68474283e666c2d389dba1d6aa3ce8f8e2662933183ed547950f833336a3c687c4999b0b964324342390cdc51a8430d030d8186e0f9705cd02e6c998c07dc68e12253c095204aa055381558232287804344a2d6c0b1a0674276e01a041a9c16a647b7a1451144e896e116d508e433713ff00b144d2f03d2346e40f008b5b7fed508e433702d3832248da7436aa36b90ce80cef067b0339c0d120d8703440507ca11c866e31f7510642b402c58a2c405a828d02946587ea1e7a090086496847231e84a1025194533814d80f3c877a4255014c80c90d08e433702bb90e2c8e2e438ca1b881b8e0dcf037081c680e480e0f071b81c1048de07b166a401ea114de362808ee213911eb484c604b387acc13fe32cd07bb22a184036855a5005835691ab68d5e433a019d819ec06a90362836bc0db806c402bc13f7516ce237632d304804324b423918f4066e026c814c4a21425194533814d00a6a0536048b0327c9c1c077a527d915a00f6285a80ca60170015dca0c5038b238b90dc40dc703708379c0e100e1e071f039180e480e570399037fc1c1e070d26a402dfc08028b976847231e8a24485611078a227d10fc082766b2810a810ac0b4642d0229380c7885d0214b828bd0b24146208028b974617a1861180c05da42f88307817cc0adf052783d69168c8f7644c702a1808c80472566ca10280ce80987034293b88517c253c095425196297877a82c6943e4a1f8508e463d019b89838508e433703e1a7c7d423918f4066ea1dd508e463d019b8129e04aa02ab046450d188cf606db143a90b484c6526d9a3e19e3d542390cdc50e1616090ad09044077c47c313c487b3d423918f4066e286e11bb83be42d6ca11c866e286b01e818769208a89170b4e090086496847219b816be05b002d902d980ca8074e076b01e400f240f8707cf01f401f7c0fbf07e303f1c0c9a50a4425502a9c0aac1191477da1a250d148d164346219d00cec0cef067b0365c1b4e0db706bd81af01b1c0db602c7142880fb2c822663290eb085830b7ea12e50a01df7508e463d4cd685ad9423918f44cd42847231e80cdc07d96632cc1ca84722d380a10508e463d019b8a11e4c1c0fb30b169faf0fff28132239809544bbe24b292de89fee488607ff9413909b20530283003f581fae0edf03b801e580f920fa703ea01f800fcc0fce03f63418816b43631433607f391cdc8738437101b940e2c06e4039303ffc9f1e9ca442d302c5c92983ede0ac00b5a6c634f27282e23c5c0f2931f6a0004c1e24af93dc092bc4c7025bd92574678607d802c6894641f76a8479e370fff2825141219ee01dc21ffe0f1791490fff2800140b01fac0fd7076f81f241f4e07d403f001f980fd88f47593783ffc16b43631433607f399ea48e6e439c321340dc406e507dba1c580e4d026667864f2724af931c0910407d89ff10fff25eb21925a00e5019432a01f401f7e0fc7077da1f9516b606724f79500f07ed81fa81f3607d803ba81d640f048b5b02c69d99833910a64a0060b976800a2ebc1dce1ef50f030f1703c901e500f3131f60f8407cc9ff505086e410fff1fe50fce83a6216327fb415e66675330c78f43e6d0ce4c2269e221e9a1cfedd9a08028411075313f5c3a6533203a149465ba2c1f080f9c858c27f422b180e940ece07cf2519a7eba3a580fa13e5e15ce995c024022b9d1c5e8718437281b9a772c1005172e8afb42bf2301810fd3f36090086496710216c00b6205b205b303a7c0ed805689f93082742ed215c499c015d20802928542d401c591c5c9eae106281b881b8e06e1071f01c901c6e0e3b196d01651104e8570099fa16813d2e842a02b0889f847fa2e590a02206a1038a98bc740019de0d16a33bc11ec847a45cfa29d81a2c06ae0232067310ab4964112df01a6912760679048721b580924688a1ffe4f8f43b203c580f8007c603e423e5a666c2e5d1ffe4f7c42eb02eb81dbc0f2607e72ff2918f44f8142c48163096ec3eda9efa0fb665bb31cecc2547f88c25410051ffe4f6f4209020981d7407704773816349ee0ce20260e876999e18775820023ffc9ec08405073f81d241d4e87561bb3231e89ec4858902c64dbd928c9307074bc3ffc9e5a0fd703ca81e580fa84f52463d13d5067e60fff260e0fb782c482c5e6d6c3ffc0fd8c960077fb3cfc1e8ecf4505ad0d2658ec21dc00fe728d98e5243ffc0b120b5a058b8996490e43ede09b2053007ff82d686932bfcd02b087f391dfe8e6e439c21b880dca06e40e6f22c5c1f6eb71f92990b97678792de89e4e4f2542ecc96185cba1761e2e53c64749a33c3278881e990b1a251907ddb3c680f04b71f92b30b5b3b333a4d19e193c4432d6bff044ad8163416b73b729a5eccc74ccb0c7a277ea12b80f180f2e2780a14c80a620a5f052d81dd91e0c878661b70f0f82c6894640f1c858a9d2d040145cba16349dd884b0025881e609db2ceed274b227190b140704478f2373c0e324a160a653a9e08028b976771a2b1c0ac8056607d7472a8378037b99c653b8676fc22b823ccc4280b504bae98380fba999b0b5b7fe737c0565a8505906b41005172e84b00258812c812cc07989d0542c12764a7b710d8a86c8433a033d80d0a067a6e354ebc0a0fa69b85ad82b9d1c5c8e2f438c2371c0dca06e6037601bc01bdcdc0e19ce8cee433d219d019de0cf606d381b640d910c9e0802848047ff810400822086f021c01234091c0ea603aa23abe74cc1005172e8fff0258012c40964096603ca01e590f304e824777216a8884a13863f86cb3e0ac225a2223f040145cbb37189cb684ae0258012c40964096603a081d701d760f1703c681e440f24081e272e33a090b193a0674963c1e0c9289c64380a38190dc406e506ed01be01c3c0e6e037801cb8201c06184617adc640c0c060403c2219550cc20c1f033501e1513fe18fa044fa42ac112c8a56024e01e2126420a8602ad2676c48ce356a96ec3c7a08028b97671b22b18158e056402b303a581d9e078c03e103e7c0fa0081f272592dd83e7419250b180574438b238bd0dc406e5037c038f81cdc072e080701861185eb719030201955183e06690c7d042ac5a3c10050900ce2a4437810e0091a048e073d136990b1822564fe19ed582403387d122e048c075d03b381dae4e2125bb076982c605c1c942c12010c92cdf14533814d81d8e078a03e081f109b72857902c6138449b3e1e7a9bba4dff03bd2256c0802a47d45ad883cd0e2c87185062821f80dc406e6044fa1b841bdc2b9b104f141f0ca387b70250a8e2e46e38383c9a9007a8428087e5d40d406740cef2466824021925999a8b5f02d8016c816cc0ed603c803e780c9a4d2f03d12163499aaccd6077da15a09baa941f4673a33b90cf486740677833d80d840da79b9319470f6e04a150b500e2e46e3838ec2c608c3e26650c86858b05c1d23ec1b640d901edc9997040042030219c0e780e7f074701d240e9c4cc70200223fd080a04859b5d0a66074701e280f8207c407c74d9085a7016942d30175d43bf4c37a5bb0e9787ff81e540fc007e625a98fb787ff81f861dac219c0e800e8f03a503a780ea44d8f0e9904804324b34bd14ce0534029b01e280f820f8e07cb8327c98e08c7a0337136381f0ccc6596ed058c26c321b851b9c86e206e781c581c9d20a29aeacd81439221b880e2c4a16080292854717a1c658b4a86e506e7815840de007040272220ec22841005104ecd4726ae21c051c0c8704437101b941b9e070803920395c0e5c0719267221005172e8857042d815c409f805da46130301830b42e5d09c889c7528d135350dc4072402ed230183d6e8e2f437281cb80c3085619a710dfe070701c583d6e04c543031932a3d6935103d013392172e8701438121b881b8e07240394015a00ae8857102ed230192b841005172e84e444e3a946810ac05da444fa8300f5bc12010c92cccd42d8016c816cc079007cf03ef81f8c064d2442231e80cdc4cd1266aa2c5899e44d0a4380a1c090e0886e206e38373c0e480e37038c815a008028b97457da15d1180c05da42b88cb68413c100509c889c742b4133e8104e897f041d820f8097c057e438e21b940e3c073103160b2f8200a102810b605744717333811b8e0e3799c70b974370a37390dc40dcf038081c581c6c0e4e02722271d99c605da42fa815a02ba42e5d180c0bcf15f7040145cba1c590e3286e206e781b840e4807041968082785adccd4a59f07d9858b04bad0ad0921a0b480c7a21ffa4e882aaccc3a663c969a14604009ba18c8686d3a7ce036ac283c4a2a8a3e162c94660af2050892d30fff2647214c814b40a5e029812de8977c4cb843c89257c3f0532c40ee80fda03ac03ebc0eea07e591070fff265483f581d4e0edf03b803e9c0fc3220e08028b974324acf0d096004b104b303c5c0f24079403cc01e211e1c8f074507813890e02870243710371c1c3c0e6e03869323c0caa854a45db053e3f790fff26152169098f884ae073f81d701e2c0f1703c681e440f24079403cb23cbc0f304c6502843a4d87ff931bc98c68a66074703b1c0f1407c103e201f251f2e4c6519e18f9b87ff8219c1cf40740074781d281d3c075447570f1d118f405a589cf0fff262b03f581fae077003e401f500fc007e107e703bfd92b88c7a98134c31463d014c414be0a5b02d292e60986ecc3e262522d7c1f3f30e298864c3843a703b580f200f8707e3495a83a481d980f1807c003eb495a822881cf01d740764076b83b9a4ad51cf219945a682d38175c131b81de40f01256a78b83fca19e181e090fb0077503f2c2878200223fd1ffe4c1b44070203c120e048403ae03b7d0ee24c1d19e18774863d0162a5bb43ffc98148b5f074f03b5c0f2207c407cf81f780fc087e224afa3be90a620a5f03d0b2e2c3da4162a60143ffc0ea8077003cb01f240fa807e18edd040145cbb2ee892ca4b7a25df12f610a5c052c25ecb2fa5096004b104b303aec1e2e079203ca01e600f348eee56b403c390f108b5e5b6337661e2e0ff2892bc33c303c123ebc0fb0077503f283e6c7fda8f7e42840f1d45b361eb21fff2f5a1ffe4bd003b801e580fa807e103f62b2d877fd2ef46ecc3c5c1fe5125786786488203c123ebc0fb0077503f283e6c9152c3b319a58f1d465741eb21fff25a21e2e079203ca48a287ff831e80a620a5f052d92ea1095c0740075d01e280f180790079301e551e5c0776478332e2c3c343ffc97144b9825bb218641d5c0ee6079783e5c0fac0fc603f403f590f48878065c58f6f87ff82b180e940ece03c681f041f3c07d107d3a1f541dec8f3e43d92283e1a4c3ffc14cc0e8f03b203c580f800f8703e301f211f2c0f3b43d821ee90ef28a0f869133c31f5f0fff025701e5567861e6608028b9747ff92d4d096004b1073f81d040eb80ebb078b81e480f2cc9cf0c4985fb8474026842411260051e0e86c24507819d00d124b5b429949b587772138916b60701437101be0223e058d6e290fff259f03a9c0ea80edf03b801f240fa807e124e78624c2fdc23a01342120893002c76e036130ed40ce849b61dff0401424032be5082208670437810e0091a048e073d03a981d5e081624e78624c2fdc23a01342120893002b2db474321b0919de0a0f033a01af00d7c0689258aa14c814be0a5b039f21d190b1a095b112b262450de084d13ffd0b9642c7126d40e7c8b5b09bd2163412b618434c28837791bbe86f0437927f0c0a180b9f43710371c0dca0dcf05db01c901cdc0dff07030397c206658ee172e864964efa1364141e49f5257222ebc0ca2065203ab03b9c312617ee11d009a109044980161da81b0993ec1e0608028480655a22098114e0454024601cf01dbc040e02450624c2fdc23a0134212089300286c2433a01a2495848532052f8296c1d6c876143b1280610de88dee437101b980e480e07857149b5075b22d6c11f696d642c68256c0de886f6427901b880dca0dda0378138785cba1925954685d606530329c0ea243b5239e0624c2fdc23a013421208930028efe64db86c28200a2e5d94d48ac702b201d240f8407d0020682e98312617ee11d009a10904498014361219d00d124a7724da83bdd16b6057542c68256c0e2c8e2e4717a1c610e3286e206e381b940dcc0dcf0737037fc1bdc070408070df0009c8902b098b0532052f83bdd1ecc8b5b02baa1c590e3086e2037301be01bdc111f6f8104804324b28b10b6005b102d901d38312617ee11d009a1090449801616690ecc65b686c24677819d00d7806be0344929410a640a5f052d983682c703f7d936a0efb59a582d6c0b1a07ee43f823f791fcc8fe743fa21fd50fec8fee47f7a1fe10ff287fa47fb23fdd0ff88ffa47fda2e590c908b760c2881fc9173e8ffe216da1ff80c5c12320fe3496a47470624c2fdc23a01342120893002c2cd196da1b091b0c8cef033a019d80d7806be034481ad80db8058e2502926d4172c864843bd2163441e684390c2882e7d85b6862e135083259190c85b405fd82ee857d415480a640a5f052d90eb00ef487b147bb22d6c08c0184e0abf023ed16ec04644ded0532936f0400447fa114408a408a6076381d981dac0edb03b9127990a640a5f03ad30d243b048e4008f2075a45ab88b4c2d1616c1911749ce64e892758939e8451076381d981dac0edb9391073c074701d240e9c0751934d075603b910eb641143af81e8c07a203d281e781e7e49a624d92dd90301e49bf42988297c14b643ab316b49b424d988e804d08180161d681b091dde8674034489b592c9d0c956e5c1d7a080088ff64ad21148114c075e4298816a00a102390023c8ffcc3ad4100111fe8404021a810d810dc0806040381208120c07424298814206e5c05a81bb088e407fe60e7b64c3a1b091b0eb74c64ba819d019de04794683836bc41eab76811ad0b9642e4a8a2d16f406d85c24a19d80d440d66035d036781b4c497602c322f680c6890344df726f3172d06c246c32361d6e988674033b033bc1b5e0682107aa9a0822e4283c0b1b15aa1e2c07c859e18f9a8200a3ffc08203c740ea933c30fb105ae7f9b33c30fc933c31fb533c30fd307ec42d63fcb83374822a4a681e09095405a802840163492a0338d126307ac8a0fa9994508e8e8211cd0ad61ffe0fd703aa01f50912888e60255014c016ac3631455d02af80ac005610fe7219c01cdc8e6f439c21ce50dc40dc703728373c1bbc0df7038b039981bf606e40393037d8679e0fff1271324901edcb58d248e8e80c7bdc10054c868629046301919104eb041663108ff424023ffc0a18358d07bdad8901eacc8e94a0fa217810be0474023a8339d0cea8cee433a019d819de068d036101a480d440d16034e01b6409ca48f402e422dec121c891f029c01251123c84390226a221c089410340f5d048047ff82d9c0b6a331f080ead3c109380500048f323283d74100511fe848047ff8adb1153e0500198a0cbfc0f5cc8c645b3816d49194091e424e01128121c844d4344a34590872043e033a033bc104e8cf70677036380ae024df0aeb0401443f824dd66341136080288ff4240217210b740b7b19a2122f0121c891f662104004200a2e59172e8689468b219d019de068506db833b81b1c08ef53818233c173e840942f481051821c3ffc9112489d478b81e480f28079643cc01e695ad00f074507b72087ff922481fae075403e481f500fc20fce03f623bfd0b590aca910833c31e2e0f1d00fd407d807cdc88a84adc2a7a15a878287ff812a89106879203f0acf0c3f2cc9be4404cf0c141e1e9a1ffe4827241803f5c0ea807c903ea03f380fd88f4764268162847400b5607ff921893f9c8e6e439c264c10dc406e5038081b900e4c09c7523787acc1edca44890c3342c69150fff073721ce1326086e203728259c0e0206e403930271d453036290f5981eb91eac8f7b44ff829bc150cc87a1ffe05a41b18a7f391cdc8738437101b940e0206e4039307695453004e444e3ad8a448de058903d72259c3d660f5647b7227fc1ef6a448053782a182c4ac87a78b833c31e3a01fa80fb00f9b03d3216363b2416a09a5c3ffc1e2e079403cb21e61d26c31e889ce0fff227a11d441fae077003cb01f240fa807e107e711db8901eb26f61da915b877fc33b867a081c68eda858907ff90ed41dfe84aa134205fb84818189311d0050496e4406c246c32361d0d888674033b033bc19ec06890348834b81a6c06a10352036bc1b7c0682034701a540d3c0d4f035801ad80da006dc06af01005172e8fff02d411d541e8ec64607b731eb48f9e8adf02b811f1c0bb4897e21e0a139117f40701437101b84104e841411d485db847b415d515ac0ad723e391f118f4cc779616718fa87ff86495877d1ede172c8b9747ff817690bd20b9f616da31688f6486e203808139187f204bc03d723d5913fe23c3480b0401437081ca4104e84d20bed0716438ca1b881b9e06e1039201c11237c100108028b9747ff82b5815ae47794380a1c091c0c86e206e381b940dc206ea037c01c140e480e0f03780209d0bb4842202f482f980812c78107ab229e80978478542248a110c9cc1201089a842e443fb6129202a8e9440b6087611eba2a9813fe04e609d90b9747ff81391138e84bc05f303d590bb4a40561df099551ebd0ed533243ffc8ed484aa880d0fff23b203d1d1ffe43b522b48eff82d40831449c48401438b238bd0e3286e203728373c0dc206f8037801c1031f461e21ffe3df21bab90aac77fc2e5d0a10473442eb02eb81dbc058d02d411cfd0ae004014c25239690e5c86e2037281b841c5e456e0b50184a4b0e8576829944dc872d2397d0dc40dcf037081be00de4cdfa08028b97638f22b1c0ac8056603e101f401f5c058d02ba216a00e2c8e2e4717a1b881b8e06e50737038ec0e5c100e881d040145cba16348a9245762377212c009620ebb078b81e480f300f074777212a8138c8701470321c110dc406e506e781be01cdc06f0039701c6431f4100e044fa30bd110e060902d402bb90aec8ace056d01628282486c246c3219d00cec06b9035b02c3d302ccb5e8c868401424022e5d0c92c6b5430e018781dce064c03c0a1e950ae004aa0299016282824b722134205fb8312606c246c3219d00cec06890352036bc1b7c068e06a781b708c8c07b8635e8209d0dc286e206eb837780e02070c235d21391157c0561025e06595270c1142097c08c60c91051a83808396809c88618425e2276a34a21db01df687a2456f816a00954053202c5050496e4426840bf70624c0d848d86433a019d80d1206a406d7836f80d1c0d4f036e119180f6a98554392239390dc40dcf06e71da58200a12010c92c6456331a229c08a80455022b0245c1d6c84aa029902b7c0b50058a0a092dc884d0817ee0c4981b091b0c8674033b01a240d480daf06df01a381a9e06dc232301d8530aa87244392a1c990dc40dc7037281c301cb40e3f039c10a180caa900e08c58c2fa32ca10050e488e4e43710373c0e2c0dce02b8016a08adc10050900c56a4244815c00b50134b4e7981c591c5c871943710371c1b9e06e1037601c10104ec5df242d45046863079e075f456a8200a12018b3e461a422a0115809140eb64255014c80b1414125b9109a102fdc189311d001b091b0c8674033b01a240d480daf06df01a080d1c0d4f035801ad80da006dc0324a17000b50458242bb21c590dc40e3e072312ed824022e5d0c9285c022f8230e818760c9e03c0a16a00954053202c5050496e440576534205fb8312623a00361236190e2c8674033b01b880d1206a406d7836f80d04068e06a781ac00d6c06d0036e038f81c8c458242d12251c5bfc12018ba6c5db4244816a00aec8716471721c650dc40dc706e781b840e4806ec038204ad5080285610957915dc272477008bac86e2038b016a02bb41b841cdc100e256b0eef4cb581e78095405a802c5050490aeca96f0e79883144d08189311d001b091b0c86c4438b24038185e86185270819d00cec0cf6037105d281e6c86890348834b81a6c06a10352036bc0d04069e06a781ac00d6c06d0036e035781e6ea40544ffa3d78717a1c650dca0dcf039701c1090b412010c9285b102d903bed0954053202c5050496e4426840bf70624c474006c246c3219d00cec06890352036bc1b7c068203470353c0d6006b6036801b700b500576438b21b881c7c05a0459fa119018b4047a628226df9217a0f18298915548ae4c56e1d6d457062b70781a2b6a3bed095515a68ab6456903bd016a1278515714d00941f4673a33b90cf486740677833d81b4e06d9036407b7227b4162933f4253c0954077a02d40dd0952de403a08028b974258012c409640966075d83c5c0f2407980777212a9d25c256e29f41005090088a7022a0245c09180ee7040b8122016af117a08028480629921048114e0454048b812301dce081702441117447bd14990f240fc705ab90f3865c286e146e721b881b9e07160727134ba29110ed50f980b5787a9040145cba12c0096204b204b303c5c0f300b57228503c1d0a623a4b48c8a34590d188cef067b036387094a0f546db031686ed0de2a09b2dc520dc406e6037c037b80b54cea611fe8b96432429a98121ca6ef03212190585b6062005cfa32590bd40a8e33c7064253410c868200a12011ffe04100208821bc08700ea603aa23abc5ab6058d02d443e082d202d38172e8649626da1758175c0ca6065383a981dbc43b51dfd444944a7815400aac0aaf08c8a2e1c0d12868a468b21a310ce806760677833d81a5e0da706db81aa81b7e0d8e06db112f01ffe075403b801e580f9207d403f090aa877fc14200b1a44a8225121db00f2407d007e3893a1879c37c0163301ed50f78b771225590fd43d142e590c90c46974f104014208010441d5e073e5992ada6a2431127c49f711fa89164499224da3b3cb775124d1dcf019208028b974258012c41d7644271e0f0401424030ae5114e0454047da1bd13a0237ba0eca0f1703e101f3087e01e7a3db8447f43b283c5c0f8407cc21ea24fba23d03ad81dee0eee03c0a4f98200a2e59172e86486233a2b1c0ac80ae7438c21b981bdc37c0163303d991eeeb7710320218840c40ff4208028480622b21048114e045407738205c091008fb437aa1bd9790a0dc7037281bb00de0b492876a840145cba12c0096209660206110ac1e1cc1cf1d3c231686ee2de2a08028b9747ff9108d096004b10259025980e820ebb078b81e480f2c8798020603bb9884e0f074298816340a10095b1d5e910ac1e1cbb9103c4223786f128c5a78b70460105c2df0114f482a2141e04e25293a117893ec1005172e8fff220622b1c0ac80e96076781f080fa007d4477ba256c0b1a0ae7438b21c610dc406e6037c037b99d4c9f252e6e18621ffe440503aa01dc00f9207e121da8effa1e42142087d08e9f03b603f1c65d0095b02c690f3865c2a47e26970b9742722271d12fc5b0a87e085610ecf076952cc44ad62b14134b438b21c610dc406e60370837b9970c10050900c3df21eca21bc08700eaf02c68cc9422741005090088a7022a03b9c879c23ee0c92c3d6432943b582c68256c879c297509a5a1c590dc406e165c506f446f721b880dcc0724038c27b9877d893ec0e7c0eb603c0814200b1a93e615ac0c5704bf19298200a1c911c9c86e206e781c041b9c09c7595784e4847342b982ab42f2867da19f90ce80cef03448464522e414c616ad0b845cb50cf564de439d03d283ce912b60b5b0a0b05615249606f4437101b840b1a729208028b974324b0d4d0c38061e02e9017500c980c9e03df21ee112b6058d0c2310de90e02870247032381d0dc40dc7037281b980dc206f80386839580de00dee19a6a227d08a08abe082e1ec79007a477109c886e146e321338097806e206e3889d80e580c260c2d04014240261388570957e0380a1c091c0c86e206e381b940dc206f8070b039b80e1a071413268447c08c008f742360236c123c8827453d812f933fd0d241ebe895b02c68611821a418800ecf055f8867c946216b6c7ea309c42b84abf01c051c0c86e2037281be00e5c111f02c6987487ff83f5c1e8e8f6e47bdac9bc172e8b5b02300492c4a4ec4360b4805a507ff90ac91fae87a543df21ee12d820a0f0b6e126d832129a8464341628859a42d5193790bc82fdc1893122e2600519de0d86435e01af80d9a067602c701ad80db842df45cb219211ffe062e062f89a84192c8b9f4643216d0415642da45db82ee82e680a6e057d210e485f80f47479b21635bab43ffc85ee0f5647b722d6e1634163412b61fe512230907d21742e59154e11914344a1a291a2c8674033b033bc1b2e0da706db835ec0d780d8e02c710b7d18be42da173f0fff032130b6c30a217e64df42e5a0c90862e13508325917f65d368582119185870b5b0a0b0492c3948a5013b3d123d0e030daf46db219d019ec06c2034604644c00c12f008c0252709c91f1d0f6e3755868b21a3119de0cf606c7083d570948db64d43059985570b9748ee2c42c272416aa159434593f8891d62d82168b11698256c5ac8416b208d429582d542a982d205b042d170a922e00a5ba445fa54784ad8b59082d633c5208d10a755ab301921ffe429547e72b57614c41634fd6c1635e3ec10051076261e1ffe4292614387c887ff90a3d850e3f5a1ffe428b614387e08423334687ff90a21850e1f9a8508850878f5053e062b051987ff83a9c1dbe079507d3908d113fc0560055b82aec64de8a0e0503014140f5c8f5661390b3003f643ffc18f4066e02989093d0a1804b41bada5b70268c06f4437aa1b881b8e0e16070f01ba41bfe0e3b050b0f60884a091914344a34590ce80cef0697836383db804de426302638149c3dee82c44c621ffe0f6e608bb03ac0de886f543710371c0dd40e1606ff811804bd012a14226015d508028ad7196e81005172e8ad7056b0209d0bb489870981842e87ff9083109b2411b03f6219b88132407560ae03edd14b60f56611283db981d691be0c908fff20b0a29bc0aa011914344a1a291a2c868c433a019d819de0cf606db836fc1b1c0db60b6e08f606ee23628064b21eb90c18678e1ffe0f47609aa3ffc18f4066e0298906dd6eb696dc09a301bd10deab3cf03710371c1c2c0e1e037e103201edcc174450b01540154e0aaf08c8a1714170e06894345234590d188674033b033bc19ec0d2f069d8357c0d6a0db70351035980d740dbf0677036381b6c1edc20e022c5c1f6ec1c707ab3073c74f08c5a1bb883ded11bd0462172c8648431f018840c400b9f464b21828cf1c100140e284b4026f2ffac084833452d230fff02283026c540a043907dba3d59096813362d230fff02e0106152322c14d068b21a311edc8cef067b1045d81d60d8e107aae1291b6c06f4437aa30f818b4376803710371c1ef686f8071f01bb01c760722046f1064408a0c09b1502811804c48853e053dc0ca858b812010c9285c00230098910a7c0a7b032aa24790b720b7e256f0fff20ba3045d81d606f4437101be082f08b1707dbb044914f404604c490fff204d8a81482243ede1ffe0f6e6051b058882d204505e45a21fc087d044e1bbc923d594706e14b41a1b8808dc08da06ef01bd1e31c1625fe4c3ffc141c411b03f63028d324cb6294b78025e80dc28dc64b41a1b881b8e046e046d037781bb620be443fa2b787ff812a00ab2055002ab046450d12868a468b21a310ce806760677833d81b4e0db70355036381b6c41371937904cc7a3c3ffc48ea07ec4fe72cc08200a2e59172e8fff026c9046c0fd8992644e3a131880eac09907dbaddc40a4a864159d3211900c4204220b4182e7d104e85e92ae51fce48e10e6e49a211809e658528847f211f9117608be02372d65824022e5d0c928fff2072216243e0614124361219d01b5e246f07a3a83c16e988c5a1bb4011806eb693460892098911ef686f4455f02ad80a7c0a7b0371066f50caa891e46fd038f81cec0b7e066bb007017cc8a7a0dc296834371011b811b406f408c388fe85cba3ffc81b80f474577215d9324c8adf251305c002300dd6d2db81346131221bd5594633cf029f029ec1b8e0450507821bb01c760722061f022190b724f2e0802848045cba19250b8004601bada5b70268c1124131221bd10dea853e053d81b881b8e0655448f237e81c7c0e3b039102df811b4115342240209d15ae40a402dc8166118ae05da431d02b7c5a342c5cfc743ffc0a184092204c0f1e81f6e8b171bada1bd13e621bda162e4c361ffe0fd747dd25b70268c2ca3451b058a032423ffc80be406d60320f1e81e8e8f5645378492c2d8216dc114c01eb913fe0a8602ad235691ab68674033b01b141b5e06dc11ec0ddc4192c860c47c30fff1e3d03d1d1ef688de0c932271d2d067ace80c83ff307ff83d1d1ef6924b0c93260792db87ace1ffe0fd74b6e04d18594660ee172e8649426c9012d18740c3b030f032781eae85010537812d0808607be4ac2a1bd10dc40e1e071f039195cfcffcc1ffe0f565fe48140414de04b4201baf70c8070bd8b03242ae69804cbddb45bd819280b6840030b9118933f990fff07bda2378678a168b0b41811f921a206f4437aa1b881b8e06f8070b038781c760a1679830400447faf63c74c83deb20078ae6909bc890e42123f6a82402243c11b4044a04a7237e90dc40dd706ef01bd0089a88fb445f88868346a1a390d208674033b033d80d8a0daf06df036180da806de571106484361236191b0e8674033b033bc0d8a0daf036e032596ee2062074f13ff344ad81634f9045c202838058d497d3fed03ce2297c3d3414c40a5c1ee60c9084a902a8046450d12868a468b21a310ce806760677833d81a5e0db706df836381b6c23d80f6e032594de404de5015218300cc8898e031f227185cfa32592cc219921ffe07ec4aebb63199e187ea8200a2e5d1ffe075403f083f387bea85a405a7099190b4a3dee44ff02a7c154c0501028003d590f5c895b058b83edd7c0e0f7b5fc7231f83db88c7f04db826e80d8a86c6433a019d81a9c06aa028b21495115c0464047da1bd10dea8dee43710371c0dcc06e1037501c900dd207181e9f815d515ac0ad702ed2209d09a8f6427bd63f3b462d018f80c600c5e1fab8fdb109380a960225048e87ef085ba02e421b091b0c8674033b01b141b5e06dc6ee3094e46fd237ed0dfc86e206e381b940dd00dc6039281c807a7e2d1a7ed28cef7e8b2ba508130400424022e591a0c0699035403638173e896f137e214590a4008ae04df223ed082c06f4522c88b6820021201172c88da1fa2a33bc1a0c0699035403638173e896f137e214590a4009be420b0fc0845b423fd0900864846c381b64192c85b402e422dec7e04243a7e0084640237023687e6286201f4ea1901136c19511b4f08ff45cb2fc0c4de4090e5f8b218847e4a8cef06ab03638676014960800840145cb234981b0e06d90370050814e3e0887022282e7d0d908cf6033d3f0a82002100574f0864046778369d1a4c06740a102339c110e04450204a1050104ea0be4370a21fc0dc4cb460900891f09a3091e8200223fd172c864847ff8f9ac7d3a3eb9433a01a341a5e0d5f035a81b080d9c0da70320218840c023ed804872ae940b6a0acf02e422bd916f405820583032590db086d9433b033bc1b2c0cee06c701025173e84c90be10400424e02dec0b90be0e437c21be50df486e206e381b940dd006f406eb01b900e4c08fb5e9f81178117e20be421101124085c84c604df225b8143e04094523ade4433ac23fd172c86484362836bc47c28c9645bd01828173e896f03108e9e10c808cef036a2361c1b74067602e425aac1a9e090e428b21270115c3e0e491f08fb8200223fd09008b964310016d074f0864046778369d0dac8d1e06c3836e80ce8067902e424a9819ce06a9036281b280d340b7b05cfa24390bd204ca048f8ae94137c8a474204a259c143c042202b7012510be0843903048f9b50894091e505f21be115ae08bf7bbb044d4c6233b78200226d809b83e594310016d074f0864046778369d1b0e067402e42341c0d520b7b0292a211c234c1001172c86485f22a19d019ce06a90362836bc47c28525464b21828108e0b9f4204a1884082c06405239851687ff81ad40d8406ce06d3819010c4206010b6e023fd0c9085c01f0f832590cc20b7a02e4216d4121c849c0b7d0f8390df086f9437d21b881b8e06e5037401bd01c7e0e4703930f4fc11f68b7f02d0216442bac10010db086d9433b033bc0d0806aa067701495108e04094234a1054105e049c057d24d180900891e422f021fc14fc08fb49bb97d08200a2e5d11bc05480b0c856152db806f4437aa1b881b8e16b843748269c134c05da4413a2b59e9c43ffc162e0fb74bf70624c3db837d40c8505a41e7b21471ee141a250d148d164346219d00cec0cef067b01b081b4e0db706df836381b6cae220dc406e808430b9643242f2a87b9686740362836bc192c854402ad28f850d5c860a067782e7d0c42e9e20c908d5a06d3815690c80854403108ed1c64b4f6a4324419211ffe124b0a0b05b707ae884e80537812d012b60b17197124d181f6e86f4437aa1b881b8e06ea0374837fc1c763d821ec78f67d3db89eea4362a36390a8806740677836dc0db223d8192d04004200a3ffc5734bd8b026f2e990098c098e021201eb9081284140413a15c0089210ba0d30bcaa433b01b711ec419210c7c0c5e03180eb2575900cef064b236e91ec4100509008b97423702368104e891e456b822fc10f6042144c322f382c0e2cba1ffe0f5644ad88d8065c48505089204d180de886f5565181b881b8e06ea06fd01c000e0a0e3e072301cc80dd20dff07078f47c7a7e3d2b024021925168cbd53453f829f82ef219560802848045cba19250b803d2d1e9b2195516fe84a602528f1cd089a865c021f0209d0aea8ad602ed213519c9c1005172e8570056f815c8104e85da445f810f8fbfc1005090085c005a32f4b416fe84a5021704104226c96f84bf6f1ce0802848045cba11b811b40827448f22b5c117e04420210a1304b77c100518b43cfe1e8c0f44908dc0b3e27170fff05370d65c7a0a87ae45431eea8200af41c0c788adf02baa2b5c104e842e444b81124139e57ba0c92866548610fff05370d65c0f5cbb2b05430802c32042e5d0c9285f4031e21359192e06651acb97188200a1201172e864947ff83ded11bc124b0a0b05b7012b632e2489204d180de886f543710371c1c2c0e1e037e038ec142c3cc107ab21414799605285e39231d818ee2635465d032dc0bb48ad612ff2165108bc08bf059d02479338eb68209008649455b02ae80a94054912d601955123c85b846cb0a6f025a0f27d098c3cb80294215082bce1eea09bd040145cba192518ec0c77032aa17690c540ad602baa15c016760827445f8b2e8324234bd0d3295e7433a033bc0d120daf06c383259663e8da209008b974324a5ae16c4e8542055b02adc1574054a02a4831dc78cea5ac032aa24790bb48c3e02dc02b582cc4256c08fc86f4437b21b880dcaa8260de886f6437101b940e480e6e039704038819c61290aec8570239b095b02c6843482d1633c526a9058d78d533c30eb3095b46c3095b11b00cb890ac486f4453f829f80dc496be3f44095b0868993d8537812d065b09a3c44e3040142402256c11fc8450441d024bd05f4cf0c7edcef2877f4862003108f1390a840a4e470f2387d0dc40dc7037a01be5bc942e5978748daf436ca19d019de0d2f06ad036380ab48b9f45370144409bc84c803c2a50700a90095b1b7585628324232597848078542a40ef55149c8609070f2387d0dc40dc711f0a389c0df20e6f033a0447c201c0d5a02b1229b82ad42e59782a055a4af3835690ce80d36035081b14173e84c8060b0137913dc84b409cb0b96429c01444781604de4697a19d00d8a25a4460b0b9f847fa2e590990098f05cfa1b191b1c8676067781a100d240dbf068b011a8121c85be0ce68664847fa192174f0864046778369d0da886d6468b035180d5c06d90370019d00cec0679067381a900d8a068206a781a680a143bd102ad214e40a700c964487260500cc886091dea81e154b22a1284b5188b682a40293913f4969e0e21054202a7029390a288e1e470fa22b8bfac7b7118fe06c54363236391b1e8674033b033bc0cf20d4e06ad036dc1b7e0d16036c81a980a1432dc03c22eea40f0a85480527238791c3e86e206e3839681cde100e1b20a181430c419217734854202a701518149c9f86464b238790b6c12a2437102fe81cb420740c3108ff4324215690a720538064b224390b7c060c0cc93aef1dada7b7118fe06c54363236390ce806760677835681b6e06a20355036fc1a2c069c036c8ec3111fe86485db6832590cac05390f7521508150e288b448721b880b6c12a2472d02fe82838186211fe864943308151065b0055a43c2229b80a70090e42df019910c12206f0617aa5311cb48605325d0b9643242ec790c4006211d9581e1576948d2f433a01b141b5e0b9f464b213280a883b222bcf22fc5da385071d9fc2e591b5e86d9433a033bc1ab40cee06c73a7585cb21921192c85441d97219d01ab4055a5d9121328173e86c6433b036fc12b611241b75bb0885cb21aa40d8ae9d2150c098e1d91015692bce0d5a426f219d0143eea9e0a1c05110523a7d9c26f4e9e10c808cef06d3a34580d380d46035701b640dc0067403548507012b6058d08920dbac7610078545430968565b013960c90baf9432b032590a8819e3596c015690c1207844537018140ac48c2e569510f08324a1955152e19e85445a1c250dc40dc7037a01be59d4c23fd0c908c7e062f018c00c7c3ac8064b219580a723ac94677834581a3c06ae06dd0156929dc0542054381e15753aa88b4487215780dc4091f02db04a890de80e0e038882fe80a8284f0421c81251115c23fa75302e5a172c8daf436ca19d019de0cfb06978353819dc0d8e1d51baa68324a14040a00078443c2a256c0b1a103b489201b940dec33a9437c21be50dc40dc7070701c247550065543029664854b99e883548a47834c836383db8779e173e896f026f213240a4016a308610b96432b014e475228cef034c81aa01b1c0b9f44b789bf10a40137a11fe8b96468b01a700d5c0dba02ad253b8150e0a3e03c2a1398121ca88b42db04a890dc40bfa07070277c0f08a0ab02ff012d02ce4cb121b1c06d50f6e064099d83a7085cfa132809bc8a1f148f0400432421379105c0a1f0288810250ab4884702a20149144ee325a172c86484673a19d519dc867a433a019d819de0cf606d3836fc0db206c80f6e019010c4006210b1d23259173e8b7b0543985683cd2b5a1b904e9240b1ae91e0cd8066e74093a07455d02af80ac22d684807214c41cdc8e6f43710371c0e180e1f1d0702e5974100eee5d1423168149e0788462f018c073f43a001cf522e7d187e20a7464325ff8a0fc23fd6e9838491c25233bc1a2c0d6706bb01b041b741f0042c50e1cd15de389405c7a2dd816f6090e5c57a19d01b4e0641461f018800a303c3a0a02050003c221e1540e88c2740df05aa22493a054298ba049cf20dc803cd416284e429eff283f06c54364219d019ec067a0a0f9f978f6e22fb80d8a86c64364219d00cec0cf60342836980cf4141f1349811e90c68846671df39965cea82e59730c141f0f6e39d885cb2e17c1ddcb8e0462d0e5ec730c1edc1cda2e72873aa141f145f880b8414e2e7e19ce8cee433a033bc1ab40d7f0361034580db21f0042c51f5f82808e67d0f0886740342835fc0d840da70643230f8737208f64a0fade1841160f1e42c51eff847fa12484de40b6e42c505c983242e10c732cb99f433a01a140d840b8f466309bc9192c86d8436ca19d819de0da606770507c517e202e108a863483242339c1b5e141f064b2a2fc18bc0f0e5c9607889cc8a19d019ce208a4a0fa0a78324234bc0d840da705c7a3318192c86d94677833b8283e91f20c9086c546c72947d0ce80cef02c5035fc0d8406d91c331969847fa19210c9439504657819680b6c05b4107aa3c7919de0d1603570243972be0c864f6e2a5600d8a86c843c2219d019ec05010342819e80ab4941f46c908ff46d3a36b90ce80cf6067381a20283e047a4c610963412760f0e43c42e4b02ad42e5972428674067381a240d8a06d206d78507c3db828bf12ae83c3972740c86436b296340cf20788431a21a6872587d0211fe8b96461f030fc6ed00b9f43c422f787258262f0cef0e49008f4925c171f0501028001e110f0a8a7a02a40b6d56c7e63ea4c5e18f05c7e88f685cb219210d0a0d5a03610369c171e85ca45bb02dec0b140f1e5c7783219187c06580310030fc1e1cb8fa05cfa66290c60141f442f0de180f1086755045819d80f0886840280823580ab4847942a1022b87160293e08008d8e4364233bc19ec0d16033d0507c3ed418af4933847a847fa7b7117dc06c646c721b210cec0cef067b036981a2c067a031a22439283e845611feb74c1c248e12919de0d1603570359c1aec06c106dd07c010b140f1e45778e1cd71280b8f45bb02dec121c8a771c57a19d00d0a0da70320a1909187c06200f6e23c3952b006c843c2233d80a02067a02ad2507c0a842115047b211e90f1088ae0232029394118146a08008b9646738341c0d8a141f0f6e0a2fc0c8486d4436b236b94b1a0676033c833d80d2a069a0344023d908f488d64427026f931928c3f05df12a2820022e590c9085c20657819640c828da7436a21b591b5c8674033b019e419ec0ce7036281a080d92069a03440507c3db81f62447b210643230041a05e3026f9173e8bdb05ef858883242325916f40b8f5c3307b700c848da746d7219d019ec0ce7034438608362a1b210ce80cf60342819e8283e81760c90b7f31ba60e12470948cef068b07c010b140f1e44ad816a8706c8c3e1c20032590cc2064959cb818610c0864e21b1cdd1e1b5e86d9433a033bc1b4e0d8e6e8d064845bb0dd3cce7c18801e1c8460028d21c310e1a86e206e381be00dea9486172c8648507aa190519de0da7467f834580d380d3e035601ab80d820d87036c836e80ce81f00436281b280b141edc078f2df5c12b6208b03c22e0110c940a7602ad2e030196c8b8f42ff0160016f6058105cfa17c1099004ca151f064842e1019640b6c205502730275d3de421ea0c908c96433082de8171e8649501882db96dd6112402ad27e810caa8542025a015890a7c3c3a18b437d007872df501e3c895b1beb816a86fc68620107aa33bc1a2c06ae06c3836e9bd8c192112b6208b03c2229bc6f2020f5467781ab80db2055a46638c96828081e1112b6822e0b1420f04a092434d1ef4defd0a02050003c221e1512b60a7a081dadf0d0dca070e028c22c98517c40ed0dca06f6023008fe82d50de916f3620f54677834580d5c0d87036c836e83e00858a078f2256c11fe86485bc48ce5c0f10b7aa432d33a8847fa2e3d16f6090e495122fe830c419216f3620f5467781b64192c8c5e03c42256dbc4c30f808c0051a438621c350dc40dc7037c01bd4223ecea60cec1aaa18b40c7b11ef219d01b4e1fcc03c4223780a5296b208fd055e0c7d2256c0df08eee43710507d0e180ce74677219e90a3006740677833d81e1c8da7036c81b203db826820c850b96432429a080c600c5e05cfa32590b6805394dfb0b965bac864887ff8dd10753c19211b4e98080dab06c546c7219d019de06c2036ca28c82d504d199d4c18c018bc9a76283e99ae16b6ae8a312620f04c00a19090d84918c4d43062e05bb82e3d0d848d87433a033bc0d8a06d50f6e064282c50e9799e18758932e064290628a5d439e624e254b781c591c5c8e2f484681b881b8e06e5037081ba80df00e26071f039180e520e5749450b760c07817253db806c246c3a19d019de0daf036a883d54d42190a19f6a3dc0cfd0c7a6e010b7602c50914c474026840a0fa5938324a1cb80e700c2f4f4c8618824023c1d09c4a5274380a38191c0e86e2037281b980df006f006f70227d08a0847e449790938228223f908bc221a0b5233c34200a2e5d095c04b00258812c812cc0e7f03a081d701d760f1603c681e441e4e0f2f05d38db950954da8e1c4e8714437101b940df006f66753113c12320142009c40f075b38ad9d01e1c852e19ac83c796d648a6e02af02ad814fe369f5b600da8d11cc361814afa507d19ce962542c6819d0150c0a87030c236dc0f0a963a45fd0ce902e9a8c3e191f050003c2a1634511686185b20a1b8809dc073946ef038381c4e0dcf06fb18d08324ada910a00078542c681861185e8605060f819551cdca038437102a59449cda886cc23bba11cc369d42ae35fa8ab78a7903c4412016d1e2b6c5b0c055bc0f108c8e56daa15240a940e66516421b8810fe7f36283e8ce7433aa33b90b1a0674033b033bc205686c20349034580db206e5039a091791cdc8739501c216280dc40dcf02a107c011bbc0df6023a34f083148559914f484a60f08b38d42808d9841ddc853002c6818616cc60f0e4ab32bb710e6a9061250b0a6f025a366099ceb3b2847fa507d10be0ce74677219e12c4a858d033a033bc0cf20551030c233f80d1a0d3b06a7035681b3e0db7068b01a700db206a605fd0cf21208684ea4248021e92848139a0c92b6330cab0649437c21be51bec86e206e38373c1c1c0709039c8277d33d05bc651168c1f33e70fff19e183a9c1dbe079507d381f506c26d2660a08d79e0a048a621c2c0e1e050b052999c6a11d4283e8ce74677219d019de0d3b06a7035680d3806d965eb055102aa015602c4a141f469934c46c2308df123d0fff0af003bfd0b4c12681afe0d7d41eacb5fd19c683d1d6574aa0744ff839990e6a87ae437101b980e48cd9e67e4d5f60ab8055e0c7d280e00df086e20733245e87ff8a81d4ca80e66439aad5f40dc406e603920381c6bc80f6e452f0d799255c271e1ffe35bd1e8f0629053d01005172ea4801503a89902f8024e2598e039991cce873449ad02c5c104e86e206e381b940ae00e160713038f80e520e57038681ca00e282f8002b121769454a22ba06378184821f684d5021607ff45a34100509008fff02860494c49002a075132093891ccc8e67439a22c5c0dc40dc7037283edd0df00dfa0737038ec0e7407141ac683ded664e2b7a428001eb96b2e05625ac522a5815ae091e4413a21fc08921136080284804324a29f814fe091e432aa1128089ab30c22a72a50031c8ac995a6c10050900864942b122a5c152c0655448f2189810fe12fd4226acc6889fc11d008ea08ee05cb23ffc24a624801503a899049c48e664733a1cd10e6a8b1703710371c0dca06e607dba1be01c2c072403948395c1cdc0e76038681ca01cac073a038a0381c31f4353d07a3a91b4453009c7427223db90f5c84c60f598259c24e60f7b47ab22a1813fe0a6f0b128c87919b40cdb0940236bd0db08674033b057f10d540da602e62471847fa12011ffe141f4673a19d519dc8678433d219d00cec0cef033c833d80d1a0d3b06a7035680d6a06c206db81a480d540d16034e01b640d4c06c809400d34969cc0f6e5a810d3c1154c050003d72d43c0ac48a96048f2247c10fe090e4226a221ca10423fd09008649453f029fc123c8655424e011280cc2090e491d0cc00226c23fd09008b9642a101538663e056242e4229f84e0612cb45bd82479173e890e42f48125165e8184611fe84804b12a14e0121c849c0a1022479110e087f089b040145cba3ffc0a18062917c0029e80a1205da42b12cc7015be22ba11528209d0c2407ae487da506809aa3dee0c90864947ff83d590a0233c807b7218a45f002b2d460782b38450c22885b6d08ff47ff827f80a0a0a061937a3d590f5cb34c4af003bfd0a60141f42d30339d0cea8cee433a019d819de068d069d835680d840d9f06db81a881b4c0dbf068b01b642500125312400a81d1ccc86e20392072910b120b1707dba4bed17bc3ffc692c15e01dff342e1a47a162467e2b26f426c81415a474d22da4543ffc1eac85015d5b09fe67a30fff09340920068720f4742980d20867f4729208008401447fa2e5d1ffe05c0132c82c5c1f6ea6841a18811e911ec8f6e4232022b80c52156647332399d0e6886e206e381b940df00e16071f039180e480e6e073b01c340e5007140c7d0d100282486c2433a01a240d6406b912c98be000bb4ab3742f4831bc15be0ad705a32209d0b7404220204a2b78323008af0587a24390c12049c023308a8d16fe854a1ef70fff02ac0cd301eac8a7a02b12971d2e7c3ffc62628b1707dbad0c41edc95665207324d852f0a3302500961267d833f2047fa3ffc67eea659058b8507c1f6e926807a3a8e4067f4324d19e6a3db90dc40a5e0737068390e6aa44c43730259c1c0e09c7514c07acc24e607ae47bda3d5913fe0a8605378c87919b6128046d7a1b611b6c8674033b033d819f6068d034901a304d4c090e53790119909cc1c910dc40e66540f0fff0f03a8e801f6eb10a250b058910628494c490033cf4cd99ca487ff827f867a08ce74677219d019de068d069d835680d840d9f06db834580db212801937ab8c40a0a0a0607ab21eb953cc2df807dba3db92848cb621ffecf2e283ec9be1ffe05894c9d0701073333699937acd300a0a3d5a65e40a6f025a18c3839224d108b641005172e867219c422b1c0ac807c203e803e981f5c050802c6b389824021be00e0007080bdc891e99d78449122f413285cfc39990e6c86e206e781be01bde16e00901055a42db170d834201aa890ec39991cce873443710371c0dca06f84825055c02af0447d45d80df64b87245e8397281950dca08da657706494383039bc139e0655453fa5b58280b34c844fa4a1c212611fa16b4c362172e864959b6a2fdc0bf80ca6065383a981dbc0b5a66f91ec602c50fb696ae818551cb4872e472fa1b880dca0dcf037081be01c5e06f20200a63e80b1aa6ea66cc8e9f03b603f1d833c13916578271e1c0e8a62172e864959a52187018740652075783b9c0ba4064c02c68cd6016b4321e0a0c647e1ccc8e67439a21b881b8e06e5037081be01cac06f003970b5654c8413a183a48da820041634523a874803b2b06682128585820a84098200223fd172c8458022c8239c121c86894345234590ce806760677833f81abe06b506db833e819dc0d8e021e09c0c08128b9f4567813240adc0af74583842982a88cbfc940437790de086e2037281c901c5e4d2e11fe864842da9778846301301244c112408c2209e172e86494637818d8b9641b090ce80ce70344b30b848f21128129c844d446f90418200236191b0e8676067781a381a1c3302422c2304820029d3c47fc10e424a410011b5e86d9554da19d019de0458034281a3419dc8c120a02cbca0872044a089b064845378cb61096814ee028b2151009cc0c9646571f078392239390dc40dcf037a0373812b60401447f211f9117e046e104f052e574906d9658b056c043f057e82971f99837801cb808a08618421c82fe857d43778226c94682ed489593daa1d3248de11dc427221ec53d660a5e053788e187bb44a0122e419211ffe0d3b06a701b382f128a274657060091490b97837b047e87ff8c7e50b1232b542c68fce87ff8cab40b1a0fd703cb01f85955c12f8133c209e1ffe058d0fa90fff193a219b00ac0056102c681d500ee007c903f623d1d3f9c8e6e439c21b880dca06f4038081b900e4c2298123781391138e87ae47b72259c3d660a6f07bda2a1814ae162502ad235691ab68d5e433a019d819ec06890362836bc0d3c06c4058b8b8c51f6e85a4190f0c8411dfe8877023f2119122bc3ffc63f8b27042c687c9993623ffc0a100a0e1e8f0fff02c681d500ee00f4745ad03ffc64803262058b8fb787ff89a104740324b0a0921b090ce80689092985780648c8eff452f03db92acc8e66439aa1b880dcc07240703b12299010c815237c2ab825008db6467b01a301ffe12530af003bfd316e246d1edd0fff0929857801dfeaa07473321cd50dc406e603920381c4530246f02722271d0f5c8f6e44b387acc14de0a5e07bda2a182c4a0b1707dbac879250085c406d7aaa6d0ce804580346a3528200223fd0ab48d5a46ada19d00cec06890362836bc0d3c3210443b821d8bdac2e590c9084e944ed2559517fc0bff027a02e7d192c863147c307014703a1b898a8c1b850dc886e20372839980e7079161ffe058d0fd9124b4a610fff18b601e680fb007e503ac81e990fd88f9b03f501dd41fb60a0f18c507678637e85a41147077001f76a66508faa1b880df00e6e0c7d0c4bc282486c246c3219d00cec069e18e301ee548588a6f021c8c7250dca0e06027228a6012ce0f5e44ed2b60517f47fd60de0072e16c0a5029237a7b341c0c908d037283d790de0b606172eb1b4439221b881bfc0701038b0396809c8861842f2b09c85cba767823ea86e2037c0c62c634ca46f4f6681c110c308c2f46e781c64f3141ee56342078251cc8892d4624447c172e98460c30ac65c185e84e442f901c1130ae15da08028b974c23090b130c28c2f441d8174017cc04c544e3a58986ffc7a6d284419b00ac2100e473721ce10dc406e5038081b900e4c1eb903dca1391138ea298053787acc1ebc8f7e452b82a182c4a055a4357233bc1a1c316d42d206541284477c4f9fc3ffc62100fd703aa01dc00f2c07c903ea01f841f9c0f4758a9219b00ac01fce473721ce10dc406e5038081b900e4c1da542d202d7862443bfe141cc5422676b35a08028b9747ff8c4cc1dfe8b5e0f7a0795c623086e2037c0c228223e0c8f46472796d1c5c8718438ca371c0dcc0dcf06ff837b80e0808fe4272220f8179c1316626085a409341e0a9895a33680aa2055405571e308ee00c4a024d0c48a0e028e07437101b981cdc0735341d0fff02722271d48de22980f5983db91ef6a44811c387ae8200a1c040e2c1e4142722271d15dc857647272108010b6495609c889c744bf2458838b27cc4717c1005172e864943390c38d096004b1078b81e480f28079805d383c1d141e04e24380a1c091c0c8e0743710371c0dca06e60737039580e5c0735030c230bd61cc8604032aa333816b4323a0c928608465db0b48200a2e5d616687c203e803e981f5c040d05d303cfd141ec3360c928ae6438b238bd0e3086e2037281b981cdc072e039a9e72905e21c591c5c8e2f438c21c650dc40dc7037281b981b9e0e6e06ff81cb80e6a07040617a1391098a8649585a81955199c0b56191d0c4e05ad0c8f85cba192561308bf702fe03a981dbc05d107a321851141e0e5a472da1cb90dc40dc7037281b841bfe0e0607178139116b4040142bb22bb93d007ffe172e86495843a187018740651032903abc1dce05d2032601e95141e299b4027111f5853077a45af2dad9841a3a7c0ed830770f45040142402c1e9114e0456048b812201d7c8a0f3a7f291e43a401e79141e1d9e05ad227287ff813645b64306543a401d941e2e07c207c781f250f980f9b4339016340a108bca08028b9747ff8c0b50cd80abe16b40c1001fae075403b801f500fc20fce077fa1fb10a602f4e0fe723db91cdc8738437101b940e2c0e66037201c9816b4062903232990d18de08c602ed2209d15ac587a0c928672066f819c40fb007e503ac81fa80eea0fdb032aa39b90e7086e2037281c580dc8072602c692a187ff8bfdc0f3407d803f281d640fd8878243f501dd41fb6174202d40c06519b4055102aa014200b1a25083c61050814228163411fea28e07dda99944d081412423d21b091b0c86c4433a019d819ec0689034881a840d7206d206d7836f80d1c069e036801b701abc28dc07af24bec2848090e424f2cf28200a1201172e864947ff8bf490b6005b2074f81db00f2407d007df81f851f8e0efb42980bc900f6a8b5a03148559944668e664733a23180dc40dc70370838f80e480e3b0413a165115ac05da42b8a9768200a12011ffe2fba42090229c08aa045603b82205c1d6c8530179201d8516b40629108c255991cce8dc706ff838ec130e8ad6165d0fff05ad0bad15e9a0fd703aa01e580fa80fce077fa14c00802848045cba3ffc24a6248011320a81d1ccc8e6743710371c0df00e16071f01c901cdc06ec06ff81c340e5018fa0e5221624162e0fb757bc8bd381edc862917c0017695c702b37456f82b5c104e89870c5882479110c0448046f811350b448abb02c8a4898200a2b580aea85700413a1308118c906608008b9645cba3ffc0aa20554094022e185dc015e70b12836bd0db086d9436d23db90ce806760677819e40c520685069d81ae81b1c1a17469d0bc60173e996d42f482f5c0bd40967025a81769161e8409456b017a1084c1785445708ef82862b7a85cba19255e882f2145fb817f01dfc853017922e408200a1201172e864945d7817600c380c3a061d83abc0f02864542980bc901ccc8e6743dc21b881b8e06e1037c038f81c762f26446301188104e891e42b80237c2d142cb915ae86ce0a180a6f177029e5978781925597a850802c6844f00c30a883465f27c9820022e59096c0bb70f6ca2769137684e6443b1ece8200a2e5d096004b104b302e9c1ddc853002840163422780c2f430c2bb7d0aa2055409402579c1b5e86d8436ca1b690ce806760677819e40d0a0d3b035501a941b1c1a17469d0bb801e1cae77428485599115c2d1f0733223bd2ade07884371011901c3c14a60968b00e5da82edc14f28f0e8314855991cce8dc70386839580a30853e0c110b964324aa52c0c080f0e4314855991ccc8e6743710371c1c3c0e6e0386819550a308cce03350307c14dc0a4f03c2a1e21131c0a860af386899481a84b6025a8661917ac8c0a1ffe2ead077fa3bb81dee0781077f2cbd82980b9250aa2055409402892c2bce162506d7a1b610db286da46db219d00cec0cef033c833d80d020685069d81b083f2e86aa0352836381a74068c047b211e90a1208ae02320b47c5c9e2e70173b82e5d1ffe2e7203aa01f501edc8f7b4f0c218a42acc97c0031c81624162e0e664733ab9947dbc1005172e84b004b30846078741634445a7b76172e8649430e030e80c3c217f43df21919156c0e664b56052883710371c1c7c0728172d01769176c0ad60cb6a7ac512ce5e16172c85e9056f86619168c84b605db816e813b48b8e443b1f6285cba19251ffe05fc07e7216350bcc2e5d0c928fff14f10b6fc5c7c8bf702fe03f390f6c858d446f0fff16fa83f5c0f2c07d417168f6e8324a18e40c6c0a17032aa14f845e2806a1ffe0589058b87c187dbc12010c928fff16fc21624162e265907dba90304d081412447b211e90d848d864362222b808c806290ab3219d00cec0cf607332399d0e688daf034701a540d3c06d0036e035780dc40dc70372894800df00dfa070b039b80e1a071403d7263e8454a0a0602b1214f814f60655448f211288a9c559924d0248054250b974324ab7a5175e05d8030e030e80ba4064c16ac819150b1aa66e08028b974324a1634445a1edd4258012c4096409660787284610a1006290ab3222b81ccc8e67439a223d90dc40dc70372834391c3c0e6e038681cb819de05184617a1ab814dc0ab6029f015695116065543c2a3338150c0a4f0f11040147ff8104008220ea603aa23abc5ab6058d3cf71fa40cab05624527a5ab0713cb2996abc256c0a102d2316a12d4c82402192514ce053403a401d941f1eb226080284804437810e05ab6095b113d0480437c037e8123c85493f7b095b028401634308c10d208688b06d0af2266516c7850490b48b3ce0d84867416be842341ebcad8146ef21bc10dc406e5037081be00dec0b5b57330450444fa10e4110e559608028480439221c991c9c86e203728373c1bbc06f4037d0373808a0889f482e010e4110e08274ab2821ec48963d7a1ffe07964339079a846d20be838621c350dc40dc7037081be00dea59ea1ffe05081f9d0fff0284075487ff814207ebc1005172eacbc568d212c012cc0741020603c390f348b5e5a5b2d45437c237d90dc40dcf073301ce4b4b41201123c8a7b5a73046c169d238790dc406f40713839985a5e23ea08d8293a0900891e445d828bd0e18870d43710371c1cdc0e672d2d056245170c8f84ad814200b1ab482090084a404a30227d08fc95870de1088608a10ab60fdda22ed054cb46d05c47b6834fc198642731ed98230194982402b4011d2c0ecf03e101f400fb08f6645af0256c0a10058d105e21c591c5e8718437101b940dcc06f80378037b8113e88fe423f2128882c4b3ac0fca075903dca3e6c0fd4077507ed8256c0a10058d086902d6c596a7a6e0c90855a4ceda29d8111c14204a8e8c9683390b3990f6a8b5e0230223382402b385091a0ea60757acbe82402192559a88a67029a01d941f1e07cc591506a403548142452341c901cdc791616bc2cd0165f23b9d667c16355d9c100509008b974324a18700f708c8f473321cd90dc40dcf037081be01bde111f5955237f455fa47082c6ac2382c69edd87ff81dc00f2c07d403f081fb116bc578208028480439221c991c9c86e203728373c0de806fa06e7011f911fc88bb045f11f78297029bc0968b27a1bbc86f0437101b940dc28d6a1ffe2c91474f81db00f2407d007df81f851f8e07e54339016340a1091d21ffe2c8243b283c5c0f8407c94f910f9b85af0163412b605080f2c015893d1496621c4f0fff163e01dc00f2c07d40f7a87ec85cbab1d10bac0bae075301fa90b1a0b5e57672c5c161fa1e690ce42493160182d780a10095b163281e2158c48c3e08300c8f846f047e8af80af6c2e503c7a44e2960f06778638009c0ac21330d040145cba2b1c0ac80fae03ec219c80b1a064945af02b990e2c8e2f438c21b880dca06e6073701cb80e6a0c8f562083d6d140e06184617a32ecb3dc57c053d63dde0b1a0b974324ab0a10c380c3a075783b9c0ba4064c07eda19c80c888e67439a2371c0dca0e560397014203e6606080c310b5e3cb12c2656120775961121d650ce405083de32c1d582f069c069f01ab84a96156a0a10058a04ad843484a321ef11f772493160181420172c895b0869094643de22bf147dda169057b6240c0a092638009c08d874cc3233bc0bb889c60aa212804af3836bd0db286da4c70013810ce80cef033c866191a760d4e0352834e82ee49e360a152bb84537812d0492605080f788256c4a320fbb55ed83df9308c10d10f2b81861185e908d05fd041ed1ebc919f505fa2628324257c0579a8d2f434c2579d0ce8067602a2034d81b5e069e027308e8864b41001172ca2fc44dda6380099219864204a2edc10ec09da469da1a791a7c8674033b033bc0d480d5b035405dd82ad414203de207ac44ad8ae8d079c2e5d0c928bf702fe03b780fd48672030a239690e5c86e2037281be0223e653608b4635e14de499a087c835641c4124b0a0b1ca482e0023780a50a4540b43042a08fd058a57311890090122fc523b234bd0d308699434d219d00cec0cef033c81b141b5e0dbe036e0361c0dac0b9643242adfc173e86211381819010b908c5e24650648538fa18c016f418b30c810fff15b6218641e5e0f9703eb01fa01facab6e07ed219c816b49ef2169c18be32250fff145f8a7941fae075403b801e580f9207d403f083f380fd8a9fd42d201698544c858907ff82c5c1f6eaaff03d72ac201ef6863915930ad350dc89253437281ce0fe741005172eab3742b902b5c104e8471159ea39990dc40e16070f01c90142c05da426a85299503a19193f9c85900737aa5c02d142e5d565a2a074fe7239b90e7086e2037281c580e4c5bbe172e8e66439aa1b880dcc0724038c16ef8200a1201172e85d0062782b580c8c8e66439a21cd50dc406e5037301b841bb406f80380038581c3c06f0038c063e8142c05755160215c0156e05490413a8bd848f457c0150c234c429c014e4504ea74b13b70a21143c419251ffe0a06152803ded55282ace45db0313c15ac2a99557521b850dc886e203728393c0e701fce0643a18d9573ca81d0ac22ae33f9d0655556d83d59540863821cdc873943710373c0dd00dde038b037d9534c1958181c274b02f427ac512ce0674149ca36bc1b7c05381413a9db938fc2e5d558e05da439321b940e701fce540f0480432423ffc0b8005e9056f831bc5532896f149ca29b80a9c0538029c829bc504ea74b07ab22d9c4edc2878424e0aa6c192c8661138c215843f9c8e6e4737a1ce50dc40dc706e7837dc0e2c0e3f0723837d816fe091e459fa15d510fe5c0a1b5e928f4eff0b9645cfa66180d8a98b245f90401424022e5d0c928e664733a1cd10e6a86e206e381b940dcc06e1037501be00e480729073701ba41cac073a037801c6031f41fce15348176915be0575456b8209d09a80449087da1135085c8610046f81955123c862611cc221fc607c100509008fff05db02b580aea85700413a105054ae8967025a03d59087c044d4210a112808c2247a0800996d549ca19d00a700ce70bd68409824022e5d0c720548151aa39991cce873443710371c0dca06f8070b038780e480e6e0c71a38ec0e280a160fe70269c0a5085da42380313c15ac8a66172eaa07432327f39189e0e6f439c2371c0dca0e1f070b81c98142c05da44d38a4f950ea7f391cdc8738437101b940e2c06e403931ca487ff8a83c1eac8a6f025a0a4e41ef6960209298920048bc8e66437101c90e524a81d1ccc8734437101b940dc206f803782a0588a8a5ca922f41415427c3ffc14de04b4149c83ded2c1e86393f3129ed07ff8a7a90ac01fce473721ce10e7286e203728373c1bbc06e406fb096103d8c3ede1ffe0b1753d116060c930fff14f3896107dbc2d6849004a120a10a782149e97e1191d18de0ef1295794eba1d200eca0f1703e103e3c0f980f9b433922ef85cba1925536685d605d702fdc0bf80ca6075303b780fd48672030aa39690e5c8e5f437101b941b9e06e1037c038bc0de4058d14daa9611080285a40c7d0227d08a08576457721078ea4c3ed916b44bae172e864954c522ebc0bb0061c061d019441d5e0ee702e9019301fb6867202c68a6710b4818de0ef10a55c1eaea45a12c20fba8643a39991cce873443710371c0dca06e1037c039580de0072e030c263e8451a089f42282a110304412010c92a96942d802d981d3e076c03c901f400fca867202c68a5dc31bc1de214ab81ea93e1a25840fb305a444d70c6f267f0724472721b881b9e0dce39bd0dc71c7f0e6e439c21b880dca0716039327b994b3a19c946841005172ea8d05490a12c0096204b204b30a53c31bc1de214ab81e114b080f1e4220a47985cb229bc096818e01020aa4e409c0a8de330d05a414a58a37478f464ac30c42c58528e0784489e191f8324a29bc096829390ab7844f0191c86184733218100dc40e1e073709f8432ac23fd4698a31d05438243908b0292504dda34bd0d308699434d219d00cec0cef033c81a901a9e06ae0687979c851d81484144c979611df0401548e210440b1a0b5a3dbb040142402a439104c08a7022b012205222a912146e8769858b248a9487a2c58e9fc96103b4c1005172ea2ef4563815900acc040d148201f3951ba96120af20b160ca281ea514de04b41477a169015cc87164717238bd0dc40dc70372837981c76072e0b1f230bd0c4c9062172c9f7e0c6f0778831c820414c82a13810bb8254b469b21a710ce80cef0342833b83be289c60bb8a3620b14a35639e606184617a9eecba5489c54a968cef0d39284c42da016d416ce05c1517d079a03ec01dd40eb2a3121b5e86d946db219d019de0cf60342833b9121416344a1025191332889487ddc2d3934041005172ea76e139f017250b4805a61442a12c0096204b204b301d041d76079a43c221634514207884ab7832391ccc8e6743710371c1c3c0e6e070788e48527c192550a48a6e02a70a1e109380466143d01e15511028934371039b82f0ca22e0900864947070396813bc8c2f443f8307cba8419250e100e6e45770626030285c0430c4a179423c119943d41005172e8ac702b2015984f92858d0313091ec57342638111c50aa080088ff45cb224392c7406894345234591a2e868c433a019d819de0679067b033dc1a5e06800351035980d740dbf06c7034e81b6c278d45f90401542c8a15d104c058d449d04014208a7bc917729f250f52858d0302991991a621510150e48ea31f404505422089f922521690169c283f03cd01f600eb2058d4a1104014240210f810fe107d104f040145cba9fcc504e27f013fc81420500c84b104b3017540f10956f02c68323922780e664617a1b881c3c0e570527a9f840a90309a080088ff4324215380a7026f202e421b091b0e867406778339c0d120d2e035081ae40da40daf06df034380d32090e464b25ecc0812845904b7023bd2cd609bb4233024e82a3a133608028b9753f8016344ff2226f4563815901eee8ae6431c81c612676323a11fea74b11a621721463a175a4f5d0656029c814213f7423fd09029e9208028b974324a9f290962096602c689f650dc40e1e0737019550c6c0649489e030bd183e066a03c2a293c4f961e2211fe8e5a07330186117f40c8f4647230f82ade8cb651a628c74150e175a4f710a86469927bc4200a2e5d158e056402b30163415cc87164717a1b880dca241803970c2f82c6a26f837103779278c16349a5c36dd0db88dba433a019d819de0ce7034301a600d508c920d848d8646c3a19d00cec0cef06738353c1a1c069946490400447fa2dec0b9086c246c32361d0d888674033b033bc19ec0ce703520353c1a1c069906af01569127617760477a5eb5120c9c7c09ca0b9f4beb27a7c12de0bba026481025111e0ade022c816150af41072080088ff436c21b651b6c86760677833d80d240cee03460243908cc08ef4a1021164088a1026080088ff432421b091b0e867406778339c0d120691069701a840d7206d206d7836f81a1c0699048723259151c17b30204a116412dc08ef4b35826ed08cc093a0a8d04cd8487211982f66224111df064845bd82de84de4963a064b211600a700daf433a01a141a5e0d4e46490a6f025a09cc90ce80d2f069d8356832da89bb42ad22ff8263a5f8211fe8648467381a241a5c06a40362836bc121c8c964547057a92bce2138119b85ecc31c013364d0823a03be3064842e4216d0192c860a03188151033242e5d0c9285c00643a18980caa8e6e4737a1ce10dc40dc7037281c581c7e0e47039302dfc0bb48adf02baa164059fc19210b820b7a064b214e40c440bfb196d0621144f0fff4df1064142ee0642830682b782c3417250d84867432c305ee15bd08ff432422dec94ec2e590c90a682064322f58173e8bb71372832590b685cd20c908cc7062f05ecc0a1416a308630400432421905472e8cae02da08ea5082a082f15f50b964c00a91710d848d864677819d00cec067e068301ac40d7806be06d781a380d6c06dc02c709ac04d7c06424320a177030a22e7e08008b964324218b818be26a1064b22e7d190c85b405fd82ee815f4841547530b96432429a983e58862e062f83259173e85b4029c92a682002116008f298d70423843185cb219210c5c0c5f064b230fc5cfc95750d8a8d8e4364219d019de0cf60342a68d92cd27b711b1c86c84677833d81a2c067a4b270b97473721ce10dc406e5038601c98c93c1a154814343a172ca01d0c911f7e4b25266a0ac51eff128f8624c2824a40c0a0f81b091b0c8d87433a019d819de0d2e06d781a080d2a06b0035b034384cc223da0c928a374517a315832d8285e0b143eee1ffe0eff429907ec85cb27b7041e0a47c52b70642832421729242017261ffe0589058b88e807dbc27fc3d743ffc0b121cde506281b880df01ec64b77100e473721ce10dc406e5038081c98f5cc3ffc1dfe8b4e0fd91fce4314839b90e7086e2037281c301ccc0e17028ca285d0c72191a0ee88b4e0eb5064942e00195519cc8e6e43710e778342a343d0d109959433a019e419ec06c5034d036b83db8957a4bd016dc0200a12010c92924b09a3023f9224806f4437aa1b881b8e0e16070f038f80df8070d071d89791157425f812ff019550ccc066512fda2cfd08dc08da046f0209d123c8a170517a146510760b1f47010649465b832e82cc419250ccc0665168d040145cba192515ac0ad702ed2209d08dc25e9050b8146518ac0590032aa19982d0431dcfd1c5b70249608fe4ce725c78200a5b7011fc9416089201bd10dea86f642baa1b881b8e06e5056b838581c7c0e46038681c50104e85624237012010c9285c012df0195518ac1f9108c40b468200a2e5d15be057002ed2209d18ae4f0218ac0b6f0b310649466b019a05a3416287dbc5640249616dc0a0b06128e52410051bfe0e0f0278a277d107613120c928e6e0b319f8c824021178123c854902b121c510dca06f62573181410451974901586f8847fa2a182068898e02ad214e032285ac64abaa01712be01b15190c86740697a58182d323898f6e257c85cb21381137e896f3f7f08ff46d3a36b90ce80cf6067381a240d10258308f5058a44a50466108a890e85cb21381137e85e01036251d85cb21921317c1f7e0321232190c42062005cfa2f7818b618a7192d0c5704bf05e88280095a8173e8bde3193040045cb219210b980c3f02ef01780192c976e44df23178080413364a3a26fe172c8648500b832190c848c5f031702e7d187e0c9646d7a1b651b6c86740677833d80d0a0cee47150b9645dd87b6546c426ee08028b97529381391138e9223129ba1b880dc20700114c07acc104e84d84210017d42bac1bd01c740721047f212b012ac1342417d0460129387ae50dc286e4437101b940de806fa4a4307014703a1b880dcc06f806f70447c47f483ed11dc1b15470a363a172c8c8651a98642826911dc82842516827227acc8ee48a3915740abe02b08403931ec0738439ca1b941b9e06e406fb228d85430151446b41690492a24e8127d893e50ac0939a211a3d7a201c8e6e439c21b880dca06e43b4b0f9b45a7077a927322ae8157c05610807263d81cdc86e2038b24e28e798831449c487164371039b83fe0900e49990efb45a707e5924e893401f3607e5499b115a49950401507124c2820021005172c8b97456702b5815ae05da4413a17a408440b9f4204a12e008b21072169c077a077d8142125f430bd497210062696a0da039326d5c44fc100541c41cf31062883b441c00827421f04508200a73cc418a06184617a92cc15dc934b42bb22b5c2e14393a0e2c8e2e4717a1b881b8e06e5037081ba80df00e26071f039180e480729072b839b82e9406e9071d81c881cac071427f70508124c22d380ef40efb492d0f9b03f287b98975c3ad9169c1dd619ce86784b12a19d00cf20d2f06a7065b50d4c5dda0a107bc22f8022e34314a41487172371c1c6e0e3b039805cf057dc1c592cc44b822cb01b8616b64bae0a628d661c5c9f0e0b29060602782644cc8fc7f6d17e47b71015416b9135c353d0cec1b520c6414960b588d9e09c89b77138f17c01171a1cd5489886e60dbba273833a01a241b5e7c020e028e07437101b981cdc07350324a16a4889c34581b0e7c620c0c8d8e123e6b7a09a2176a11fe86890866962c82a48b7f8344a1a310ce80cf60361036d825001726308a1cd60894247a0b94990244a10a5e052d0f5f8200a1c910e4a87264727264950dc40dc703728373c1bbc070107138376c0df40dce04e3a63e8089a8562442b027d91be419a02b1420ec443447d5367a1d9e02282377d0de086f24ffaa371c0dca0dcf06ff838181cbe12af44b311f5437101b8408a09eb9505f8e068bc285e88324a38f81cdc167c0cab0e67499b8a378737039d80e740714456d17b60e49050113770d2f434ca19d019de068906d78361cf83410010c9094124361236191b0e8674033b033bc1a0e0689035901ae41b5e0682035801ad80da00d0e0c5b823d9471223a50bb72100810ec041a0c8c0647415f485b4064b28e5d18b60662056f0b0f83242325916f465c60c420620411506740677836bc1b0e8a2e0b688f26080088ff51e1a29bc0ab4a3c70204a2118108e1759023ca1160121c99d345ff8188065b41001082c04b90bcc04798200223fd0c90a3a511d4a1008082c04150417820b808f28afa44eb227693e1405b4027321538121ca397464b222380c1804f942330316c266410010812976e0423847985ff02ffc41148e5e17fe0a7609d50ce74677219d019de06c2068b01b64f8342978bf84150097ec2e590c8486414c890177031241925156c8bd20d0a8d0e433a033bc1b5e0d874519068c023d28d4047b429bd01cc2a18b12c19d019de06c2068b01b64f804118849bc8b7c45b0855e45cd040142402209d1076044d42520896820022e590c400cb64afba17f8341a841605cfa2f58081288470a4b08664201043285bd05c8916fa2d888928738843f8937849d847a8ff1061884f304e682b12389d0e2886e2037281b840df006f62cf50b964f6e05d7d41ea864244dfa1780fdf421dc0a741252080088ff4e5e068b848741001459495e70b1288cdd0ce8068506a7035684648855a422c84a01081286d84264819d8137697d6435502878f6d410010d520daf0940081050ab48d5b4357219d819de0d4f068708c9108b208e70204a132413768a1e148d04004477a233c0812896e04dda28fc51341001172c86894345234590ce80676067781a141a5e0d4e0355033b80d4a22fc4bbb0661932da85ec05eb025b8081288cf0477a2878292423bd31ae63960800962502ad210251ab488cf32a30b964270226fd3bce896f457f10cd26030896043d844d84efa1528b78c16a5135c1461118c261e0b52058d44d70c6e149f0e66439a21b880dca06f8038a17f682ae0447d2ff84d6a172e8c8f4647218a087d41bd11bde86e206e781c901cdc07362305130f023f211b822d81180230507244393239390dc406e506e781bd00df40dce2d0915e70b129de78324a39991cce86e206e3839b81c1e14140cab063940d3067a4265033d80d902e7e33d019560900854c02a51748844b044d82402192545588ab6054b82a580caa891e43130181497ec12010c928562453f029fc123c97a20cab0480455b174c8240219250ac48a7b029f18d48200a11c0168c98c7442b91538b29091e8200a2e5d138e84e444cf826789414323d191c85f42563058c0ff7204c82c61ec68940019210b94981c0b9305b405ffa27b847fa19210cac0c9645bd0172116ce05b503302243914dc5e2211fe8afa42e4221dc97f44e0435542e5d0e02072a2c510e07138f2269080306a5035416098f6ea3a7c0ed805080200a7a5839e60c2f4ebea1b880e2c732e1bbc95a20de10450444fa10e4110e1043469da19d01b5e12802acb0b97427224858b0fc10050900886f021c044e8a0927bfc0d84a03d1b0f040142402229d120415440aa812804b12836bd1b6c8674067b01a140d1862de08b2102608028480422b012200a1074fa080088ff508e088910ac418510c52072e4f930c8f8240219250b6005b203daa18a4f88c1005172e8ac702b203d9915cc8629038c24cec647c1001093805451108a116431bc2041429c81440258009bb44c78102519ce9902433a035fc0d8419e4171f048047ff8875c43a20fd703aa01dc00fa807e107e703db91ef6926803148323d1ccc8e67439a21cd50dc40dc7037281b980df00e3e072301c900df80dff038681c500e30091e4c58a29ec08028b9742e0018e4254285890c8108575082808274238815c00b448b464c7d015d516fe8bcf058f01528130e893744ed856282402192514ce053503d8a18a499d423fd0c90a1c3433a01a141ab40d7f0361011e90ab4849e05c7a17250cb46792080088ff467381a241a6c06a1036281b481b5e215d420c8106042da849e049d023390d342e5d0c92861c030f017480f70a17f4647a846114f40e6744c3a371c6ffc2e59431a055a4af38356d1abc84e04b35819d819ec0b9f434f01b10176e09da02e4a13940b1204f84304885e4430e8f5743dc229e90bfc29b842fe218543048163442f221710284216e827ca13e1099004e54633829d8cba42e5d0c92861c03dc265952670323e172e864945fb83de90c288639039727c9864741f4038860508185f113c185f047a4343234390cec0cef06ab81b000d5c0d8702ad285850b147c1a0c90a031029e21968cf3c100108b88409434121194f95c24390d12868a468b2345d0ce806760677819e40d020685069781a100d440cee069d011e93f2ea142022e216640804235a08008b96422c81025131e042604dda5f590968846a111c24fe172c8a6f0af5284c12bce04c80d13217705cfc57c009680a6f028501569144e97951ab713380a31040045cb219210a720515464b225bc12dc0b9f4204a1320182c7c8e131c0a86422504e502f509ef83148323d2670146a080088f64c73047a8200284190ce806810342834bc1ab408f644dda15690a20041908b908ff434481a900d52090e4233050690a1298de100da14344ddc100125f608af022c01025131e5d021b1c06d541dd095b05ad883142284624c2fdc1edc190d05a80e79883800900a0c50e6f21141113e86e2043f81120fe6c1b912f82609e0ac2055c02af063e94070193b0df5040142bb24d2d10ae400a262a729208028b5b106281141113e887f10652215c085404480b7d05768200a1201104ea0be4251168386ef21bc10dc406e503709cdf8717a1b94378410052250120208028b974563815902ba42d6c08c008fe437aa1bd91b8e06e5037601c340de00a2f4228229ec443429d817fe32da11fc99ce145f209d46d3a1b591b5c8674033c833d819ce069a03441f9585cb232190c848c3e02f00188418b404e04cac83c393fb608f6423d21e21115c04640cad851a8b56070c8303207685cb219210d8a0daf402306484673a33b90ce80cef06ad035fc0d840da7036c832190c848c3f064b27d7c198c2e3e0882193709e10abe0807264c44efc36383db8685e1574100e4b9709fa8362a19d0cd242fbcfc6c1005149e8528421609ae8240239691cbe86e206e781be00de41287123d08ff4f9288f6820022e5919dc0d8e0204a12e85cfc19211b4e86d55003a19d019de0daf06c38807064b47afc408a86e206ef039683d8c96fc251706f8073707b19327e4a2e0ab4962506ad21ab90ce80cef034483438c5bc27fd00dc39b90e7286e206e78389c1bec18fa0ac50a76029d02db8cc242e590b980c5b345b11ab185d0b96432421a251a2c868c433a033bc19ec0da706c7036d80c848c864310201282db0b8f85431ff9829f0313828cc256c47bc36b940288cf60d111cbc347506720c890621064b2316c5cfc296c14be07be493687b8836aa801d19de04a9258308ff46d3a1b550ce80cef034481ab8232244c6084013162518271e09008649466b012982a6c15692c4a06ae497e1df186ef21bc90dc40dcf072f839b8201c18620e488726472721b880dca0dcf06ef01be81b9c7b1a15740abe02b099be872d2397d0dc40dcf037081be00de47b1a0c908d2f434d219d00cf20daf036b032190c848c5e031803259187e66b63f2619260df0247a172c86484643219090c420620062f018c0cf1433bc6c742ae8157c05610c7b089e82640b9f85ef0b9f8236094e86270518824021925156c054902a5024790df08df643710373c0e180739028c2313832ac2e5d1ffe05d6075303b781f9c87ea433901420fb9c198464b41354295415840ce47cfa11fe864842db02498192c84e942a304e68537855a861f06458342834bc137e9f4109c10670066f065582b1214650a4c285e307a7dd63eb268ee090086f8070b03878123c8a16325f08ff4362a36390ce80cef06ad03458898c1304210c1b151b1c86c8433a033bc19ec0685068b019e8c5bc1b840df07b1a172e864945fb817f0194c0ca7077f230b912b6611a11fe868503611f668f4c0d2f85c7a23d908f488af24b908ff447b262dcc87423fd0c908c9645b72331c124e156a11fe86484697a1a610d32869a433a019d819de067906d781b000d5c0d87036b032190c848c3f064b23318198e0b8f42ad2249c5b747b8420042f784dfc1f940f048f9b03ac81dd40fd40fdb21a50674067781a241b5e0d873e010e66439a21b880dca06e1037c01bc0f6347ca447fc19d80d0c11ea0d120d7a0f92090e8372873482490b6e84671c7f822204f98473016b8adf43a981dbc1846309506c546c7219d019de06c2036c817290b9288ff432422ddc0b78495e191e85964733a371c71dc18180c30965a326d08ff44930249c4ed412d0bc4c23fd0c9092802fcb0d8e4bf7233bcb32c4a00931423fd19ce8cee433a033bc0d840d1602e5217250b6a4bfa11cc7b6e16bc1e573ca704b509d50b5e3cf70b560f72a39b934ae86e206379247833707b710ab496080d8b170c0e2d0b560f4d046092adc4a2e08f488f6442701064204c1420f3dc50145cb416b8aea477cc5cb42e59096c04e045db84ea86ef21bc90dc40dcf0392039b81cbe4a2e131e10261cb4872e437101b940e480e063d731968104f04014240263e8250e0450444fa672048f41b850dc886e20372839680e704a2e23b89b7709c9040142b4825fc3cf815d208029574172f0bb602f42259ccb6c1005172e8e5a439721b880dca06e10392038bc15dc857642b4815a80bb48571104f0b9644c706bb50bd45f5a2d164d523cf219260c08439e0ce81aa63d062e5e172e86e146e7266c10dc40dcf072d039981c9c0c2f4647a7a0464742e5d191e8c8e4f2da38bd0dca072e0617a18610be25eea080291dc4272212f810b6209e0c929e6d439221c990dc406e5072d039980e700c2f430c2323d191c8cbb21cf0b974f20a1b881cdc1e60439a21cd50dca06e6039701c608e9c2bb9239e15da191e8c8e488d0796d2c3a30be172e8aee4f1d05768f2604018200a1c910e4c91db238904014f20a1b880df00e6e088f879150e6a873648d521b981b9e071806f7919c85cba1925191e9e38191d0b97438b0399815dc85764647a32390bcc0be70bb506280627114085cb212d02be0196d427302edcbc4c3ffc3bfe0fd6075381d501dbe077003ca81f200f920fa703f081f980fd892804b1282d681b5e8db6433a033d80d0a068c0f03849a01ffe15e0077fa62dc1edc86290647a39990e6a86e2037301c900e3072923b4a86e203921e0087ff849a02bc00eff4a0f83d1d3b8012e039491df943a503b380f820f9e0e938faf8ef6a29981d1e076407c38749c7cd42f580bd8291e080088f6423d21164c72c776d0ea4076e07c703ef83a4e1fa6080089bf42702132412dc10261a76869e433a019d819ce0689034318b78200223fd3b9684510229022981dac077103ba24a0116b40daf433a01a1408f215d40eb51d484ecb81d640eb00f9b03f281dd40f320fda0b12816a0edf41c9936ae620239e6061845cba76640f04941f03d3276783b4a86e20392039b839489033071721c651b8e0dcf06ff81c1009c889c7490b0179436ee131608028701038b0271d15dc8576442d92908370a37390dc40dcf072711f58925850589a5c192516b41d7943a703a7c0ed8079007e30193439e616250617a18613afa86e2037a01c581ccc1d5605772323d0f448b270a0f83bed12b623fa0dc20724089ca4b0ce524100111fe9d684433810d4086c073c074701d5439e6128046d7a1b610ce80676069d81a88e784192534c2874803b281e281f2e064e0b12873cc3ab6079e4a0f857503bd430bd0c309d56437101b84e9041005172e8701038b01ca809c889c74975815d90bca0be6042d8405c3044215c413c100509009d2c445381158122e048c024401dd516b4064942e006a14185e86184b25239991cce86e206e381c901cdc0e3b039104a2c2cac0596465f05b98e8fa3ab81f2e0fc607ed22d68350a0c2f4934059291ccc86e203921c7e824024a012bce162506d7a1b610db286da46db219d00cec0cef033c833d80d0a0d3b06af81ad40d8406a2035501ae80d4a0d8e069d01a3039fa848d0247069883acc1b880dcc0724038c134b8200223fd39ac8435021b03a380e9c075845ad073c11cb486e203709ce38324a30bd0c30860905fd013e0349e07444743a307c0c0a0c070be48655872d21cb90dc406e503921cbf86ef01c5808028aee42bb22b5c104e8857113f1c734e3d0731d0e488e4e43710373c0e2c0dce0200a16a015dc8576456b815c0413c721c1f3607990e51016a0397c872e4372838bce52430bd39761862119c11ea39461ca4438b238b91c5e86e206e381b940dd406f80713038f81c8c0729072b839b80dd20e3b0391039580de00714082493fb89490401894c1c198370a1b9133609827037101b9417f407ac472d01ce0185e91f5094581824209207a647dda3d79342e8b7b02c502238171c84f94587213680af4276a16b41c810617a71f9227297b60dc3072e4372959f82de059c8617a44e50e6a86e6389f079003f2a2d6838860c2f4e2aa71a0200c100511fe890e448f871390f2007e545ad0710c185e9c554392239390dc40dcf037a01c581ccc0dce0647a18a40f6a98b7077da2bb90aec8ad705938209d10b423ee22728e66439aa1b880dcc06e1038c12a182402192537301c0645ad0705914ce0534029a81e2838828e5a4ad1072e8617a18610c120bfa0e1921c910dc40e27073301589191e862903d8a62dc12b61dea22728e66439aa1b880dcc06e1070f01c6038320f864e1304ad43cf42e5d358207a842728301c208005da47ad217c417cc09ee4527826387bb42e5d0ad00c0632bd0b974d42830bd0c30964a473321cd50dc406e603920395c1cdc07180824830990be415da0c928f9b03cc86ed4185e8618430482fe837821bf2439321b940e7006554302018141f7687ac4d6086200d31c120137a48e6e439ca1b881b9e0dde071381c581bec091e48fa8698d37b20fbb4d60813940f58904007af227b937aa098e02b1215247bf42e5d0ad01a5742f905748d6081eb109dc1142172c8b974324a19552066128b030101eb11f7685da42c5021dc247405e9057d227690bc22e7e31f486fa46fb21b941b9e0726039c86ee036b6698e2066128b0d6107ac8240219251cb48e5b4397239790dc40dc7037281b980df00e16073701c340e2a091e432aa63e8361207824c5b823d90f7288ae029f031580ac4851942a48a17824021925193e0c970daa26d540f321b73472d2396d0e5c8e5e43710371c0dca06e6037081be00e480712070301c54123c92af04e3a13910a981b7703dca1504316e0562488f87828200a2e5d097c097e24df0c2f430c2183817f41b6a473726c9c0dc4188023eb040045cba6d6c3100128b02ed240cc1f768bb603d6248e80b140877057d255c44ed46cf10dc411f5439321b940df463ea369a2e5e172e97450d31a6c910ab8055e0d9fa2d68350a0c2f430c218382c948e66439aa1b880dcc0724038c017690bc82bba36768e5a437101be0c7d430bd0c308609060f82fe81ebc9b270d9826b041f7699c631f50400427281eb109f09033422305ff0081299180f05073946e7837d8c7d42e5d35d804e50d7f01eb136320c2f430c26c210c1c0c072e570480472d21cb91cbc86e2037281b980df00715048f215300ac48a7a03dca62dc0f048b5b329b0c2f4819a1824183e072447af21b8809f08dde0443889f824022d68350a0c2f43048307c2c948e66437101be00e480e6e048f240cc34be0f4e47a7a26384f7412010c9284e80d0ba6af035ba8b5a093406a14185e866a0b2526a801ccc923d123d04804d6586b511cb486e2037c024790a981a68350504804324a30bd0c30866a05fd06a80123c99c6358506e146e7266c10dc40dcf05fd039681c9c128b07dda48e810ee058a057d2533cbdbc1001172c8b974324a39b90e7086e20372839681ccc07260617a18610c120cce060f818380bb48bb605e382e7d32da864402f6012d41ebc8409422304f985cba69a035048b5a0d2f86a14185e860e0b25239991cce873443710371c0dca0e16039201c340e240714050b859580bb4856245db0150533e265b62208136048cd190d87af269f81efc85a834ed0b9644c7057c01376850905dd8291d17ac2e7e34e20fbb4ca604a2d32a61c92172c923a043b8692c0c308bfa04ed2162817764c46183e0c2f472d21b883496684a0f4c8b5a0a0804c249a5c31b8191c8e66437101c001c3c0e3e073b1a2485cba39b90e7086e20372839680e4c10f90c310400447fa10d0086c275e1cb486e206fd01c001c3c0e3e073b02df80b500c7602380454d28308cd744fb9906867786ae825b04e08200223fd1b4e8dae433a033d819ce068903440243911ec847a4457928e8324232591b5e867406cf8369c0c48321a09c084b6343d0b7e0238141885c7a19090b740c5a19af040045cb21381137e84b502640263ccf4c33b80d320d8e0270212d8cf3419251cdc1a070cfa865585ad114685cb219210bfc0cae05cfa18c032041201172e8649437c01c000e0a07080737039d8123c89ce032aa307c2c3809fb44d7a12940be8335e183e19b2437103968617c100108028967025a81469081288c6021108278ccc0b9f860f89fa85bd8b8f85cb266945cfc16285b742de833242e7d192c8d8e467786d985cb21b093322361e11fe86c24362219d019ec068906af04c6c487423fd0c90893e0547057e45c7c5010386c13d449fc2e59137e99a545ef17ff843f01120413c1be1235606fa46fb21b941b9e0726039c928b8c7b0450846f02d5c320c852a43710387d0de80dc706e301be4b494460c39341c140e105c260dc286e2072d061885cb234bd0d348674033c81b140dac1912173f19950801040045cb21a141a5e18af4cc5011e911ec84e045cfa2138083206c84204a33d833d41381137e84b504cb0409833a033bc0d8a0699036a82e7d330e26fe172c8da70c57a2f7832142e591ffe5e8230282e3e08008b9644b3812d8096a0a374204a30f819ce867a433a033d81b4e06c809910c86847fa1a242260064846d7836f80cc8325a1ffe5ec60a9419562e8418b50f4d118e171f0401441d020ec51b42e5d0c92861c030f051986bb835e80b1c16720bb485f215cd16580df1070c4b5605298342a343d0ce80679036281a68bafc1b880e2c4bae0ce84e0a0e7086e508cf91b988cf91cd839721b941c5e4bae25d6906211fd06c54c800d8e8200a2e5d158e056503e721818c96c397d1b9e1bca20569846037281c98819c273c4ef4449032ac64d0707c163008822bfe1b8e0ddf08a1044109e3115c1c1d19241cdd046c0a51115c0cab058c02209729872da4ac04efc17a132421ca23020176a2d8213920e4886e2038084e48386a371c0e0413920c0c0b160c3108ff45bb02dec31ee49962278186211fe88f6423d222bc1274243a2560396e172c8648430d030d8320c124822e41c910e4c86e20372839680e70100e185d0e1e0a550b9643e901f585cfc339d19dc86740677834580d0a06c20c4a05ca82402255c12b4247a115e243a1bbc86f1437101b981cdc0715319108ff44dfa1a650d348cef033c81ab81a1e055a424888f684578233c204c6378c70438581c3c0a16149f0501025a166b8697a1a690ce80679067381a241a1e62de0a7005b5021d0494848f219550c6c0b7e19af0480444f21128123c8a7e02b1213e84ef462a8200440382b141c001c3c09ae0a5506e21bbd050a144d0400447fa23d908a40da746d7219d019ec0ce7034481a2011ec976508f5053202988eef83100c96833a0d2f853d8118851bc10010d0a06940697823d9137e89be420c98958200236bd0db28db6433a033bc19ec0685034a034bc19dc068c047b211e9137e89be420c85d940a0225de24c017261b4e981b0dab058d311d047e49c0107c8200a1201172e886f075303abc0e8a845046ef21bc10dc406e5039203818ab4410050e488e4e43710373c1bbc070106e701141113e89c7494404e48380a38190e0886e203728373c1bb406f8073701bc00e280719080701141113e8c2f430c242482092415e172e958a09c281769201c061842f28179009c896b415dd0dcf0e33060a0cc90b9742ed24d2d12fc5ad618be0b76056d8b378392239390dc40dcf28590b974324a2fdc0bf8185a217a42de0dcc0e0709c904014240221bc0e8a8450423001bc12b0e23fa0802858d08ac8114120ce209e1ffe0e9f03b603efc0fc28fc703d123bed0f6a87bc44ad8118016b6158a0abf08fe8370a1b911b9c86e203728373c1cb407380727103382d505b044e3c16d08c7419d019de0d8702e5217250b6a05b4047fa19210d120daf23270c57146f06484362a36390ce80cef036101b64c02419d019de0daf06c3817290b9285b421a905ca491e05c983212339d0ce8369e0e488726437101b941c4e06fa088f856283710371c0de806f9088f88fa83dca14c83bc423fd0c9086c546c7219d019de06c2068b01b640b9485c942da816d08c9c5ed870f410012f1290434273221dc10ec069c4bca233bc09924baa1ffe0d2f06cb826ed137e896f0bf108ff424022d9c0b6a093704872127048f42e5d1cdc8738437101b941cb40726081e0c2f8b21100e839221c990dc406e5073301ce0b4b42f1c2ed426bc152c13fa2f0e2e5a0dc4399a0812890e422281194b16434bc1b2e166b02fc04e0847fa2e590cf80689036282439173e84450232815b8132c10a616fc0c1f25890b9f42fc21b150ce8365e0a70045802ad223bd144c851e0a150686433b0d4f867f034ec1a9c043c4537813a92ee484e6428521a7119de1a9614de13aa151c156a2e9e2b3e152e19560b8006290647a399d1b8e070d071d81c88146e913f02cc229ec2dcc2df848f416d02cae243a12de177244dda28ec28542e5912de0a2742ee04e0847fa2e5908b885b5024802be9159e8bbf05dd0c868200223fd08b204580204a119448742e592d3e138226803eee1cf68b4e0eb10458121d08ff43242496c0b6a05b4048723259151c0465127f16fd0cab05e105dd04e082da0cb682a402a58ba441c901cdc4126123c8a1702310519820022e5912be5cca0a6205300f050b9644dfa26ed177625de172e859442caa2f1c08c018b20c928cbe065d85948310014e465b41001172c895e04dd8f068384a371c737c19550bb495700e71165b15fd064943c2a1e500f3012eb458b01c591c5e86e20372839b80e5c100e0617a1861183e41320c9286f807370447c25728655437b22a5c0dca07140ac50dcf0e730a87121d06e20392129882b8125584e709fa8b4592eb838b21b880e480e6e0807129882c88937898d0e5b8200a492c24465b76123c873946e78df6824021c590e3086e2037301be01bdc091e422f047c830286558b60900b895685758200a1201172e8ac702b203a580aea8716438c21b880dcc06f806f70447c11fc847e422f118d8413a1b850dc886e2037281bd00df44ae608028b974209020981dbc0ee7075f23afd26d886f4437aa37b90dc40dc7037301c902ce08e07056b04771133e176a0e028e07493ea1b880dcc04ac037081be01bdc59ea1c2c0e1e050b0a4e827221c651b9e1c122d581bd20c90854e029c8149518bc325a0dc4387a0c9085b5029c01721254c463a1ffe0d9706d396a08200220b8082c14560bf219022cd65a760dca1c2a17de2e7e0f328b4e0eed07e445a70efa87d7a2d3877b41925191e8c8e462710fc89b616848344a345d0ce80679069d834e8b3541c590e3086e2037301b840df00dee088f967a8370a1b910dc406e5037a01be8223e11fa2cce1926183e195608028480423f223f911b4046e048f222e8413c19d00d8a2e7e0802848044538115809104ace2cd22e5a09cc13a609c085ec13770cce03348b3f836c9280853f89df863b06558371072485cb213280bd40a4743202287c26f418611c6e8dc71cb706e20e2d0a8e192d0b974324a313c0c4c40b60900964d02cc21260092a158a0900892e049b05628324a323d191c91394313033380e4c8655437287388324a19a4199c2d1a09008b2e49b08594826284e4847fa192119dc8cef068b01b64121c8c96429c01510b12c12010c9285b002d90594847fa1a240d221420121d060842f284e486e387028673a33b90ce80cef06ad01b64af0c1794262c15c02bac4a343974100513f6885613f504014392239390dc40dcf037a0373808fc88fe446d923f8697a1a610ce8067603520353c0a14289e0ce8356a0b3c15d6191e8c8e4313031b832ac39b90e7086e20372839980e4c4e2a1a9c0d9f06230516864b24630361414591a9c8d4f433a019d81b5e0d5b2bc3098e054315ea85cba277909e285e509890a6f025a026ed1a5e8699433a033bc1b5e06ae0940055a87ff83f5c0ea807c907e704dd42bae15864ace111f8200a19250ac2572a0802864947ff856f81fae075403e483f3812b61586466f019c00caa8e6e439c21ce50dc406e506e781bd00dc80df625c304014240219c82b5a159e4437810e01d4c0eaf04ad81420089a8dde437821b880dca072426b904804324a299c0a680f8f03e60256c0a1005624713a1c510dc406e5039201cd08a8c55b412b6565e0df48df643728373c0e4c4d32172e86494ac322fdc0bf80508030aa39690e5c86e2037281be00dec4ae20e4891f2437111e1837286f6890312ce8240211f911fc88db023601178248c247a08028b97437a237b90dc406e603708381c23b884e4426801344941425fc2ed420d8567c1b94393418e43c44500c39a42e5d0c92861c03c0a4dd4647c139112fc176a0c52323e080088ff45cb2192119ce067c068381a240d220d2e035081ae40d8a06ca0369036bc1b7c150b46c321b110cec0cf6034701a780d6c06d0036e035782a34152d0487214e809289534064b22de80a8c060c033221569161e84f942f7010a014740b9f42662102517fc533e172c8bff04ed22be9196c851202f08c47820022e590c908b7b02a2850812a3a0c96453b02ffc13b48afa441b017840812884f28010b96430605438332423fd172c864842da016d4263a125b064b224390c1806644a1022c3d09f28b36285d08ff43242504929fa8b7602e4216d00b6a131d064b224390c18066442cd14208200223fd0c9094c4496ca2dec16f4125b04872325926420bff0a6781025131e53b20a580a860ab5146a4a0f853710d6c8d6e46b7a1ae10cec0cef033c833d81ab606d1068f836ec0d4050a2172c8afa42be252600b040cb64214a2efc11ce0acf424a21ac519de347a080084b504ed234fd0d408679067b0347c0d700494420d0afa8200223fd0c90947542a281538153c0a8602a304c74121c8c66064b2172117fe1486057d215f10b040b060a3525299080408af041782358092888ef4347219d834341001172c8fff0204a523c29300cb645df82e7d159e85f04358217e90cec1b32172c8dba46dda33bc0cf206b1069f82b3d0bc2276a172c89e604cb8275d173e8d3f45df819e41b7632da08008b9646b7235bd0d708cef033c833d80d2c0d1f06dd81a8009288cb644ed217800a24519e11fe86484a1c824390b6a053a02e422de8192c8bff0a2d851990cec0d7e169f041912ed0682034701a780d6c06dc024a2276915f48cb6441b8144845bc51180928868e468f2347d0d2086760677819e419ec0d5b0368834fc1ade06de02ad2276915f48cb6452f01788623c2e5908ec08af022c015691ab68676034a81a780db809da465b217804bb42e590c908b7b0a10217210b680c9643060199109f28b0f429102f7c633c1c041b9c49b616f6054526f705b5097da14e808ec125211fe8545054f04bec48742dec49fc100110bc085f081305610892100e84c702a18523431d80a944ffe0e2c913b25d30605053f84f182e4a2deca01419250e488726488821b880dca0e66039c03239191e863621bf0bef26450dc70deb06e50e5d05ca492a05c989df8648895202d190a548570135d0401424022e5d0c9285c002c6830bd0c30903309eda325c199c0669030422b58178e05e509f20209d279685b9424c81268210c10050900857005a32237c0854091e444fa12589bd4100509008b974324a1955184c8cbb09e1032f815be05f109e58209d2732091e44ad13aa8200a120115ae0598441d01184089c84504250091e85cba17409dec130851bc4ec824644eea0c928c970301134785cb24ec8250005c84361219d00d7206c527570b96436c21b650cec0cef035d0363825b42c3e0802864949d0819550c1c05f6430aa10b021b218220c9285c0064b8150016fe056245a3211c42a6c1201172e8649446f82d19094204a5025302df8085c8562432aa2f98197e18562236209e172e8c8e49bc8c8f844b089f84978886839c242950dca467e0d5214960cec1b62080288fe423f222e811b6209e26d024fe0b1a113a189e06380bb506f546e386fc8200a39990e6c86e206e781b840df00def088f92e18200a1201114e045411f706924693a19d80cf20d3706a38139427b41264463c39690e5c86e20372839b80e68451a0df08df643710373c1ccc073923050b974577215d90ae00adf08e6817690bc818620e72451a172e8aee42bb22b58956c309830ac1be1248c86e202371120845f8487047dc2d383be412010c9285b102d90b3f837307358647a14651cce8dc70e1b0648499604cc82628325a0c180664427ca2c3d18b6098f15bd040045cb21118081284b50274a276913ce0bfe026f22fb85cfc23fd0c90853a053b123682a28151891d414e82ad4371c0e74198222b212a14897a4338370c2ffc13b492a6057d212d4567c1cd922aa45d6172e8aee42bb215a4956c1c590e3086e20373039b80e6a460a09aa0a17145f08ff496ca4bec16f6243a0b70198219de343a10ee0b964324214e80b6a055a424a2151808b00c9645ff832d913b485e0188f05a246678b7f858b1284867704098200a1c590e3086e2037301b840df00dee09051132838b21c610dc406e6073701cd48a34305c5cfc2e590c9085c842da032590c180546027ca412c0cc88bde18cf1251091484b08200c19210c9285ba05bd032590cac0655431b0cd788308735891891328357055a847fa1921093c05be023d2325923181a16223e120a225f0b4642b9059885cba4ab0950c38ec0e444862179c176a1b8e383e23b8927309c90adf0bb50e2f438ca1b941b9e072e038211e785fd830fc65b418e80c1c335e14ee32da0b500aee4200a16a0948c24390d188b7a067b036d864b41c591c5e86e20372839b80e5c4a2e15dc920e056b8827833a06858234040983728e2f83728e06830c24330617c2f3c2ed420ec941c2568088011420b50056815dd0856104f05da44bf882783242336819b6325a090087014703a1b880dcc06f806f70447c123c88da08fd040145cba25ec12f405da426908278200a477109c884d0025f082785ad125384270409825a0a27823c223d914b4235a0b94925b0b9308ff447b211e90924049e121d08ff432422dec16f4090e42db0c968800082785bd123a86e72404c0dc286e4437101b941ccc0738228d0726490321b940df4447e1ccc323a080286f8437d21b880dca06f403721132845f8827837a21b8837c416f016ee08ff4324216d40b68090e464b21a3119ec36da0b68325a2452047e49052235c0df090f80371039988a341bd11bde86e206e7839b80e6c451a08028b9748ee2216c09a411470aeb04690a4b0b16056b815d50b3c064942e0113585cba283c23b884e44617a25fc8f1432bc198c325a172e85764577215c48a3c120108fc88fe446b90f18200a12010e488726472721b880dca0dcf037a01be81b9c047e447f21178117e091e446b882785cba1c041cb4479e08028724472721b881b9e06f403808373811fc84e4441f0827830c230bd23b884e442f282f982ed410050de80701023f210b0141e271e0dc406e5037a01c580df40576488f8216823f415d915dc8c2f430c217c80bc8176a08028e5a439721b880dca06e1037c01bd81c5e46ba080287244393239390dc406e506e781bd00e2c06fa06e711ae8200a39b90e708739437101b941b9e06f4038b01b901bec0aee4413a447c8d041b8872d410051ccc8735439b21b880dcc0dcf037081c601bde41d6107e23fa080286f60717811f910b415da1cb4872e437101b940e480e6e039a111a8487216f864b423fd095004a9121d0b7a192d08da123d06741b5f06494667019a42d0c12985bfc1005090088be045d9128837286fa85cba4534324c100509008e6e439c21ce50dc406e506e781bd00dc80df622c304014240239990e6c86e206e781b840df00def22c30401424021c910e4c8e4e437101b941b9e06f4037d0373808fc88fe4413a236888e41c590dc439ba104e8ad715dd046e02b8011f920c415da1b9e046e20bb054c05bf094e85cba323d191c8c4f21f50c8f4647218d818de0655431285da856b05da85cba1925191e8c8e43130313c21b419560c928626065f0598888c8649837101be088fc2e5d191e8c8e462790e282caa2cb90cbc16e6214c209e0ab48545121d04014240211f911fc88da022f022fc123c8827437d21b94372439b921f086e2046d01bd023f4120112ac04ac123d08ba123d0ad70aeb10e90c930e5a439721b880dca0e6e039a0323d191c862621f90649439221c990dc406e5072d039980e7006154647a32390c4c439e0c928e5a439721b880dca0724073701cd0870c18d832ac31bc2fb431bc2ed430182ed412011cdc873943710373c0de80df621ad045e123d0480472d21cb90dc406e5037c01bd886b4323921cc0cce0cab0b974647a32390c4a05f10bb50c8f486f032ec32ac2e5d191e8c8e45e3818d42ed429f8168c8cd60ac5091e422f08fe85bb8c96833a06c28807239b9214a90c8437106f48447090e85cba1925180c0604205b04014240239b90e7286e206e7837781bec089f4228210a8848410051cbe908b46e7810a80de4227e08028480472d21cb91cbe86e203728373c0dc206f8037b01bc884cc12010ddc06f0044fa128844b422fc47f4100509008e6e439c21ce50dc406e506e7837780de806e406fb0227d08a08827441d021ec11ee84a2123d0480446d8112011ee892f123d061848248c2f8240239690e5c8e5f437101b941b9e06f8037b01bc811ee889f4228224bc0890247a08d8247a08029072437281b900dec0e2f0413a23f9107e2bba080286ee037801c50113e845048338209d0dc286e2038b10578200a20e8083c08fe4577237b90dcc1c620e6c88de06e7837bc23f4120111b60448047ba22ec48f4192520a0860e032aa2259197e05490ac50b9742ed2179016ae2bba0c081956150c098e09f30b974324a3078183e05da430106558537812d04ed410f8413c2e5d0c308c2f4603830782ed412010de006fa044fa11410894087f123d0500203f0b974324a1861185e8c070302817690c1c1956090086f0037d01c500e5c089f42282186110fe04ee048f212902b142a18131c13da080088ff47ff81f201f4e07e02025040145cba25e812f6400e1b9e393a0812890e4677233bc68b4192519be06710cab040145cba1391138e897a04bd82678133e05da4413a39391b9e373a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17805 21900 == pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 116) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17805 21900 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 23, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [23, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 14 (by decide)), (sz.holeEC 15 (by decide))⟩, ⟨(sz.holeEC 16 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 11 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 1 (by decide)), ⟨(sz.scIncC 13 2 (by decide)), (sz.scIncC 14 3 (by decide))⟩⟩, ⟨(sz.scIncC 15 4 (by decide)), ⟨(sz.scCapC 16 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 116)) (b8 : f 8 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = false) (b48 : f 48 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 72, 79, 84, 97, 136, 145, 184, 193, 201, 206, 213, 215, 232] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 36 ||| neg 39 ||| pos 42 ||| neg 48 ||| pos 68 ||| neg 72 ||| pos 92 ||| neg 96 ||| neg 100 ||| pos 103 ||| neg 106 ||| neg 107 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b36 b39 b42 b48 b68 b72 b92 b96 b100 b103 b106 b107 b116

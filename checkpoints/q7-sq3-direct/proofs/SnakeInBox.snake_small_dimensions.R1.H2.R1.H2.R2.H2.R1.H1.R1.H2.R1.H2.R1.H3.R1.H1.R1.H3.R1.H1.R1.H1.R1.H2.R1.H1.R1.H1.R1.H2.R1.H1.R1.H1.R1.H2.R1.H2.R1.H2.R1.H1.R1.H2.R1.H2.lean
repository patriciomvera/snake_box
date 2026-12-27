import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9866109059)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 23641312026627)) (.fork (leaf 85221614641283) (.fork (leaf 94018647187587) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253)))) (.fork (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044))) (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))))) (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)) (.fork (leaf 114910844559501) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 29139004465157) (leaf 83418980732527781374738436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 48929945329673)))) (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119309428007063)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 125906229469349)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127550160291368085293949090))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (leaf 1384489)) (.fork (leaf 26940786663461) (.fork (leaf 57727649128485) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 103915460010125)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (.fork (leaf 105015105904807) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 91882494582086001678942224) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953542185))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 125908377215173) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 40136939708425))) (.fork (leaf 57729796874309) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 44535388921925) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))))) (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 121510330785941) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426780905495))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631447) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 123709622395033)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364353055)))))) (.fork (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 123710025212113)) (.fork (leaf 141302345490641) (.fork (leaf 123709890961617) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100659037338362216648)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148706731317236538923385004) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192074449)))) (.fork (.fork (leaf 141303419363537) (.fork (leaf 132507057856721) (leaf 141303419314385))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (.fork (leaf 112434676543674628493180980) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))))) (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905641238745) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4309253) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))))) (.fork (.fork (.fork (.fork (leaf 4227377) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4227389))) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (leaf 4292945)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4325725)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))))) (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4473299) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))))) (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 109962840309806) (leaf 113261375242286))) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 14698266670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x15f250a400521088c2e6e9add684a92598103b91ffe57c94290014842230b9ba6b75a12a4966054c43fad546c6a38152ecaf4a89da051f028fcadd68aef2bdf15e56a04d5e0c095204f62bd901fe80e30074c077781f040fa40fde288c8ebf87ff884d4af5ad4c42b310762abc181c841c8e0729072b039981bfe51191c8d0fff2bc195e14af260721072381ca41cac072e072fa1cc91ccc0dff2b8495c8d0afd559a9e90057e98ab57832bc295e30a812d7092a6215ca6b91d5c0caf0657842bc2812a4af048522ae0556341d3557260ef156541fed57356a62015940ff4071803a603bbc0f8207c203e903f781fbe0fbb6b3d21001ae06573a2bac22e5c17d61af445f502eb817ce1ce003762376d36840d46035301ab01ab606c106c7035b80d8a0df604afb5d68ae9011c6ae060468378b5736480921be50df88d4603548356c0d620d66036081ae00964d74a2ba25746820035c0c332e18f408b50471444b1aca82a495c0c12cc84b2449b8126832528d4603560356cc8a41a950d4c0df6080905c06b75c3ffc0ffc0e3a03a801df00f8c0fae07f381fe536a4d72342bf570f87ff93304273931561ffe0efa6a62072487ff95c0cadd685210647151b10ffc0e3a03a801df01df407c607c703eb81fce07f403fe01cc936a4d64e07ff81d899e9084f002bd012a688cd5c0c0a4405200245151b10e635c0aacc23e9a1ffe56f86b2a012280912213503908391c0e520e56aca307fa07fb01c600e980eef03e081f481fbc0e5f6a04b406d091004a9acf50fff2b3b81fe00ff287fa07fb01c600e32074c074d03bbc0ef007c103e101f481f4c0fde07ef8397d73745409680db51b109520ac61bca959e9ad5c56bd435121a950d508d46035301aa40d580d5b06b301b041b4e0d6e03770117108e290e7047f9f51ab5ba359d0d689cff035201a98c95c1171ad6056364360a35181ad6188e08e31af44c480ddbab52a6bd117d40be70376273801a8c08ba46ad9997a5c5235180d4406e0037201bc898128d67435a235a90d4806a606a78371c1abc0d8704b3212c9332e568a4567a1681325285be05bd8219908f015b298128d6a46a78361c12cc84b26b1b010010b4084114c94a20e8128e05bc0575a7240e7043afd09e0057aa2330fff2a61158d0aca856612b2f21478a8d8d4702b35b53100fe959a2ac8a0e465d4dcf4887ff953101df40f8e2b31159383b1533ba660c3ffc1f5ed4c41caf5659039201ca81cbc0731ac770fff2a6203be81f1c07fcac750fff07ff35310733c1cc91ccc0dffaacd0fff07ed23ffc0f6c89e62b18a40490df2cc0d1bed0fff039201ca81cae0e5e039881cc91cce0c8e10a0158c472dc3ffca98807f42b188fda8200263d025943ffc0ea2d4c40e450fff2abf353100ffc0e3a03a801df00f8c0fae07f383fdcac3a07626660a13c0095204d8288cb51b10af46d4a08a055db426c157f0a996040042d035828a978845c46b5a3518082286c1020e012c912be8b9702dd1fce861b235990d688d460353035ac0df206ea0238a165016748b16062b21438fd0c2c5c088408ba46b32359d0d688d6a46a301a900d4c0d4f035101aa80da406ec037c81ae80daa06ea06c382ce9164e0c36462b2141808f493630897b5774a98011280965115042521128861b23ffc1e3489df2aca235991ace86b446a301a900d4c06a20355035ac1aec06f9035d01bc41bf606d503750ea69427e9b5242e81565508e40b17022102ce9164e0c564c3a0315c0a0c079a423d2269c8736084f021904d8c148c912f450781058474e55a803d732f78ab4ef3fe769527660c34a1a3104f0edf03e24908e440b21899199c885e052b82f580c901037466f02978132e849e1077558308e34c0943512351d0d4a8d46035201a981b5e0dc60374035dc1adc0df6236fa1590ab06550d08e30c3642ca022581674d00209050fff03908391c0e520e56039701cc91ccc0dff2ab335579a9ba84d90873b51b11bb686ee45f382fa80d4c06a90e70035b80d5152f21c8ccf524278012a409b251196a36215ea872430d9a9ba84d92a3621584158e553046b32359d0d688d6a46a301a900d4c0d4f0351035ac1aec06ec037901be41ab406ba037881b540dd40dea06c3812c912cc9cff2a9c22c5c08840b3a6a9c93cfc23d4152442d4168108e29f2e0f9c02ce90b64d1b002e485f68200354a008b8d4bc46b5a10451a8c041c539106a246a3a1a951a9c86a846a301a900d4c0d4f035481ab00d820d8e06cd01b401b4e0daf06e301ba01bce0dfe06b701b141bec06cc037715405162e0442059d222dd164e0c3642a483159a8e48ae6052da181056b430d90a9204714216153e90a1c0481a8ed0c364523353a8a9e80c5642ca1f85861b23138325a8a0e460702218126e08b742732112826e41681186c8505062b21658a9c00c7f42fb217940980e9720b408bda0fb35474aa5d21468147409af2a3aa2c5c088454cd46a301a88a99c8d674352035680d75531698bc10020d5806b998d306a24352a35180d4c0d6606b7180582214c69826d0159aa364e5c45aa351b208d00506052326ea450f4639c2004b54438cc30d91cb6d482458b81108a95408ba46b321ad11a8c06a6037c81b540dd40a46679f8b3a828c010010b408c3642a4822e91acc8d67435a235180d4806a6035101aa80d8806ec037c835680d7406be06c7837ec0dd4047a459d231f818ac93630208a21690bcc4b34031a218100b64893a053b0261d096c899a107754754c1fa30d91acc86b446a301a981ad606f90375011c50b29400e25902cea3f2f304217cc0bdf8f8f05990573056a87ff81ff10ff085660e630fff2a3321ff10ff0873146473b40aa21a14889534545607fb03a680ef007c207d303f7c1cbed4095dfca6bd1090a090ea16d0fff024501224988a8721072381ca41cac0e57039701cc91ccc0e6706ff93d49767c072c42bd013c27aed4a44a758540969e214feda80c0c8e2a17150dd0edc0f7626720784aa19950c51d0e542b1caf07382a158724a672133390e7550ae1ddc07d12672078a82003503da840841028f514f3d0b0254216675a146586c48de6a02c10010b40d41245270293c0a5205ac05ad950540afc4c99a4bb057e2675b480665fd47a829068581a79f5408262ab2cc00f0c51ea18b3d3cfa745d3f883b2b2cc03ab54ff82004100108a053f869e214fed191c53fa440d8103899c81c221fff4fd2a73089baa7ef0778a4470fff29e214fcc1df5485e080085a069e9a291c149c0a4f038801d081dbc07b903ea81f680f0c90f607cbb4f590a04538f0238a35ad0d708d4603548356c1b1c0da7037401bf0a76e10da1e4e89a704efbc67a8f514f34a79e858146df077126720f0ea9e3235181ad604716653216040ee346661b1c0d9aa78305a042d8016c6672d47a8a77c4ce46357040042d02246c123c091f03b8a16068d6c10010b40d3ad28f5049580b3cd19868dc0246c123c261e0afd32fe1ffe04a929c6a291c0e20071203a103a1c1dbc07b907bb01f400fa20fa647d7a1f681f6c0e574647146a69c754e3c08e28d6b46a301ac41acc06e802bf0f16cc13c15fa65354a4875bc10011ffe5364440d8211c11be0470038021c080e0c070e0388838bc0e328e37071da1c8074bc8c8e06ada35791abe86b046a301a981a9e06a9037601be41b0c0dd6037b0439c0bf0c8b5457d0389d755889da027b13a00703c3ffca55052b7697b01c840e440e47039201ca40e540e560397039780e60073247330399c1bfe3b3e039634be4a5f4d30629a122e5c21ce86ec46edb33601a8c06a606b3035b80afd03b6a66a199902fc34cdd1a8c06c103740eab11bb686a606fb52fb837c9336297dc168116ac530b46a301bb00de406f9299613362990410011bd486f6435301aa40d680d860358012c90822841c091f845c861b215240bf08bef59bc922d5755885e40a73017c50b0006c246c3231ec0c7c06a4035302ced1b9e06d526778b1b82d021b041bce096642de05f8835121a950d508d46035301aa40dd00de706fb01bb821ce057e916b52de1c8d09da027b13a0072341681186c8fff2963a2fe817f606290315038f81d4c075403bf01f200fb20feb07fd02d5c1ffcd2dd697082be83f0c14f0a5bc057e1d8f0450a32d52340763b4b650a79465a0fc285d8083504ca4167cd2d22132847182a4811e0162e04364357235790d4806a6036c036dc0a5c2a3a99ecbb3e28f501f701c4c077007bb81d100fc00f9603a283ee80f780771092c14a483ae41fe81fec071803a603a681dde077803e081f080fa40fde07ef8397d24b052921d7f1012674801be51a8c0d5b091623ffc191c07fe071d01d400ea2077c077d01f181f1c0fae07f381fd00e64925803b1213c2872c10011ffe0aef2913348c9a50a8410070703be91dfe07244647523387ff949c01ffc0e3b03a883e381f5e07f40399333d924b0101243b121be51bec857a06a301a981b6c06a506edd03a820021681191c525845270293c0e240e8707bb01f441f6c0e576931143487cbd49800af43ade09ec4ca62675811c51ad68d4603740f16c3e75491d11be0470038021c8074bc8d5b46afa1ac11a8c0d4f035481bb00df20dd6037b0439e45ad48f00e44072a072f0399c767c072c42bd0391909ec4cd881ab05a0461b348cd17f40bfb0314818a80ea91eda09ed310aa3d547ba1fec0719074d01de00f840fa607ef8397d24b00ebf48c5815ea80dd47f4a4444e8b261e0f16a90ba3238a4348712074383dd80fa252141caf4ce40392a1c2290043ffc1ffc0faf9987040042d034801149c0a4f029483ed80b580b5b03c332cc01d6ecc99265fa1ba11a8c0d6b0238b33ad13df32fa99c8078e28f551f387ff838380e70076e077701de11df48eff03922323a621d33900f140784078721ce98b3cecf8a040502203a2cc43829e1479109f00e7f07bf8f282621d477d1d0c07ba07cf940907cdd471110dc0e6e073f01d28a38accf728eb22bd8747c415821ce3b4928e4214641d1ed1c91d9028394462a86e846a304a4d074411a1e024b71869363cb32be34ce40e73040042d034695122c091b024701c140e70076e03bb03bb81ded46d2186c85e60261041dc62b546a00ecacb3028d48756861b215240c642f3e0a04098744e3a221a4b7c15fa621d469909ec6d92a32c1d5aa33e870128d0246fd09e41c3299c8383ea32a4ce4078b81d900f1221e0a32f057e2653141da62aa13c2740412a4a31e8e6f021aa46ed09e43b5aa3048aef28c524ff40af41cd60af45184427b049fc69361b58238b075a075f4c43a8be145c90e8007c0093f945403ad416081d2e07f20dac2d26d0c2009da027b013c89c7e3afa1176861a68a922c1c0b080e9603f803fa8634c92580278133dc1f8c8abf0d9d0ed240f2ccd1b178bb4571082c05e8764529d1178ba14c4155e8d064683a19200c940cf703474f43a89506cea8a7c13c27554ed24237e84f41d2201001186c843546ada1ab91abc86b06625235180d4806a6035482bd80d4406e0037201bb00de406f9035f036180dec0acf05f7a5398392004114a76210705274083a02f8a31ec577410010872043a074f1446c0e6a84f6082f811691acc8d6a46a30353c0dd80d87999f045002784e9682d023ffca21a8b5e038e01ff10ff08731464701598767c4f471f7d040047ff94404a1ca881f074d21d450e448c8e02b30ecf8a02c1d1608008fff040d81038084c08df023801c010e328e3b654d0b544191c043446ada357d0d608d4606a781aa40dd806f906eb01bd821ce48b5457d13d08713c2b6a871c2b1c396410010b408fff2868a2938149e0f7603e883e991f5e8e5742b301228191c50d327ae8f97857d017624ebc3ffca18e8778477d21c910acc048a06470ecf89d541dc61ffe504a429e140581fde07f943e103f7c1cbe8fd66828142d09d10bbf942428243821ce84714c660ddb855f02b180fc88f6a427914298a1568485048734f7a85422e5c175c7f363fbc1271a12f50a4190ccebd8a7421084107c0c8f464b2326d0c900c97032701a641a76069027a0308b845da1eb13fc2d0674a7421084107c0c8f4324a32591936864803250325c0c9c0652032a819600cc4066c067b81a000d14069906578341c0d300cbb066b834ec0d20315618d393d000c2aa16c283501159088084720473011c562340a170c8c2280845da112108bd3c5e9d7aae9042e7017301a36868e468f2c6110c90064a064b819540cb006620336033dc1a0e0cbb066b834ec62ac04586767cebb851f814882024ceaa45f587f787b5540cd0a441012437ca37d91a8c06a606ad836d80d4a0ddb281d232381cbe8fbb42b2843587ff81fe50e648fbf4da902be899d8ec3a1ffe501b6810140b00e64848a0da94cf6a811140a00e588ac7767d048a0da90ecf81f6e8435457b4c4a872f340707dd43ffc1f1c872a43de26d49d9f43ffc0ff28e5f47dda1595dd1c3ffc9eba0ffe03a883be81f1c0faf03fa03fdc0e64ccc142450136009524eaa455f084fd0ac44ceea0030b3a428712c887ff933881fb48af627fc93f0520249fde33ad08bb459fa16811ffe0b97275ea53a10842083e0fe728808191e8649464b24b0d34181a0405b3016e80b70064803250325c42d805aa4e74a19540cb00cf706578341c0d300cbb030505e2c62ac07ae67e3a117808e4215c0224011c54500845646b5a140808780d4606cd09cf845da233d08802f9a022b211f184e416811ffe054927cc253a10842083e0647a325919368648064b819380f6c8699069d81a40634e2e90030b2c22c44040bfe03d727f850d8286c246a301a901ad60d9706cd81b601b8e0471444382c5c140c056c5dba216f852dc30d91ffe4ebd54e88ba410b9c05cc068da1a391a3cb184432401928192e0655032c019880cd80cf7034001a281a0e0cbb066b834ec62ac07b6422c210f0780a07ae676787f853fbc06c14361236191a8c06a40353035ac0d740dfb036a82919142e050c0238a315921120472259a2315c08f4844042f001628109e0a57154f0c8e27a101c880e48072a072b839780e600e6727a92ea6e7a8d2cc0392c12a409b24f4c6078a49c439453aa9157c213f42b0cf3ea598213887ff81ff10ff0cf420e632e903709048a02b34eaa87f7ae90828313da845db33889e2694e84210820f8191e8649464b2326d0c90064a064b819380e508652032a8196019ee0680034501a641a0e0698065d834ec0d20127118ab0ba404404216c18458948508e2847202200233d08ac847c184e2213c6088215a1176861a47ff8a7449d7aae9042e7017301a36868e468f2c6110c90064a064b819540cb006620336019c019d60676067b81a000d320caf03328337c1a0e0698065d8335c1a76315618d3811610e50bd2c0727b3b3c9daa0816578ba128408908a5710f10104812dc047c047d029fd12ce34ff0517a13510998855605eb015450aa08c5e0c4d0400420b010040880847225f50411830d227e80a042f8c5140210040a62082e18ed8110114fe842a0c7ba2f18152c062642aca18e82ac4d2410802e4fe186c86c246c321a900d4c0dfb036a82919142e050c0238a315908e44b3442f3011010802be321ffe4e9645db038dc1d3c0ef603e201f540fe40ff747fd03fbd0e6084da064713a5d9d3084f29a0134cc1faf4b301e2f4e884290840490df28d4606adce8d87ff83ff9191c3fda9d148c8e24594b301e2d0fff021a873287ff93a001ffc07fc03fca1cc9998284d899ed4e45259801e280f08073a038401c950f180786088c03c590f1c0765078d815e80c20078867320d4e929d08c9b432703c190d202e90110102bd88d168c569ca894e84647a325919368648064b8193864208699069d81a40634e2e90030ab1d7c30b4e9a415ec3c8a668101ba11a8c32106723a2e5c5d20ba731dd48c88178bd28e06920e8ca09b2061002bd1386509e407b1059fa18690f604e2a42fc817e817ec0bf7075383bf80fec0ffb03fd2399999ee0fcf455f938ad107c36385b993159747d0e1a271223f7d1fcc0fee26800e5e876b83dbc0e50ce1d03fc03a683674ef261cf64d0043f622bda12c430d99c1c89f604fb838780e80076e07bb01f140f9412780e554e04039101c901cae0e5e072fa1cc41cce0700266c40ef8200216810a924db245270293c0a520712074381f441f4c87d603ed03ed8081805ac05ad81f399b8a8b9717482346d1a3c869043240325c0c9c0658065d8326c62ac14e8022c210f0780a395a524083d3d0aa83c8a5b341312892e84d021f0801ba10dd28dd742b5217e1179e8d46035201aa4162e050206b581bc80df20d5a06d7011c59998291a9a3a395a52408f2296cd04c4a0374235181ad606e426da253a1086c92c3485e0182426f02b9e69208401736f040042d033625175c4d9126cfa246c091c0738077701de11dee0eff03ba22bd8791486ea4353036184afd36751fdc6f469b308e9a474f81d509136439e0b408c3666c9217f017f40bfb9a4730b736750400440d811c00e32871c03900439d910e1c5a0800cd7a440d81c700e403a5e46ada35790d608d46035301aa40dd80d86037b3adaa6b9a3a5c1ddc0fdf47f303fb869366d620800cd2a269ca20780872043a043b83a691d3e0ea7046b81d219ac23a441d348da681d1cca38692114e84647a1925192c8c9b432401928192e064e067b81a000d320698069d81a40634e2e90030ab34740c2c860905ff11d7c15ec36681b2382b5915aeabec0747216200a540a7e50b602a9d14bc05300427818310c6abf669a5c8778477b8b4110d828d8643ba235180d4c06f90375352d82d0230d92be285de233105a0461b217f017f40bfb03aa02d5c1fec87ee483502bd884ca427045cf3a695ac614e88a7421084107c0c8f4324a32591936864803250325c0c9c0655032c019880cd80cf7034001a280d320d07034c032ec19ae0d3b0348312d86f3b31206f5c1ed0086a8d5b46afa35181a9e06f906eb0d4b47b3c6ce9d2243ffc1c76075107c701fd00e649ac198870479148d0fff027907b685d79b5d82d0230d999c08bfa05fd90994733c1e3996604c9598ab04f0266cba6987ff90aa00e480e5703993333999b06bba6346836e0dd086ea46eb235180d4c0d4f0376036181bd610e775b5072565984cc2861b2152431960a1a062b210d10be2085b42f30beea6609320e62ac3ffc96603c6a79141f3a0dd086e94375237591a8c06a403530353c0dc806f906e3836dc1bbe0deb2657015107cbc14f00bb40bef42fc230d90f9cc9df24ee0c56a64fa35990d688d46035301be40dd4a4b6230688ba46eb223ac1a9e0d5f086d07ce458b8d9a0088415aa186c8fff2641a18a40c54072003aa03ff91cce8c8e02bf01fb9273c132902cf2edc020d4132122fd0fff263da237c08e00700471dae979191cd4d21ffe4c7648092323823021cca1ffe4c712637a3e3943c01caa1cbc932936b10fff262e81c880e648e5b42c04c6882a4a93da06aa1ba10dd48d460353035ac0d6840b0428e04f65db844e8445bc3ffc0afc4c594a418751a62b048ad2740edc2286a50e61ffe0762475f01d681d8e0e07039a839190acc20e918768ebb86ada357d1a8c0d4f06eb3c7782448122872344ca637044ca4167c917e483504bb4283e11c61ffe0fef03fca1fe81fec0718038c81d301d340eef03e081f080fa40fa607ef03f7c1cbe8ebf42441306d147e1012437ca1bf11a8c06a906ad835980d701701045d21171332e4bde96668565056303eed0fc8cbe30b808521497ee85182604011c51ad68d6e46a301a981acc06a509b1845ca5fd02258186c845c46b32359d0d688d46035201a980df20d5a06af06f8062b462551a8c0d7631254bf0052332fc91a8c0d66307f0d6b0d65847186d3a1b551a8c06a606b581ad0c02c1a890d4a8d4603530369c1adc3215148d047204ef85c040ba0148597a918ec42110323d0c988648064d0195419ce0ce6043fcb3ba5de26955140c044106b32359d0d68986006a301a900d4c06c406cb81be40d7c0d9b0378837ec1abc06d5052323f59971099bc769505a043d632e9d0a080479023b022e91acc8d6746a301a900d8806f906e381bc496facb5547eb26f2142f80b770ad94ba125bea1be51fac8d46022118628c7621088191e864c4324032680caa0ce7067303f5910fe0442259d822e91e5e8d66435a2215c30e88d46035301b1031ac62a21ab60d6634690c36659a031591436050c025b01370856e04e544e3a303824e422ed0f5898e34a4f03f59088408ba435a21a980daa0a464507862ac1e5e89a704fd812442d7ea20446672333d0cd0a1a31dbe019200c940c97080aac69c0ce206a0033a033b8145e88f704db05311137e8bd603088c768c7621088191e864c4324032680caa0ce7067303f5910fe0442045d2359d0d6886a40353037ec0daa4b3903d632cec1e5e88570282062a0c3a427ec09225332186c8a06052332cd0296a315a0c0d294a2e0214aa1db8141d82d0230d91ffe045004ef12a61120c0522051b028ec0a404a9a256683fbc0ff007f943fd03fd80e30074c074d03bbc0ef007c103e101f481f4c0fde07ef8397d090a090e0238a35ad0d6c8d6e46b7a1ae11a8c06a403530353c0d520d8e06f3835fc0d940d9e06ff0376c0d8c06fc252b8efe5172e103a07dda21180af435f923e2863b90fc8caea6576031590bcc3a0a17dd0bde059714b0859fa12d41e5ec9b604d389f8c0f40a2921100222bd1ed4a1a3020b010042de6844519d2233390cd28a560324032681a360d3612c0a16a90c120b7e02543b6e87ff81228090c090f039081c881c8e0724039481ca81cac0e570397039780e6007310399239981cce0dff0238a35ad0d6c8d6e435c235180d4806a6035481ba01bce0dfe06ed81bf0954e8ac7109fb294c396430d98cf8072c442311f141cb68e5a457b02c980b388b16062b22f78a5841c0109141c6608008fff253c2206c081c0847046f811c00e008702038301c380e220e2f038ca38dc0e380e3b471f81c805aa239711d2f2323883008d5b45cb835180dd8467c0713a211a52443ffc94d48dff43808386c1c5c0718471b038e91c7c04da02b31049061da1c561ffe4a3607f781fe00ff287fa07fb01d301dde077803e081f080fa40fa607ef03f7c1cbeb9ba2528a1594158c0fbb43f22211a3e2c2c6831a5293d108d293a94940fbb48c084048253cefe60a7805d002bd02cfd0c2040d223e28e9a49470353e2337a295c6ac086480647819900cf2069c6b0504160200b93d861b23ffc93f6858202c281618161c0b0f03a503bac1ddc0f7f07cf81f440fe40fe603fa21fd81fdc0e5e46470159809b41b58437421ba51a8c06a4036f01b900dd80dc72509221181f748afa93f9394f24fe03ee90b40857a2069017408f8a488107e3a1fa91eaea05a079fa866408b088af421e0111415ac8574460718da881d40368200216811ffe49cd452382938149e0742074383b780f720f7603e801f540fac0faf43ed03ed81cae8c8e02b30136893ac49e164f002be87cbc92783e751f15cad430d9162c06300ad30c364593831dc573c281c0c0d213e93a42a1e108c0f97457d015111b6c8db746a301a980dd4f1de186c8fff24caa13e013ec09f7073f01d001db4076e03dd01f000f8807c507c721f240f94072a5cca832380acc49b5457b0f7e82f8099fa4d92211893341ef293448b9724d283d399352129e03de215e84858e3b221b689eb037627f5ca01522050af4129e0f79499f42e80edb03de4edb00f78c99943d82279d11844a79db6415e8910238ec52160f4e8200216811ffe48b3448b0246c091c091e048f839b80e700edb076f81dd81dec0ef7077d23bf81dfe0b5a02d701c9173240c8e02b3125dd108c0771457d0c3b43ba525d515ec1dd292d61dd20de086f146a301a900dd2f1de1b1c06e804c32215de25430d9791486e84374a37591bae8d4603520353c0d5206c9036701bc80df20d8f06cd81bc41bf60d5f06f5836b8920e8b97249fb252017dc85e6062b32524130c88570c65862f10c1c3b5e098410d2186c85f204c3a14700a300505062b231dc09d23b5e1d9c89a7249582fb940e005e010be124c80ed09388026721da90a321392413c21a118ab03b5d812a076a427884e4861b217c89214898e104f0868462ac491345ef0909d18ac8b170283018d10c0c076a4b5fa33390cd08648064b81a7019dc31a790b70c3642f8a72400c6a063e076ba13a509e214c40ed50768476ba28584cdc30d90bf08bef42f01237d91d6076845ef8315918cc063002f303b39134e48ed03b5227ec092213885d30a346d1a3c8648064b819b019ae4dfa09c8851913370c3642a482638134c48e00de4085f0179e8ece462710382465d237061b430d981a448d542f3031590c7c0c771a2c23b5d113c13b2186c85490de4085f0179e8ece46270269c918e898e204a817c50ed4bb42484f0768476ba2858148c84f103b53220509223a6145cd0346d0d1cb220032401928199c06650251095782fc2f3785f7c10011ffe48754437010e41cde0e7f074303a581d3c0e9f03a8a3a9c0ea8072246470159809b44180523992269108c0745633e3221c3a4416810e90b6682443840e80e8ac7c5074722c980b3c86e846eb235181a9e06f9227aa37ac16ac05b9487106ec46eda35180d4c06e806fb352da0690f5fc8ce208af58a6319bd0c90041906670256d12b485168bd30fff23ea01c841c8e0729072b01cb80e6007310399239981cce0c8e2430a21180e588ac7057d11b7c849720fe90ae8b97242c92161158e46df907d061a44fdc807857d0cc0c3965207c1c9ec83d0e5a12139158e213f63e2872c858b0634a36f9092c907e072c63e2815e8900484d1026b026bc1c9c8726504f088010802e70e2074402d1cb748232416215e46b1807285d4a813c4787e84d104d3826988cf88726472721bb10a040a163fb1072c42bc10ad909a204d604d7839390e4cc6a277090abe0563884fd8f8c1cb2900a072c45638186915f4424b233e2134409ac09af072721c9913f616bf504f033390cd0a1a103240325c62ac069c06770c69c812a96fb145f053c240011f14427e057a856d061a426881358135e0e4e43932edf0433209fb0b5fa1244413c0cce4667a19a14342064803250325c62ac065103300335819bc068c066d033b87ada887b021f04165629888165fe0815e008a2093e0217020dd145e8997447f214c418dc16421ffe47c34da9284d4427e8566042301ff80ea0077c03e303eb81fef1f16096c13120af0f3ee0ba0057a6bf7200902d0230d91ffe451223c811e2d15de47b245fd02fec1ffc84da03f7241a884ca139e08e30fff2391a3ffc8f5887fc426d4258a3d511bc237543ffc8f2684da212591b7c1fb4bc8a437421ba91a8c06a60355036dc080085a047ff810450a700544452d016c9171c1afa10770fff082b119f22a6c3ffc0ef4077c43bf11c9c3b841681186c8fff2377a10780840475c42fc817f017f40bfb075301f200fb20feb07fd03ff90fc2b15b426d0323d192c8c9b43240325c0c9c0699069d81a4074c2252158d381fb90c2c8afa213291d7c1ebe905446a3035ac08e28b170443c6c1859fa18692f16f5ca1ffe475743a221d388e4e1d421ffe46f1239591bcc1ffe474f237811ba87dfc3ffc172e4747639da415909b40fae07f3c74583ee03e5862b68c8f464b21920192e0676034b01a6419760d3b8e4d0fff081d01ff81f5c0fe707fb8c56d81a40c8f464b21920192e0676034b01a641a771c821ffe0f8703e323ddd09b517e21ffe3156239003efd1f7c04da782d0fff237a01ff81fee07fc030d23ffc8a9c84d1028d028e80a3c09ae026a81e691e8cb1a707ed21ed90c2cbc8a45ff01ba10dd28d460352035ac0d7c0d9b237b011c508e4101e4284028bd0c5c09fb060321eb916cc0887024e09cf8234016510284136a33ec1ff109b4ed0615f4f00a09b51afa1ffe46b945cb91ba509b51b961fff1b861ffe46bd18bc91b741ffc07fc07dfa2be88a2c3f6a20d4c5760d44c2490d4b05a0461b31af90bf80bfa05fd81f200fb20feb07fd01f8574c2c0d2068da1a41630886480327011140cb00c9b057d0116108783c0503f73187d162e0b3e456b24294374ced060c043ffc0e9c075047534180a2fba13688d66874443a703a9a2fc51abd0fa807d922fc0f96a355a17e41ff645f80fc14662233f03ddc0fb807de03f083ef83b30c6a08cdf219910d1b59d9f49919c40f5087b2427891a281e7489a610cc8f00843c40458441383edd095c8cce432401970208088f61e452a68c87a42858129c468246a301b100d92099b629004b586d3829190a040a067729467b8c433b418bf1103a830105a0461b22fe817f61329083502be884ca0b3e517307ee821f0f5fc22c420590c928c9b4325019380cca0690059fa4b0d8b468b860251226999a9c105808024654232db19650f900ffa8ca30f7703ef4651a32ba3e1e2fc410018ca28bb68c0907f107f5917e03ee51909127c041923242fa4c115ebd7f22fe2269d3f1d18fc8c80be9322fc222bd7aff18028c7407e107df463d84d389f8e306c3edd08008af68bc108bb6305233390cd28648064d019700d380cb6069b0c558115e84584a590c4c4088a043c0467a11c8634e2521430b2182417fc461f22fc22bea12c41681186c8bfb02ff03dbd1ebe8afa2132813c408e28d6b435b235180d480d9a06cf013950a3013aa12dc09a7141628f484ada25692de609a7028a8145a301c4dae0c0517a48bf845f847b5a3d6d0f44c5400f3307a4479ba3dbd8a803d7e253d06021ffe07fe07ff01d400f8c0fae07f383fdc0ff80fbf5f499164c8bbe84168bc93d7f18a6211610c9004de24cd040047ff83f6915fe129a7915040042d023ffc0f6cc5a362d5233390cd28648064d03f69195c065c034e032d81a6c0aff1ace8c69c115e8458430b211210878043e05ff11459791488f603d721ba10dd286ea46a301a900d4c06a206b58365c0d7406be06cd836dc08228471429c02c5c140c0544423d2edd10b72085709390fff228f8256d12b489a704d30249e2a1c2cfd102c8c8f4324ad6302586b4034324019280b420cce034c81a600c18895a45b593ada299914f8115e84584222822ed167e85a0430d230d91ffe07b662a582be88a9e8cce4334a192019340fda4647832b80cc80cd6066f0346c0d380d361e45220590890b1a71290a18590dd086e9421f023d811f4047c030482e1875b28d46035201eb9094485aa431a831bc0d440d6b037001b900dd806f9035f0366c09e209a604cb22d9818ac847142d92259d0a0c096e526b451f07ff84ca479143f6a1ffe3a951e202866c09a209a704d30eb4c0f348f4643d72140809e2c626167e8658465ba86640c90064e033201a701a6e04a245c32521859fa3ffc127c04a0020c83d19630808af43db213540b548cb65ebf832680f5c86690278863cc0f34850263130fff0268826b809aa04ae44ada1e691e8c893f76913c8a4374235180d4500b61ffe053c0423113cd09a209ae026a813680ffc0ffe03a801df00f8c0fae07f383fdc0ff8079a47a3215e80ba02199112008278434231561d4b8e311296488020b40938931c30b3f47ff9123d081409170246024680e6c076c077501de40ef4077c477d81df8080c0b4e20c022e5c12b48cce4334a19a90c900c9a03270329c0cb80cde033c81a540d380cb6069b019f862ac057a045da30d91ffe04584457a10f0088a44ab61df8866c0ee488cf421803b5908e4087b03b4a948574f690d948698140809e20609062b82f5c895c0a4646d3a35180df206fe412b0a0f050b01330767cc69c4a42ba7b430b2182417fc4493452f029b9157e0a86429503b9d15ec36681e45215b10dd08b17058b035180dc006e4083299f9a0b422afc0ee4c40d1dcf0b3f6121311850a48052503a081ee01f3c0fa703ea01f600fb20807040702d1c0b4c416545cb815e80a828cf7433e233ed0cfc86480325032680c9c065c033201a70198c0cb6069b019a862ac04585d3c225b8634e0616623102569095c89a6094504de09330b3f430d311450bf205fa05fb02fdc0c420622062301d481ff6418045cb815e88758e8fa167e861a61ea22ed8176e0bba0623818901d360ffa02d10169018740c3e20c022e5c15b443ac02bd110898860440f4a7e0db190fcaba86465b22c9820be0c9a194f819a42de61e8619ee867c467da19200c940c9a032e034bc1a5c0cb6069b0c5586262060c49a1440a2207a33dd0cf88cfb43240192819340c8f032e01a041a2c0cb6040b2c55814ae21e2022c21629af341509157f0fa615ec105f19e43c8aa1ee10fa50aa80abf17c62681012dc0fd7457b0f2290dd086e946a301a901ad606ba21f582059191e8c9643240325c0cc40cce034b032ec62ac045860c381264180cd77a14ae21e287c507e55d4322c9820be33c802cf22bd87ebc77050cf8864a0340834580b142a7e0cb08cb6432403268191e0679067d86300cce422ed8756886f021c0231c08c8074e075302018080a418045cb90ee50af008ae432c232dd0c90064e034e034de1df42afd2e74434c6fa0b1a702990eb6430b42cfd0af432164457215500cb08cb75be8219200c9c0679034e034dd291c2bee126c17401176861a6170223381f0e07c8045f811880c3c062002bd10c35867c4364452bc39a84d3a3dba1b921920191e065c0332033f81a36437d103c233ed0cfc8c9a0327032d81a6c066a0f8910e0808b0882702572d5cd0a2c0c170c2b0a2e028a8185512b68c1709450a5f029902a3c209a84951ac48d5cd6bf08ccf4325034582c541960199c0cf7034c8150586d004ae44138aa1515b622ba0a2a05160457a2b6c30ac2059191e8649464b2326d0c90064a064b819380ca40658067b81a000d140699068d032ec19fe0690211a02a3c0b24434a452b0458d0a64411e167e8541524c814c810ac104d61a0a2d9c0b142a9a0c288616456db49382008223c14cc431d452b10c9886568648032a81960199c069908a6222b9145c051502202185909bc12ba0d0c0688034602b380b242b7a157e1c0b0a7e2411d19ee8c17032401a180d1063a2167e924749328497c19ee8cfb432403268196c114c4517014540c2c895b425722dadef2cf2800800c1b107bd22afc53a21da050b3833dd19f6867e4324032680c9c0d0603460346c196c066a02c887c480f38c2e942008bb5585d486e846a301a881aec04115a2c21650089c0a1a09053c8a0f7d0816429887b74167e98b8455b2128016fe2bd312b708bb430d30b25160c0b0702c201fc41fd604600463030ec187e418042bd0cb0912dc42cc07e32e71415b50b2e157e84861f8c8b2665b742ac45778e5000b408c36510110ad90bbc0bbf084ba379d0de88d460352035ac1b1e04715ca3a1410ccd422ed167ec2715d192100414ae0abf106ca2a192e30d1d684be8401213f90a9d0b2843ca0b408c3660d890a050bf80bfa05fd817f816ae07e8455f815e81176a0d950c40770508bc090703f7233ed0cfcaa572138032680c9c0b3e465b019a8162e08af44ad211c51ede8445024f01ad909d886a41b3d057a1a283a00884ba379d1bd686f646a30353c0d520d6b06eb01ac0167c859e421a211e09bc50969d19415240dd086e946a301a901ad606d806e3811c5162e0a5b0ad3059402cf21ba11a8c06e409768aea82bd1096884b03a3260d887e8855f8d0bcc66c425d0fd88de746f5a35181a9e0d6b06eb02cf90b3c8b1726f14180486da1bb11bb68d46035301ba01adc0df602cf2a4b49bc43ffc0ffc0ffe03a801f181f5c0fe707fb81ff03582423045cb815e88467080a157e5c62082c04011d0339b7a0f1a15e80ba042044255106fd0c9006580331033dc0d00420c11cf22afc843e88361b6441c1845da2cfd102c8c96464da325c0c9c0cbb067f81a4062ac0a8f0457a11618384888e1d6988f34838e407a167e8a570413812540a82845845c38eb098ab507fd08020fff20d88d1407e7507e1082c0419041b0c610630c35ce736f0b3f440b2323d0c92864c43240192819340cce033281a241a1e04ae44d31070909448ace05c302e1c0adc858e21e5419e42bd106fd0c9006580331033380d0005d0045da2cfd12b689a7028a81161104e41c1040b23259192e0cbb067f9070943363b7f0467aeb4c151e047404730126514ac05b4154d34506a83041608a639b787ff8323c1a3635211101106c11fb4bc8a437521a980df03b9603d72249e0c4c2c9887943ffc74d20fda5e4521ba11bac8d4606a7835ac1abe41a2420b01004727ee58a1ffe081642490d1483cd417400af43a69206902569199c8669432403268191e065c0332019e41a36069c065b022bd718884461a280d5ec40b42059082c4d6a08783ad3447b011c5162e0504042b847aa0b2904e10e08070607378391d0914316703b82277c82e68aef02bd416ba0b62495c0eaa88461d3daf220795a3b9e82d414830eab04500423416684ad249402a150499d3dc2cfd0a48052502930387c0e220741074301ee01f3c0e5642450c59c1f2c89df02e8105488272857a829f0aef20a7815f875b422ed108c3a4402a0a1f3119ee867c467da2afc0c90064a064d019701a0c0681065b0c5584c6204584467a239808e8154229063ada1176c12244078211c08ca0dff438081c680e3c048a18b383899824809df2092a15e80ba041235e443c9f8a418e06857b07159ce20709859fa186981fc85fa05fb02fdc0c4206220623038fc0ea40ea707332122862ce07e06084a2bbc62f209df2086015f876341140108c0afb747d40ff422802778108c057a18bc8e910747cbc7d1e450fdb8a418ec6a01001c840e440729039701cc00e0009df207581c9977423c882077a1218121e11c6396903560afc391a4404118308e3096e04d39032d120c40d445778521081c00e46472da152605ecc55908a8045204530197178ca06481d3083338095c849251b73c8a1cb740ca2061c0c998ab232ed192e0c96068f0c56c74c2fa4e8182396e15f4072c60630cc0e026c1cb174b4909f31d93ad05d84c02ca03da2bbc814a1484815b3c8a437421ba51a8c06a406b5835680d7440b0428e0edc1162e0442527b08ba4f1681108238d00dc0e58857a0723285001174845c4221130a824481218121e0e464238a35ad1adc8d460353036d81bce0ddb02bd017e117de94e30e59049104fd9021c74c204ae5e0aa33390cd0850803240325c0d380cee18d38a2f868da34790c900c970667019b00cec0d3b04aba25dd634e098f145f406659818e9850e588d1b434822bfc0c90064e032c0326c80dcc029806f4037451f0122480ba0e464727a22bd7a581162807e27e3039428a4c1c9e84f1057b10135806e8a3b024481218121e0e464238a11611ad6843c06a3035ec1b3406f006f3817e142f8ed0e0e58a5df515c21218121e047146b5a35b90d708d46035301aa41bce0ddb76e3403a457f816000e5888461c8d4029201b8977c3964ec26016c1ba10dd48dd646a301a981a9e06ec06db837add624f2290dd486a606dbbb0e824481218121e0e464238a21181ad68d6e5d64872c820021681186c848a1e7a8f36d10dc0439021d021d810ee0e7f074b03a7808d23cf744ef091cc0c203f9244230c56d083c07454647a1925192c8c9b432401928192e064e065f033380cd80676034b01a640d300cbb066b834ec0d20315618d38e9847fa02521430b2d6300e90bd68073da2ff81cecb66804d382b5d15ac8a5a058b0ff6d0c6a0c565d53a37d914de06a606ed85b2859fa18690c4c860c4bc582df8170c0e7a4256213c40920f7021176bd70045381d211cecb66804d38fec40958bfbb0517aff04119ea74a44c784b4830d214280a100626425a02f184bbc1869186c89fb0280039e90c4cbe10031a8315977441be60c34849002488ed21124c0e7a45bf0fe950a000c06031321828613422ed0b408a2f5f1b22f187f2808cf4284012d01cf6897a42788213c7b80843646070f6ec6adc10a80b1223aa0c34bdb7073d2fc2d0ba03a6145cd01d151a36868e468f21a410c90064a064b81938193c0655032c033380cd80676034c834f8195e06610332819e81a0e0698065d8335c1a760c9b18ab0c69c7e6c85791eb8018480e908e765b340269c7c203d0007472fd4c102cbe3244ff810a8145ebf5a0313216258bd430d90c6a0509062b212d00df2bd0812f508bb430d2100409240429029b0255d7e843c65443d0233d09448508042f028bd11fc85007a030451020aa22ed0c3484a242242142010bc08fb0517a413d0a00436a1176861a461b2ea54630887485eb40d9a01cecbe1004d38fc7943c408cf447d028bd1cf689fa0280013c45210862646a3018d482841869102ca656020c828bd1cf689574278812407e228bfe0613a18e43064139915aebdc046cda296874b0a6c6167ebe831d2203a397d263ebb1f6c21d217d903ef3432c21965196e86480325019381a36069c0663034dc634e2521430b22dadaee422bd08b0bee743240323c102cb42f020c81d1512b6bd6804d38e76845da19540880845e106c81d157db60816420c8f5a06e0098f31ced34034c798f5a073b41d217d9004ae44ad2269c1cecbecc432401960115e84191a283ec9864782059685e3d680e8b0cce4334a192019340c8f065b02059685e14b203a2af5a01cec89a7780304011a2801d157d3e3ea246672333d0cd286480325032681cf68cd6068d81a7019b40cb6069b013c408b0841203a42f5a01cec89a7525304ae44d38f5b873b4124009240827073b211610a042199073da39dd09e20a160f4c89c7859fa28b80a2a31565d5ea197119768648064b833380d320d1e02572256d0c2a8b6b4511057a1eb801d150e908e765b340269c4fc63e101f39ac5590cb8a8db432401248199c12ba7c5c28db1f31863cc095c895b42480f7951cf68648027881a647c1a3df0022aa1065da442cfd199c8ccf4334219a50c90064a064b83268191e0cd6067f0346c1a4c069c032b033680cf006810697034fc19dc0685069b02059634e3e3244ff810a8145ebe0e44930f7940b54852c1f1b21624178c317a58bea25e90c220535025a213202e2418690c4c8c06031c8c26845da233d0880044608ab061a461b21248085204ae46672333d0cd0864803250325c0d380cda06770c69c7c1c89fa0280018990c6a0c56437ca35181af60d9a03780379c0bf0a17c1d2589ce858b0181856b4f6e8517c22ed167ebde20c79812b912b68490024f0f7950c900655033601a64088088e604738f7c00b54bb48468f25bcc192e0e77466b82858096804e844bd2f42036742cfd16fc04a005c30f701102c8bfe064b23099192e0d3b634f0b3f46478346d3edc22ed167e861a46672333d0cd08669432401928192e0c9a068d81a700cac0cda069f833b81a6c31a702202239811ce04740517af6e90920092602d522df87b808bfe18bd030990c72189a0b408ad74273229681b34989f0b65061a4979a5bec25f422ed13743d561ecc210f810f607485ed0af5c0114c0e7644d385afd13f614c4546d819a10c8208cf464b8142819dc28be45260e765e4402cf9162c352d5eb401be51a8c4fbe7ada0e765eb80e99c633609b61ebf81161144e31565d5ea26f90cb88cbb432f21804124e0648064b819380cc40cce1542a34780d3cd772167e861a432c232dd0c90064e068d81a701a6e31a70bc5894850c2c8626430510fb82bd01d157ad01d222d7e849104fd833392bce333e0b40bc881a96a1be50df48df646a301a900d4c0de703728376c0bf08bef42f2816c914de0b8f5f3708bb42e80e985173c0d1b4347234791a3e8690432401928192e0c9a032701960199c0ce7033b033bc0d00068403450349c1a7c0661065d833fc1a760ce6064d8c558634e09b61e95af4b008b086120270a1381124e04fe1d4388168228bc05845da3ffc78cab184421f021ec0c24081642960233d0e90bd164513027ec13fc09bb05e38162812aeb17d4417bd05830d226fd79380956073b228bd7910050a059f2d4b50c4c8588037ca317d1a8c05e006f385f8830d2287c13fc08fe458f86269d39ba8984d385afd092209fb25e73a951e560297c6a42150a0e6aa48029073a5e46ada357d0d60ba6e18d0835181a9e06a9038521be41bac06f604d3817e117debcde457d0389d79c0057e1c0f045004ef3bcb861b22cf92104167a62ce3cd145778f35513bc057a79373cd34a4187348a418277de66cf324799409df10f001d640ec0075e78f121e00e6908bb459fa114013bc3c9b44230e9107968886f021c03a6c0e8c88ae455f81961196c8648064d0346c19f635212e233cb279493c6917df3caf03cc2269dde5cf2201fae8af6793f0cf7467da192019340c8f032e032d862acea5e792ebc9d5e440f27d15ec1efa0b3c859478853a7d0f230491137f0f7703a201f700fbcf1e278f0bc8d03af2520d0b020aef03ee2174076923c720f2d3c8342bd0c59c3ee416790b28f16e0dd08dd646a30353c1bd6eea67692079644d38c59c0fb885d04e710dd646a7837ac0bf0bc5e17df105f78eb059e42ca39c882fc22fbd43c0f1c6134e95b6783c3b4918b383abd134e3c6a4577bc68899488c55e3341d710ba095b6758030da1a368d1e43240325c0cb00cbb18ab045583742f1611a8ceea6167cb52d458b9841837421ba50dd48d46035201a980dd806f2037c81bc40df014e610be07240617c30d90a920b3e42cf218c81636906546a30dce98d08ee85a294d630167ebc2c18ab0ea5d0cb08cb6465ba19201934064e034e019a41a6e31a704ada948521a6061645c33ad9859fa19710cbc86480327033380d32069e04ada948521b2b1a705c30437c30b4ed24748831671e0ca2119dfdcf01915de057a18768fb7845da124413f616bf49c423339199ea09e10d0819200c9408cf466b03368085463de7754efee6440eaea60f63068086d0af61f6f08bb53f18a3d1092421e2097604ae87dba2bd9876c3ffc1fde07f803fca1fe80e30071903a603a681dde07c103e903f781cbebbc9451f01220090a090e075fa11c51ad68d6e435c2ee841a8c06a6035483cbd0d820db606f38376c0df804f002fc22fbd249c14e603d02134875580f165de583eed7642538e0ba0057a76e53ba542390ef09778804f01d7f125804ef8f169de005c0875fc1140774e3b8b429e0eeb41e2c857a1d348ed241e5eba44178ba1058080239b7590c8ba4163b28a272a733b491d22015e80ba08b960dd806f977313b8b44233ba49dc98de5878b4ecf87ddc3519dca435ad1adc86b846a301a980d520de706ed81bf00bf0bab917df09eb0603861982a4a8ff9d902ed2411ec3a441db001f910bf0bb8a770d3b661f773b6507dda2afc0af4edbe1d7ebb703db3209e146d89f8c102cb156229705781d2b8d48506cc1a711a768648064b83338192c0d1e1a909f1284e72edb44e7c2119338c1bf0927414650bbc1740fa7c13c44ebc13c426e4100176cc87c24af8aed6915feec3262ceec8e3b3085381d8122bdc76a810d60de886f6435201aa41ab406b0322b0400421aa356d76a88d46029c122282d0215240d5c8d5e435201a980db00db702a2a2ddc297485f1da2cc68421ac2cfd124c0492214306be06cd8e92c4e7c221c4e741fe1212e848a20bf05d81d9ca1fe10e62848a641b3b301d95a1d000edc07c243952122808008afa76190eee07efa397909143ab736b13b00074d01de01cbebb23451f01214121ceb8e7642ec3e74f82fbe15ee3f5a0a92047146b5a35b90d708d46035301aa40d580d5b06f38376c0df8043642fc22fbd7572216e7612ec2e0a8c92c608013b09761504005d810411835121aa11a8c06a906db0379c0ddceb120a70136a086b040042d02ebe11236048e03922122836c612c675ce872242450eadc15f43aef5a96a1be5759237da186c8afa094582cf90b3c8b27084e218c8af8ceb6d090c090f051f011c51ad68d6e46a301a980d820de706edbada9d5bbad09d5605f8859fa18691a36069c02d522ffc313422ed10f6043e20330afa059f21679164e05941ce4242251a8c06a606db0379c1bb605f84a718bef865da44ec2d542cf90b3c8632630f0a2e18ab2835c30b410f840b41681254430da0dd086ea46eb235180d4c0d4f0376036dc1bd605f853ed0bef82d0212c912cca93a02de05b282d0230d90a920c56437ca35181b6c06f006f3815150bf08b77179f04f20e510b3e42cf22c5c94cc22bd6b3a7c361a368d1e43482c6110c900c9703270223c0cb00cbb064d8d67440b42c9815f4167a088c233e7508b2c20f130b3f430d2e9090bf40bf605fb81885d1f4a72c783c4d646f3c1dc10ec8a9cb0ecd078547cb23c99134e05d04fb106e846eb235181a9e0deb66f30d5b4358235180d5206f666f33a57174835f98673a19d10c90064a032e019658c542cfd17340b9e0b5504004213043482d92172825841cb1749895b60d481bd21a368d1e43482e9250c900c970327012100cb00cbb064db62598bcb52182d0216f024e422ed1a3cb184464b822389294417c740410d674648798478ba269d3decd91562920614434ca34dd0c90064e065b8e8cc1ebc84f11edd31466299054911010e8001cb48b261ce28d8590a323a0b0392acc09742a8de746f5a35181a9e0d6b036e01b780df206fe06eb011c50a90292d5d0a22f7818fe85710ab933ca65cb0c3646f3a37ad1a8c0d4f037c8375818ac858c167704a9416b29b202f8016c9096c4d82111e318418c302999ae74356d1a8ccde60a920ada1cf3a2bec29c424e50787a8b9568b4345802cf22cf973908b2706a3042251ab60dce06f381a981bb610db02fc2179868a22c6e6a50b9e203f12d16873b6be32164c132902cf22bd8739207885ceca10580802e5a26a7c3541452b8d5810c900c8f032e019900cf2069c18ab0d5ed196c8c9a1b81219a4af7c13c9081435ac0df2292d08e30afb49cb09a74bbf0fff0268814842230b9711cc90e654685e399d07ff81fe509b4397e1ffe06101c9f8e6b00ff007f947fb03e981fbe0e5f426d393d87ff8e6910a420c8e07ff03ebc0fe807fc727b0fff1cb7213442230b9711cc90e65473320ffe07d781fd1cc7c13681cae0e5e0733b98587ff83e3909b41caa1ffe0efa426d072487ff8e6140ea207fc0399226b80f34a8db13f1852c9c62422ed09b404d604d781c881cb48e5b472721c99164c0af610cc8a36c0b3c94b20467a1ba108e40d4606b5a43987ff81c0109b438ee0800b9684207011c00e380720727b04005cb123a5c1ddc07d1094d1b5882d02e5790b6005b1728d05a05cad0e4f516bee53a080085a04527814a01f34a4810593016790dd08d46036f0aba857b07ea820023ffc728c393d474f81ff13888425e53941e660800875403f422c980fdc8af625370af60fdd08bb5a5f0b3f8200222ed167e85a0430d23ffc71a48531053381068106c041818c2016a914ac38db432c232d9196e8648064d019380cb80d2f034e019a41a6e31a71290a18590c188bfe030082dac0c72063804ad0a6e8119e847219080e40d1236091f070701de11df4876a477321dd1191c0b26057b0909d0b3c85020374aa1a827243ffc71f807f9438c83a681cbe91bf1e2d0fff1c7924049191c06fc471d81d441f1c06a9035c2439820023ffc71d838e9440d0d91471dc3ffc0e8036451f1d0fff1c71a1d450e90873a58a70e8e87ff890e56a740d6b47e723f691a8c0b26408308af44572121062ac865c4324019546932860108810fff1c57038ec0ea20efa07c701fe5715e38b90a590e3110cb88648067bb8b587ff8423908e4243947ed235ad0d708d46035481ba00df8d4b61ffe0cb6464d033ec0a848abf07ed23f3915ec0b262539167a080104005c5324049191c0df6438c83a680ef044c6713237de43a001f096c2ca42c07a72e2756fa0e26e6dfab6c803c2213c83d8410010b40891b02470247c1c1c07785bfe01d95711c84f21daf0b3f430d2e1810cb08659465b232dd0c90064a064d0193819ac0d1b034e0331819b40cfb069b8c69c4a42854142a12185914ac0abf054d02a6c17fc05aa43ba23b990c140af60593018990b3c8600031701ba50ed484980352063dc1b360ece428104e4845da2cfd29643844452b0150519ee867c467da19200c940c9a032e033f80d380681069b0c558119eb1a7022c2239808e8061645b382a99154e8abf151f0b3f430d2e0750c900655067b81a640a848abf03ba23b9915ec0b2602cf21ba11a8c06ce1c12ae099644036fd4bc5816a9145c3156430aa19790c14064e034f06269c10076a9542a22b90c12044504eb0ed7821e0110108e4e00a11768b3f4647819701a36069c18ab0233d626205aa58d381161115e847203b5210f00832082e03ba22bd870040ee6455f8859c0c2a860a05bf9b6e85930909d0b3c85020374aa1a84e3c22ed685e36c8077322c981daeb7d00a5901161115eb6fd021e0dcc10832076a452b013c46e008774432402bd80cb8059e4467a1ba508e406a41213a366c0a04271e6eee0719074d0397d6f2807e45bcb03c5931c4b6c804dd03da909e237c1432c232d9196e8648064d019381a36069c067d834dc634e0541430b2185514acde62167e94b2022c222bd6e608445020c829586e008648032e0346c0d38101542d52c69c08e40b7e1bcfa19a519340d36030aa18242314047145978285c0904a0d1035e21a980d800d9f40f316f304ada1e81134e05f00797a5b00b41c331c0cd4d772233084f21ed508bb459fa2afc53a2054250b3833dd0cf88cfb50b6019200c940c9a032e0346c0d380681065b0c5584a4294b2022c222bd202a841904170239808e834a5154f0400459fa18696ec2373e45170c5596d90065c465da19790c900c970327033dc0d320d1e034f015054a428616452b374a820022cfd0c348658432ca32d9196e86480325032680c9c0d1b034e033180cd20cfb069b8c69c0a82a521430b229586bb805aa4305018990c00374050b70d4e908720877046bb6c0839d0c83db0b452c808b088af421e01114083236ec1b0b2dbf442dc320f5a178dc186e2808bb459face440a828cf7433e233ed0cfc86480325032680c9c065c067f01a70198c0681069b019a8119e8a8f18d3894850c2c88e6023a02a9916ced77211768b3f4295029586e00b702432402bd80cb80d1b0467a16a908e40b7e6e090e1a42788e1790ad89149a1841ea909e23d9e199c20b844d3895b859fa18696298b1315910019200cbc8cf7034c819380a82978b034f029580c4ca521430505aa8200221dc11b60469046b839ed6dc6073a427936bf82548d0bc1d1c8b261b6c0ce4467500e7742f80831048e6167a0a540748457b0d9a00b3c86e846eb235181a9e0d6b037201bb00df20deb02ba214e521d4c5592650d6e2083408360457a145462ac92eb12b736aa0a8308bb422c222bd083436aa02a0a33dd19f68648064d019701a6c08cf4473011d00e908af61b238afb01d1ca16c21f5052a03a422bd86cd03647056baafb01d1c8bfe14e88150942ce0cf7430b219200d38c69e0c3485d002e60ba410e748d1b4347234790d20b184432401928192e064e032c019c019d60676067b81a000d320665066f8341c0d300cbb066b834ec1936315618d3811616c4a3662420d020b80e908af61b238afb01d1c8a7f42950d9a015ae8bfe0613a183118de0638209f0dc646e3a35180d4806f90374b52d845da3ffc102c8a5710f1010f808240748482e22bd827ca88fa023e0162009423647178baafe41d1c896e02a8229fd0aac09671a7f8133009a828be164c20ae0b3d0b3f430d2d8590bf40bf60311038fc0f920b4602d2839996292363745cbb179830a21a650d348d36469ba19200c940c9a03270323c0cb806790663019a419f60cb70457ad88d6b3a114c102d361e16e622059157e0a5768630401020c8c4c41fb6b4cc078da25693b90256e186cb53a44fb013f01c3c07c00235011b00e54940246d3a1b510dac8d4603520353c1ad606ec06c7837ac24ee078442e80d7e926c0338910efad0bda484a7283c94d765ad742cfd0a6405aa424a8d5cd199e86694325032680d020d361af2a28b80c2a8616456d82d9c115c8412154d0b3f422c222bd08240adb055322d9c30a418590a2c12ba167e861a59f905aa859fa2998111e114a58c20c61814ac05aa45670305c223e2b7e11768b3f5a178d6e022988658465b286640c900c9a03288329c0d100cfb02a0a29580b548ace025009371106e847e08630b3f428a8c5590cb886480667033dc12b6854142501379859fad630102c8a5708a5214c86b388648032e0346c0d3805aa58d38d675196e864e069bb58d90f208bb845da2cfd0cb0069910f10866c119e8cbb432f2325c0c9c0d1e034f016a9634e1b5e21b30c8f50b828418922c1961196ca1990324032680cc806696ae5357b465b232dd1934064e067d834dd9c9c1161104e35710537081e10cfc864e033507c480944256a167eb566103c233ed0cfc8c9a0327034d80cd4252145c3095a859fa1708170e252144ad2824469b42cfd0cb00cce067b81a640a82b5470f890d5451974865e4325019380cf4069e4a470b3f58ab01161104e095a45c3829b909448cf643270666859fa19252586864a02e1019e85374205968768a566807069059cf2193814ae41a208008ada1a94210980e00843446ada357d1a8c0d4f037c837580e2c8c36457b02cf90b3c8b1627b533001a140d311172e34f6178ba25b9a8f42cfd17360b9f0b5508bb42e8017305d208d1b4347234790d20864803250325c0c9c0658067581a640d300cbb069d8326c62ac31a7040b21161087c21e20467a23d869fe3217072da2bd9a7d418690a028c37031701830613c1c950e50a9a309388471845da10580ba02e90468da1a391a3cb1845910019200c940c970222811180834082e032c0341c197608cf58ab011c808b088e7190b839691cb68728455f82bd8699686e846eb235181a9e0d6b037601be41bd6047145f7a53999154d26d8a7c2cf90b3c8b1602c704195156c8d46642934761a492100411768b3f5a50a2afc2e30216710b6014c437088cf7467da19201934065c068d81a70196c31561290a1161296408af4467a1064105c08e6023a06ef514ac05aa430502dfcdb643c3d1cb4a2511a4d81f8915ec893e0dd091870dd50658067b81a640a828616420d028b8457cbc5d68ba861a455f85c6042ce216c0dc22205919ee867c467da295c0c90064a064d019700d380681068b032d862ac31a7022c287880c2c8412128b0aa79a3022e58d06033dd19f6867e422f0241c0c900c9a03270a95c0cc80d06065b019a812b488af4f890128911f6047c029822b99a2f2d0bda2ecd1401cb4a25103f122bd8449e86e846eb235181a9e0d6b06af811c510ae10d211768b3f455f85c6042ce1da0506ca683019ee867e422f019200c9c2a57033201a700cd4095a5290a7c48170c128a167e88164647a19256806864803250168419ee067a05370541857b2250855f85c60157e1da0506ca33ed32a452ca167e855405930ce31172e33a142548cc2867d88a56052b8d00c102cb3ca59c90ce95653e079e4b79a33390c900d1b02d524ca46724059e59d2aca7c0f3ca19904d3047382b08a1a10667a92110c9434ba167e861a4647a3259193692c343240325c0c9c0662066701a641a76069018d3816a90c2c860a05c30189912b6895a43001dc899f52ce459cf422ed676c33ca49948ce481676858819d2a25b8653e079e50cc8269866c2b35302f008684102c9f1245f72c55843c40cce42f4022bd119e8648047d011f019ac0cde04b389969981282c50b408c36437421ba51a8c06a4036201bb00df20d8f19c4a2dbc17dc85f005ef012d818ac850526c105a042008cea067560e4e42f802fb916de18e146a301ba1058cce48674ab29f0f3d09a619d22cd4d0d0ca7283cac26984d3c11ce0a83338b0392ace483c442cfd1a36868e468f219200c940c97067b81a640cf40d3b12918541857b10f2868dac6110c90041a067b854199c3a82b864e282c60b40a93c0b65330a02fc22fbd65ca05e002f4017c017bc333b19bc0cde51a8c06e8107e859e8376333094e503c79134c219919a30cdb466a6336150d08c558667211621a36868e4348219200c94064e0667033dc0cf40c9b0ac2029b903c4cd4c3e24a1a1040b23339199eb156052b819200c940458467f01a04082485c6167e8c8f464b21920192e0cce034c834ec2b0804ae58d3816a916d6185a2de6893e0667219200cb80cd6066f0c55812ce08af441704ca9981a1741997c22ed0b100474059da233d0dd088f606a3042b00df2493a0f0087814269017305d208d1b4347234790d20b184432401928192e064e032c019b00d00068a066f8335c19fe0c9b05478cc44102ca1e202148a77c6618abfa31ef3220020c820b8642e8a1f132f0a5702148aa682a48379d1a8c06a2036e01b780a90cc060ba01c9653941c9a40e41002080088bb430d21524160c0b0702c201180118c0c3b061f81cb964da855405930c9c064e207895961225b865b632e546f3a35180d4406dc036f207382d0230d90bf08bef42f30179417bc0bdb062b2819c2d94417c6582b29f079f286642de689a6049f033390c900cd6066f0259c659085e80264a13290a22082e115f05a045f722dbc31c28d46102087e994e5079684b70ca24653e0f3e50cc82698655685e8195721920194e0cae066b033780860096704cb21444089022be0ca40cce0340329182d02152417dc8b6f02f3063851a8c0dce03740167916768af6652505a042a4817c017dca0c405b7817980b3c8b3b4c70a2bd81a8c0dce10c78b1b859fa5610134c05aa4257216d80b68049531af0b3f47ff8346d0d1c86904d06219200c94064e0667033dc0d000d27033d0326c40f088164537229e80b420b8705e382569104c2a9a3674c762172e05d018ec078987e322afc53a2324b178ba205912dc0a57192ea2e5c5d208d1b4af8a19200bc00680153f0b3f47ff8859c3708867c467da192819340681034a032d80aa08a9f420902f1d08b08b6705170616859fa14c4646821670dc22848419ee8cfb43c4a192019342dc606830346c196c10804557a156114ac082e02d5222bd16fe49ce172e05d0174821e250d1cadc6032502fbd1a0e05e8155f046802ca0285c42f28d46036c81b800dc806f209609c8c868da34790c900c97032c032ec62acc4c61fbc18f15d21320d642704f05d410a1708e30de7634931bf19050c83942dc31f60f053195086b05a0461b21778af8c22ed63f88424021281c68080415f142f0017380b982e904ddc8346d215c25ee63f031f5439cab85439e43c5d5c2a3d6a09e23c1a1176b1a30278017380b982e9042bd0346d1a3c869043240325c0c9c06580331019b019760cd7064d8c76863b618f74215010a4119e94b2102d29df093105e02be304f063af1056628b08bb42e7017305d20857a068da347963088648064b819b019760cd718e121004088c1bb90467a57c5085405e031ef2f8c482b085b98a2c22ed0c348b0602c201fc00fe2078947ab213d02be29189174821780086c8d1b4427819200d000aa6429f0552875723c390f048581286b12800c350789492c075e82f40bef97482427ca7441681186c8d5b4358235180d52c6360ce2867243240325c0cb00cbb631505a0461b2356d0d6091bb06a301aa40f0086ec037c81bd89524c55822c44084142c291a18f642720d0cb1821a1d0d1b468f21920192e0658065d8c558457c3ffc0ac00a8f153f0bc618bf0fff02fc838fc1d4e0efe03e481f680fec0ffb03ff21fe91ccc8c8e0245013680acc315503f022be80800905608350c5750dd086ea46a301a980d444c5e0b3c9073167d0420020f081682e803c6d09e43dba479e22ee0ba00f1b47eda3db909e41f1d057b2315905702bd8821c323c0cb83131102d08bb44838121189a410858a14b71817de8bde247b043e189c21965196e864a0327019d01a6e04e0428a0c27845da116143c4090705170233d41aeaf22117694b2022c221ec467c3ffc60c2311a588b81c950eca070803c301e380e740f1a43c201e2842700c8e1748088080f10b068086b0fde03f22ba4187b4ba4061f2b11247178c39439744b0d6116216e1886ac3d038a422ed61ca0722039201ca81cae0e5e03988399c1cb48728493888808614e847142390233d08800907023e045687ff83f9c1f9c92c3584588588614eb0ef452b0a71c53f473a50930afb6086a8d5b46afa35181a9e06f906eb0404918ac30d9191c0566186b218a40c54075407b7a1fb915ec043558342285c0b2812ed252f0400585ca207c0872043a043b021dc08dc08de074b03a7c61160e7b43a4285b815ec043549f2a356d0d5c86b0458b035180d4806a9036701be40de206f6529330861858a1681186c8b5e05af8177837b857c661588f7603e881f394902927a080085a048cc2246c091c6d9211768b3f50b106f0c6138845e04ff876fd31ee93ad45b58498845da1869088008cf44838115911f63090453d814c036348c370c190b3f453f22ad914ac0b7f0b55061a4bc58189939d28601275b04f203d801ed01ed607b1076b888081eceb068021b26ce815ec2315437421ba51bac8d4603520353c1ad606d806e381bc41bd6047142fc22c5c11d6217c09f4056c86ada357d1a8c0d4f06b583758608c11c6109e042a174803ffc60888582071783a580eec07c003e803f791fce8feb0397284d444040c8e021aa356d1abe8d4606a7835ac1bac047143f4a2c5c15ec2cfa11768fff0467a23d8120e302c0392a3c590e10078e039d01e301e34878403c5084e01e1e8c8e1290a6f0c5f348788452b02bd9180c3ffc4a428609180d81c500fd007e4509f83a380fcc0e5a477303e681f9c8f66421b213c88ddc2cfd0c348fff10b106f0c5f3485a105b3029580c188a7e431a830dc275a850a0637829780b140bfe030082a7d0880216e055701159088a2fc817e7abfed0e400ffe57ec8e6787ff8bfa40e44072403950395c1cbc0731039921ca11c9c8c8e04a30285839a889d74873a64b86cf410015fbc884e070b238695aa2043444a302858133697f91ab70fff17ec81d441df40faf5fb10c8e5fa10fff17e924049191c1fce0fef07b697e807f396a3415997e3c3fd80e320e9a03bc03e981cbe9fcd5a8904d23669043646ada1ab91abc8d5f4358235180d4806a606a781aa41ad606e4037601be41b360d86036b037580dec242e084b8be6c5f580ff603bc03e988b9410010b408c36568006d6008e2af9f08b9231591236091f03b52141827241681186c8bfb167c87ee967e0e9a845da2cfd39d285aa4321014c016fe0616453f21800152e04400557a23ec22b42cfd0c348fff17500bd8d0bb80bba0623818901c6e0ff747fd03fbd0e6087e543cc232380acc04da055f8bdd45d8629cb1e2f08bb4215010a4102c8c8f4324a32590c90064a064b819601a0e0cbb0467a241c115e88fb023e055a845da2cfd0c348fff178ba17e40c440c46071f83a9c1dfc07c903ed01fd81ff60b4602d2818700ffc87fa473323f3d1e6c8c8e02b301368157e2dcc45cb817405d42ae3b4215010a4102c8c8f4324a32591936864803250325c0c9c0658033601a6419760cd703480af21119e8512028a01458145c08f60457a111408f80f6e42790b7855b8c05e005f7a17a0366804b407a3a25dd128c05ee050b012400960923151df0fff1775a2af8157e071403f401f911ef40fc603ca239691f9c84da06470bbc45e0a2ec314e52ea1859fa153815360429040b2323d0c928c964961a19200c940c97067b81a641a7c067a069d81505499e05c214dd05d017482ba855c76869042149067845dabb550ba02e90488c0ba851a368d1e43482ba3d0c900c9703270bab80cb00cbb064d8205908500429020901e454e9c3ffc34182ec2438701f050f8c87c80394a1e451ef4856606470136853a2081642148bb0c53943c1e0952ba3e1176aeaa4254844605d1eaeae1758a33dd19f68648064d0323c0cb80cb6040b287880824a74e167e8a865536937987e321e5953a20429102d08bb430d2ba8545ca8b0702c202318187e21211f8d1118547f08bb459fa21bc08700e9b03a901d19115c8abf032c232d90c900c9a068d833ec2e2290ce167f0fff171d83c9c1d9c070a079703cbd0f24079a479b839d80f322280079b01e440f300796039321e51191c0abf14e88205914ae2e4214f88b9cd09e41e421176adc6172e82a193408216c067ba19f10c90064a032e0327c0d020d160467a1055154e88f6021f016200f2aae460b1508bb459fa2e5c0b9c05cc02fc216a90bc00d1b468f21920192e0c9e0340032ec082a8aa74467a10f80b1008f603caa6c691e3e8af6062b88c4c59f422ed167e88271706877050b9c05cc53b70b3f430d2b2e1176e05e005e3017885bea8fff171421ff90ff48e6647e7a32380acc0abf16e622e5caf8c3ffc5bec2e144387039fc1db607b903e0a3e1c0f8c87c80394a3de90acc0c8e14e882059092c07a6427a119896fca295c5c1a1dc142e60b8040e5ca77e1176861a433e233ed0c940c9a0340832d843c42a574583016102a843ffc172e05cc14efa3f791fcea135064715f1859fa20595bbc42821ffeb7ca1ffe2cec16f3a2af8157e07e803f221f981cb48ee607cd03f39191c1b3a2be32dc8040b2326d0c9c069016eca2cfd5bba05aa42e62dcf87ff81ff90ff48c8e5baf0e6614e88e5a859fa3ffc5b9e8b9702e6016a90ffc85662be32dcc14e883f18e74c2cfd0c3485fa05fb2672852b8a7c56e24379d230e37aa11768b3f430d2b6d05b228b0602c2015410d0086814324019281a36067c02d521730ee0c2cfd0c348fff02fc817e817ec0bf7071f83a9c1dfc07da07fd81ff90ff48e665339232380acc0b9702fc2379d1bd48d46035301bb01b0c1172427a03d7913f6043e04dfa105519d48c9a0ca10b3f430d2b61d0c900d1b034e016a90c4c85cc030519b8845da2cfd0c348c9e032c033dc0d00068a020aa770514fe843e05cb8173014bc058a02d5215410d1c8d1e43250325c0cca0cdf0350832ec19fe0d3b0467a2a3d0c4c88f6048381558155c0555031a814280c820c764457a1824088a216e025086dbc1ffe2d44569f267d85aa685665a63072203922d4e87ff81c010acc38ee5a8c85660395039780e620e6707272b4a439443ffc1ffcb4ba0f408f6a44a30285813aea9c90d9d0fff1699a28dc20248c8e037d23d190f6c86a404a3036784ebc3ffc5a500ffe03a883be81f1c07f403fe03d190f6c8a1639a9040042fc2379d1bd48deb437b235180d4c0d4f035481a881ad606ce036901b900dd806f906c301b581bac06b0121706d6059f82d0016820b42859f08426021a070082d0230d90bfc07a447b7a2858275410010b40891b024704b08200216810a52248115d70400443b81d2115ec2bae080084714208ab3c11ed687a244a7028584ebc30d918ac850609178a46845da2cfd0c348fff027c813e80e1c0e7f076d81ee40f828f8703e323e3c0f90072947bd21598191c0abf14e88205914ae2cc345cb817300bf085aa46f3a37a91a368d460353019200dd80d86064f0105522e4843e027a07a68543268100cf8864a064f833681a5c041544bb210f80a2c6fda11768b3f430d2aeb8594e84f9027d03e181f1e0f7a44bda2afc0cd89b284324017380b9885be167e861a55e20b23517740bbb062381f95157e2c8f43362336919b6866e4324019281934064e0647819700cb20d17034109ff840b425ed144c12f211768b3f430d2af4914ae2c13164022c180b080fea14da22a990b9cabe20c348fff16260b1390bf20e3f075383bf80f9207da03fb03fec0c3807fe43fd239991f9e8c8e02b302afc58be2c5a432c21965196e864803250193819ac0cda069b863dd0a28af22120e0a2e028a8af2121f8a71a11768458421f03f6d1ebc84f40d8d219200cb808cf447b0af6c7b742cfd219ab0ee11768d1b468f21920192e066c034001a2819760cd7067f8233d31ee88f604838b0100a006c6258448648064f019600cd80cf7020aa2a19087c0abf03d4a1c500fd007e447bd83f1c1d1c07e6072d23b981f3404f411288afe5144e644211768c8f032e0335819fc08cf447b0241c5808199c54f7819f1151e064a03408551845da2cfd0b4a05cc14da0af650c90065c066b033f80d3808cf447b0241c57ec8abf05478afe50cb2864a066d01a041a2c18f74553214002c541161087c216e57d9061a5536a68100cf8a52143250182819b40626428018f787ff82af8157e071403f401f911ef60fc7074701f981cb48ee607cd03f390fc48f66464702bd853464b16167e8cf7034c815050b841b38428b0615840b2323d192c8648064b819540cb0066c066b89958c7bc2cfd0c3485fa05fb0c27859fa186913fe2bb5025f225ed09a40bbb025a2335919ae8648064b81960192caebe0cd88cda432401928191e065910f10816845da2cfd0c3484901597a22fc08c009ff02420ad1c57308bba02d101f9556688abf03240323c102c8a5710f12ac142a8c2cfd0c348fff15af217e817ec0b4603ff21fe91ccc8fcf559a232380acc0abf0324099c9191e0cd6066f02e5c102c8a5704138125843c48f5e432ca32d9196e84f40325032680c9c0cbf066d01a0419f60d3704752154514fe8c2742c401558155c0fdb42890145812f48af6025a22cf9132e86ea424f01a981b0c12c211768b3f54ef82059191e8649464b219200c940c97032c01a641a7c2b34434c034ec08b085ce05b5811d0258693ad1267860c859fa16900b4a05a102e60acd10c900c8f034e0205914ae21e2465b232dd1934064e067d834dc4a4415060cb0066210f10116110f61262553e08bb430d2ac7109f204fa07c303e3c1ef48abf14e882059104e092f0823a346d0c90065803362a58859fa186956088bba0623830e80fca8abf1587a19200d00068a02c50552845da323c0cb808164467a295c104e090702a8a116142e61a0611768b3f430d2abd9160c058407f503f1953688abf02e7015490b5492540d0108bb459fa18691ffe2ab142fc817e817ec0e3f075383bf80f9207da03fb03fec0c3807fe43fd239991f9e8c8e02b302afc4ce48b97156921920191e065c040b2233d14ae082704838116153cc196611768658033601a64184e8512028a01458145c097a422c222bd104e08164324a32590c940c9707eda32ec19ae08cf425a223d808f81b3447b7217a015ec04f205f7aa68c21e6379e11768b3f54ef82059191e8c96464da1920192e064e032a81960197606900467a16a9120e092e4b050b3f42d2016940b422a6907bd03f1854ae05cc1536aaa08102c8a570413815050b842a854324019700d38103d5290a241c1a6e845843270cb7832c01a6424e61162167e861a4647a325925868648064b818280b840655032c019881a7c0d3b02a0a189914ae054c132b019083b46317e167e999c42a121708961c22ed0c348abf1526213e409f405cc14e886671102c867c467da209c0c940c9a066d032d83dc025ea11768cf7467da192019340c8f032e032d8102c88cf441394d7845da173053a229b40cce2205919ee8cfb4413819201934065c065b29d3830d23ffc1e2c870803c701ce80f180f1a43c201e2842700f0f43c481e011e0e0739078b83c6c191c0abf14e88205908520a57150ca17300a6021670cce2858821f48cf7432401a704a42860a0313218b1106422ed167e861a461b2a77c53e229ef42f002f180bc4216242d522e5c1a368d1e42fc21920192e0de7437a2327819760d3b06a301a90082a88cf4313235ac0df20dfb021f023d80c6a0c5643c121e2108e2858c02831a1e843d082c10f142cfd53c605aa42e70859c33389a0e433e22ffc0c940681068b1b18868da64150c900500363508bb459fa209c125e05aa468da34790c900c97032c032ec43c40458448388cf859fa326d2e30864e02e6017388e7c1740134e9f661a8c06c109650aae0aa308bb430d2192419740cda03408205909788a57027d02a9d160c233e2964890702230196111fc86480cc10fc6455f9b3190d705a0861b2a6990de08d46037601be40dfc0c56428602c9c17b452c20b40854914bea1dc82d02152452e4059e459f2a4b5164e0b260844a2c5c0b180479037ca1be91bee86a606a301a901a9e06a5036d01b880dcc0ddb06c70369c0de00de706f301b18159e0a46450b012d852f621dc42f8a2d580b8a0bcf0bf105a049b0016c9183c29740575a29d8960c1001113e1046186c86e84374a1ba91bac8dd746a301a900d4c0d4f035481a881b2e06ce037001b900dd806f9035f0366c0de20dfb06c3037ac1b5c29534282029190a180c5642c6138f94a8a227c9ad41681528805b254a588c4c136ea5260b18050643250c36462b287750c7c060e09d505a045ab03078527409d644dba49a949bc216823d42c9817b663860b408b8e02e48bef850308c4d08008411424e029d815d68acf4443818184e7c30d90b3c8b3e459390868200221d810ee0817023481c890e8aa8fd059fa2be852248b7e0537830780b548aeb42f101b91097c8d4604fd027ec521039ea45262521473d21824520485181484235181afc06ce432105a046bd83668138e84e545bd849c82a48a1a51a8c06ac06ad9700859fa2638450e84b4050f827fc0a00257c0da605aa845daa34451b608cf4a5923e382d0230d91ad606c403648365c0d9c06ec037c811c5096a04ce4274216c917be09b7462b228180c0a05e443590b3f432e232ed0c900c970667032581a3c095b4c79a7db845da2cfd0c34845e0239010a813fe04840457a1161088a043c043d811d0507ca85d46672333d0cd0864803250325c191e065c066b033781a360d26034e033681a7e0cee040b210584d3c041904170a19c097c897a424802498096885aa44c7017a8132e8b7e02e22283c0a24050903048189918ae0c5f45ff0a1f05120909747b5a3d6d1bce84f106a32869943a01ec90f508fb7427882bd850d298c606a3029190de00de710bca81c10b280b2702f8a11c51bcc86a40d6d0400443b039ed1cf484f11434a13991a8c366a15f4129c4832a1650164e0d460238a1ba01bce1320167d06a41b370d7e03672079859fa1869178c05e20313216a90bd205c4431b018e4517c2cfd0c34895b420c82059191e8649464b21931413c064803250325c1934066c0657819940d120cd7069d8343c089084a2425a02b380a680b8604bd215b9178c0b1e0c4d283b04ada10651f1c3ffc199c8ccf4334219200c940c97067f019e00d0206850547815800aa485e24fd308bb47ff81550502027f646672333d0cd0864803250325c191e065c067f033680cf00681034282059151e05600a590233d085409ff13f4a1788124c12fa1ffe04290249012b9199c8ccf4334219200c940c97032e033f80d020d16034282a3c0ac021e2045da233d120e0458420a015450aa08bc60b1508bb459fa256d31e62292040b21280083214b202d5222bd1a3c848424a708bb42150121008b0847402960550859fa1961196c8648064d0323c1a360669446d10980b550afa29c7053c045da2cfd4d26855413dea10200812086f021c0231c08c80e9b03a9022b90cb08cb6465ba19201934064e068d819a41a6e095b4c79816a9170c960611768b3f53b5214900a4a052602d481ee01f3c0fa703ec0201c101c0b4702d30150519ee867c467d233ed0cfc864803250325c1934064e032e0199019ac0cde034a81a700cac0cda0340834b819dc0cb6069b019a812b684ae4b5f89e11097004b904b7812d1154c898f13c40233d090898ca0c3489070517a18b0958c22ed1ffe2777136da10a8097408cf448389dcc115e8bd7023e023e93b5c1869178c0626460313ad845da1869120e050a0457a28bd08f80c6e04cb04a2845da2cfd4d782748448b824680ed80eea020302d38095c8cce4667a19a50cd486480325032680c9c065c033c83368196c067e13a50233d43360a6e02a12150515340a9b0979042a04ff8976845da2cfd0c34a6da139c09cd50852049202572333d0c940cda025e225d9176e04f94adb061a431281fc12b6c22ed0c34a714427c83e18117e046211ed88e794e3c0541452b02a68153626e252e68192012b68c8f032e0346c102c84a0209b271b04ada63cd36ac3339199e864803250824119b405e220ed0b3f430d295b5176e05a2061d09c194daa095b466721920191e065c134f0816937121920191e065c040b29bb90cb28cb6465ba19281934064e066d034b80cd20cfb069b85afc0a848541454d825e9180c05140c2d08bb4a590233d085409ff0242025e9115e8cda420c81928199e256e0caa06580336033dc0a848541454d899584bd422ed167e861a427d02eed2b6c22ed167e861a45c3820d8474e081642d52411c191e8649464b22edc1776064803250325c0cb0066c033d032ec14dca19b0467a10a91d442cfd0c3485a802fd02fd81ff626961359219200d321852191e0816534a0256d2d7e16f3024f03d791e8e8f6e4278817c0142c04d04364a35181b4e06f006f3881c0523422ed0834083604ada19a519340cb60a5926758249012b921fc19a6167e861a5338a2d3c0b5005fa05fb01888188c075207e7a2afc4d0692ba4e1a24bd067bc22ed4ce60542467ba33ed0cfc8648064d01938191e065c065b019a847a4205a119e8484115f05310d020614859fa97d04c96265246672333d0cd2866a4324019281934064e06478195819b40cb6033f0994d157e2231454324ae8122e091a132b025dd153c25da144e09fb04ffa58283b92605859fa256d095c96bf0c7981230092498b211768b3f4292014940a4c07b807cf01f310a828abf067ba19f119f686480325032680cb80d060340832d84c6208cf4215012100aa0847408b108bb4483822bd08f808fb0ab10b3f430d29815157e22404e0582edc0bb80bba05dd8311c1874260c441b02059191e8c9643240325c0caa06580336033dc0d140cbb05432983d085423ce20a7260244bd227fc2c54150919ee8648064783418102c882f0ab30f7a03f283f1915c42cfd0c348b87041b02059474e0c8f42d521920176e0bba03f2a1a00157e154a11768b3f42040102410de0438074d81d19115c8abf032c232d90c900c9a068d819a419f6095b4c7981509170e16aa11768fff12b6a1090084a046606ffa1c140e200e3a420101010117c046112b7221184af8970e14be150a199e86694325032680cac0cda065b025e9144e09fb4b05259912dca346d0d1c86480325019540cb00cce0657a59c859fa16a94b500b3f52c0a2e1812b6a29306672333d0cd28648032503268195c0656065b259b834ca1a691a6c8d374324019281934064e0657019580cd20cb70b5f81120088022ba167e910912bc016a90a640c1702a0a150915342581434d234d91a6e864a064d019380cac0cda0334832dc12f496bf05138110022c494850c2a869c43210192126cc1788124c18f3492404bc868da34790c900c97033601a641a7610d9428002f184bd4878070342cfd472623db128a893e908020a570211010a409240541425723339199e86694324019281934065c066f019e419fc069c03500327c0d020d160349034b8196c0d36020aa95244a4ea52542bf075e845da2cfd0c34887a021f094ed160c0584061d82a990bc405aa46030170830a422ed167e861a45478947c119e8a6e448382e1c0b8005c20457a11f011f608fa04cb84bcd0a280500063b0626859fa93f4151e251f0537217080c3492800c2b08bb459fa18690a6405aa42f102db9154c8474062d858a868da3479474e8648064b820fc199c066c034b01a6419ae16bf0c798256d2de60836025a015050a848a9a054d825e90a28050037ed0fff03bb01f411afc10010c348fff1264a3a580eec07d007f3a30ec0e5c8fc650f001d79108c24da126ca1920191e0816420b02c9894dc2c980b3c86e846eb235181a9e06ec037c837ad1f4c223c14cc2b7a15ec1fa6167e8cce034b01a642d7e18f304ada16a9170c0c060c292170486ca17880a000bff03210c5f924ea2118470623e11251a92f849748738077703bdc46f41c921d0e07d103eb08dc872bc8f8847d8249c5101092c81ffe0e5a4a418fce882221ba10dd48dd646a301a981a9e0d6b035a0357c08e28435022101ca1113422da1d7c0761072321cd41d769329462b249545710fff072da520c7ed42cfd0a82925f0299209691f423339199e866943240192819340c8f032e034b8196c0816420b091954706a481057b01dd01efc07ea48ff0af60f9d057e0e6b08bb4a590233d08e404840457a11610834087b02a0a295848e48af60e91054910ad811c51ad68d4606e701ba0164c0af6059da2c6d18ae0c0627b708bb459fa9079296408cf423901210115e84584222810680878087b02a0a14a814ac05aa45bf0909c080085a04593016790dd086e946eb2375d1a8c06a406a781aa41ad606e4037601be41b8e0deb06d7090ac485c243a4527814a42ba490e042b611c6080085a047ff821dc1d3e075143a422b5d0b6485b8249d0f4e4a01213c43d8430d90b0a0b0e02b507ea839222c980b3c86e946eb21a901a9e0d5a06afa3f38200216811ffe0b2602cf21ba10dd286ea46eb235180d4806a606a781a880d9c06de06cd81bc41bbe0deb11f908fb91236048e048f83bdc1df48b5a02d701d5947ee05da1149817e11dae876a50be06f2013cc139213de0ed7444d030684eb41524b80410010b408a4f02940aba820028f88208c3ffc0fe894831cbd10db249d0b3f4c798256d0b5484a01149081691a0072287ff81db81eec0f8e43952520c3ad42cfd19ee867e432401938191e0d1b0335063b111b4256d083208af4483a3c1822014d7845da8f01199c8669432403268191e065c065b020594336114c424208cf845da2cfd31e6095b42d5212800a640b860ac2020590a828c8f464b22a6815360648064b87c8d0cd80cbb066b82238096808cf44ff897a868da1a410c90064e06670326c31d80816424904ae859fa2118150c8542452b082410c900cce04ada2e1c106c6fd2157e224044230108831d88c8f4324a326d0c90064a0327033dc0d140698034808e090afc83a646f02361439c01db81ddc0ef7039221d5946e089e61daf0e8707bb01f440fac0e57475ba8dc113cc1ec63c5a236846a3035ac08e290ee4839843b459f415240d580d5b06b301ba0086c918310b70fff11ae23f9d0e5c94830ebd234b039101ca81cbc21410723278b40e508e5b444d011711acc86b446a301a981ad606ea45cf0fff11a008d190fe894831d7d0fff11a183e391a0c520c0eb40ada467b0fff03a8a520c39ac3ffc20ac233603b121ed9113409e622fd148303b084b0d1d76a315437421ba51bac8d4603520353c1ad60dc703788357c1bd604365191223d808d08552167e85a05180a11c50a540a56058b823ac0b54856c45bf085f026c216ca0b3c8b2745d90c36437421ba51bac8dd746a301a901a9e06a906b581be40de20deb06d7011c518aca1dd450310dc859fa186914fc853002d5218310bc40635061b88bb10dd08dd646a30353c1ad60d5f0238a10d908e4084f02c51bbd861b21679167c8b1611241073859f22c5c238c22ed167e8fff114208ae01e4e0ece038503cbd0e4c879a479b81e51091404da064702afc2e302231467ba33ed0cfc8648064d019380cc80d06068d832d80cd41f121105a8365120e08af422c2111811f6047c040b2209c12b484a245c38170455b43ffc134e2240038a03a381dcc0f9a03f403f1c1ef607e443f3039691f9c848a026d0323844f8851c028c08944186ca29303d4a2818140e21df46b5a1ae11a8c06a903780379c0df821dd462b231ed0bcc881830d42cfd191e8c9b4961a19200c9c0cce0348063cc12b68b860b550429024904bcc25748a01134e2240109f87e487ff83cbd0e4c85660f3508bb430d23ffc44ea0f27076701c29117c3ffc134e2240038a03a381dcc0f9a03f403f1c1ef607e443f3039691f9ca26510f08eba87b32882844a22259079da2858148c8da746a301b100d9204b543652199104f08684448e07e2510022bd8082c894208d0816626b4059e459f22c9c186c8b17058b0877d2dfc315a1176910910cd8879d409e08cf50f1203d859fa2afc2e302231467ba19f90c90064e068d819a831e6095b4257216a90924426229f84aee183463661e5e872643cd23cdc0f288abf0b8c0882d41b29da050b3885b008bc0907033e233ed0cfc864a064d019380d020d16065b019a8115e845842230205914ae08270209012b9154e851602c52316c30b48780757c18691ecc84f103d4a5311186e8702271085e2304508f60234215b859fa205914ae04290249012b9199c8ccf4334a19a90c90064a064d019380cf20c9f069b019f8082aa078443d010f814dca1da42e1110a845da44244070a19b0467a12108a6c15f8a27c15f8a41c3f1c1ef611c6212e05a042a490a4845da8664413c21a10467a241c115e8446040b2295c08520492025723339199e93db43240192819fc0681068b034b8151e058a06032178855342cfd2d7e94c44667219a527b686410324032680c020d1b069b016a90c141856142c0a4644cda25390b942fb90b8a17e2148c8da7436a235180d480d6b06fd811c50b1818d2197698b9032e232ed0c900c97066703478f894241c111c22be0cb08cb6432403268191e0d1b03349f1282f207f4c2fc412a04eb415241ab606f006f3810d117dc8857179f0abf0b8c0768119ee867e4324019381a36066a0f8903dbd142c1e920b408c3642a490cc861b215250314279813de09ea027b13778325065989f8040085478aa68fab0b3f868d85aa8279013d03d2c186942c41d1d43210316830b434d934088c9a0200833eced142cfd0c3485e205e30743939dc4aba3b8276fe1ffe215443fe21cc5191c0566026d132d9056227680a3c0a3f028c884c9426a213f50a328364427084f20ceb2159839443ffc4282856603b1227983db4391913cc1ca21ffe213b03992158472d43ffc0acc05621f9d0fff0392a159878d43ffc1fce85660e5d0594045da18691ffe20d81085a2c1c0b080fe7461f81cb91f8c8abf107581e25424220d50ebd0fff042305c603b408cf7467da19f90c900c9a03270329c1a0c0d1b034a832d80cd41f120f6f8217c0ab0855a429805ec907aa83f0420084f210820728832402ffcde943ffc41d61eda0b3c8af61ecf0725494ba4bb515ec1e220800a0d9072d210d5252e8d5b422712239078212a441aa20d64994a0ea87ff8837109ec07624723283950744167915ec3aee40528af609769396821aa356d0d608d46035481bb00df206f60873a0da906a8eae855f9bc38a730bef855f9f4f8ffe20d4891f065c8723227a8a1ec1ca1113c1cb4272d054902f8012091aec8d7746bd235180d480d4f06ef0379c1b740dbf41730549037421ba91bac8d4603530353c0db806de06ef837ac0a9045f20cc40cce024c895a87ff81cc90e4aa0ae0e5a059e820aa4b1032cc1ba140d8375a1ffe1ff1102c81cc91cb48c8e02ca8158440ea851a026b0136441268d4640bf0b3f4647a326d0c90064e066701a402b0818f30b550c5645ef1bdf8374082302cf43268334c2cfd191e0d1b097a881682a481ca1113c048246bba1af11af486a403530353c1b7406c006cf836fc0a900aba429d014e40ae204a813af18ec040b2295c2a0c8199142e1ca20a900aba429d041182d022fbd17dc8b6f37910d4606a781bb00df20deb24e512a51bed0c3642a48817d1a8c0da706e701ba0dfd41a881aec0728420027fc8208c17c02af48039191c0566026d016504040202a5021a285c7b3422789cb429982de692474667219a514ac0648064d045b90d180d36086985929020235180dd080e61aec0482457b12ed840b210c10c92864a0ca90af60b3d0b3f5017a295840661f56102d0a660b79a24f8111e4d72167e925f09238561031e642863bde0c36421aa357d24328d4f0627037583b08863216770400482b010d53ff88d5b4358246ec11fe0d46035481a880d540d7606bf01bc80df206f608ef924e87ff83f390ac405951004214848c5c15243f081ffc44d707ffd1a8c06ac06ad8216c433c3ffc1aec1fa709050549021aa4a611ab692ed46a301b700dbc054802b90aba844d848287ff81550157e1f5007f381cc93fc48a37080921be91bec86a40353035dc0d4a724e35827f5612cc84b2449b902a837ca37d91a8c06a6036081a948a8429191a8c369e0afc1d8a3f3a85943fa105a042dc02dbc31a47e983f087f3236846fd636846ed2186c8fff0fd081d893e9e0f1a4fd404c351a8c06ac06ad81b041b4e06e8052322ce918ce0c3647ff8120910cc8d77435e269b80d4806a604afa1b840df406da0373031590f6c84a4030704744cfcc3ffc113c1eda1ffe051a088c27d3c0ec49f9e46a303598c02435d8c5fc3ffc3f26851a088c27d3c0ec4980446b321650112c4c3a0b280fff0fc127e103f0a86a6035281ad01b0c180403b127d3c1e3491500f6d1f3c186d0fff050b87b682d0230d91ffe1f65447f8143818ac86f9437d237d91a8c06a4035301ab01ab60d66036081b940dc40ddb0c0201d893e9e0f1a44b3212c93c601915449b05b287ff87d611a8c06ac06ad835980d820da70523260100ec49f4f0fa90f1a8351035d8c504326d2586864e060b91cf8d3789668d64096686471f05845da211813bc17180ed0233dd0cf88cfb433f219200c940c9a032701970198c0681065b019a83e36233e0daa06ea05232319c59d410010b408b5602de010450bec8947020e017c50a1c120a080085a0461b21658090210654523231980bec85c90dd085f18324a19310c940c9a03448343cc7441ba122a81baa090808af422c221e810f6047404730205908327c32167e96f30ac2026983be2205a111e205a167e895b44ad2269c09328a5602da0aa7845da18693da68b060583816100e5c8566026d07b640ebc84f00f6c233dd0cf88cfb433f219200c940c9a03270323c1a0c0681065b019a829d0043548dd81e253dbe0816452b81541104c041202572145422c414c40ab0882f04170256d0a2a22be238a48863b821da24b8c2211823301e2611768b3f4ec58767c3bf81e6f072326f0c3bd211180392a7a583b821da24647a1925192c8c9b4b8c24b0d0c90064a064b81938107c06580331019b0195e0cbb066b81a40119e8484039421120142e0456421e021ec08e808e704730393d377a8a5602d52126039d2860a0c7b8190837b6872645ff012680a0409cf45232366d0d481b5211768cf7433e233ed0c90064a064d0323c0cb80cd6066303368196c14e80467a12100e508458450b821e810f604740473823981c9e9bbd452b0126031ee07264281029191b4e86d546a301a980d4406ec06c3126a8f26233dd0cfc864803270323c0cd4059402bf0225837128d66435a235180d4c06f9036a81ba816748728450b8794109a21114426b026bc31d80e4e4393212b90924473a186c9d4c452321838a28410010b409e28088c01c950b2808960dc4a35991ad48d4606a781a880dc006e4037601bc81b0e10e70259225993c6005b242de0104539c08947041d1c8c82d022e580b9467e60b28057e044b0117122de167a080088bb459fa12a4256012ba040b2323d192c8c9b4961a1920192e064e0304819b019760cd703480233d0e508a17022506e251acc9d4c46a301358135e0d7e036701b800dc8072644eba27fc085418f74493016a916fc04a8441d01650cfcc159809b4119809108771d3bd2059403ac2285c113c1dc21d7704ae424a85aa861b2152414340435435726ffc6afc22ed378608460b8c0768119ee867c467da19f90c90064a064d01938195c065c066301a04196c066a0467a1210115e84584224221e810f60474047301064154e895b44ad22958134e12660b280f06450b822780f108af6272d0a5702108a86845da2cfd0c349da24647a1925192c92c3432401928192e06620336034f80d300cbb066b834ec0c1888cf43132168413fe042a02c48190818be98f7430004988a7404abc40b44ac0cce4277c09e011180ecba1598237211981d5d105526b107284392a391908941b8946b3235a91a8c0d4f035101bb01b0e49aa0bc01d78428d028680a1c0a170394216810acc043546ada1ac11a8c06a9037901bd80bf08bee42e285f18e1b0758d09a21114426b026bc13be1d42072721c9939e21d67072326e251acc8d4606bb13248423074392e301c34239d0b3f430d274cc0e4a89df0e7887508257c860903942753037121d2b472321788134e08460e8725c6019ee9c3403240702ce75c35990d688d460353035d81b2e06ce036a813a922ec26de167e861a42f0831680c840616434ca34d90c900c9a06478346c19f618ec0ac285aa8e7aa25b839fe1d2b427801ca11c8c844a3713061a4e7886e241c8c9d1d462d019080c2c8d364d02232680a62083e067d8542859fa18691ffe1d0e467ba19f119f686480325032680d380694069b018993a002f1e3a168531041f0542859fa18693408199c464b25c61192e0421069d873a50c4c8b67275b0d6646b5235181a9e06ec06c38439c12cc84b2449b19298e372726d39b21cf0444f0728839422518e56c33dd0c900d1b034e05bc82d542cfd0c3488164d06066e1192c85aa464b81828cecc35990d688d46035301bb01bd410e70bed040045f382f7c39661cc508230c3644a3012c90d828d8646a301a981b2e06ce037c81b5409d08c5645232281c4dbc30d90d448d474352a35180d4806a606d381ba01aee0df605232315918ce1324424002ce915ec396e128e04b24360a35180d8806c925b704004e53810451a8e84d0435206ca826821b250d948d9646a301a900d4c06c106a3837681aae112822a11c924873a37690ddc86a40354835dc0d501c7008011c8746a31c7382d0230d918ee0b8f0be305a04e44017c5171e67e637ee30da0b4086c103680369c1bce09664259229190bec85c9039421001186c902a4252024dc08228a0e46a3a3138868c10010d440d7602ca062742414100138a01c5f46a301a881aec06ec0873817e11bd486a606c3012c90822841c26490c3642a4837380dd00de705f7217e121ce8ba606ed21a901bcc05f1462701658de2471291a8c0de702fc2439d0b28710e080086a2036201b24096a1ba1133712231bcf0c3643762376d1a8c06a606d381ba01bce0df6052322ced17dc8c6729c90566026d1c3082008124833389250095d0c364e0ea10d51ab68d5f4358235181a9e06a9037c81b581bac06f6052322fb917be0c5646338165059dc57c5380210550379030d9086a8d5f43582353c0d520dd6037b02fb90be28c7b06270167915ec48661a36869043240193819ee0c9b040b24ac00a621b701d5d05a042e29aed83520353c1b9e06d606eb0291916769b860b3d0c7733f30c060c2d0fff37e71a0c0b5507fc03fca6dc90ac8061002d026f951a8c06a2035501bb00b6485c605c71b8882d021b041bbc095f45c705d982829915861b2315920ca31fe379e6cea0c348616434ca1a690c90064a034e034fc18be189a0c84499a1fbe856636f105a0461b217780ff08566064704158d7cc30d90a920c66179f0bea37491b7a0b3d0a5f088486afd0a848c17096194e8887d22a9d0a6218030d010b3f42d5212611a3686480cc505a04db1214f0370e9b964376235180d820dde04afa2e38dd446e84200418400bb2856603fc19828433210013740894708230549025b0216d186c89874281014140a3007ac4ccb0c5682d023ffc35e8856603fe016c90b8c0b8e04afa1b051a8c06a203551b8882bf045c8ced04008dc11b8586339b79882b1af48a7404abccce41681186c8fff082b06dc90bbc07fc46471af9859da2bd858dc3ffc0fe89af1464701bb1253a6d620b409b66362114e80a8504d2132f0abf0298034180d180d26055b21711182e16460b408b8e04afa42f86c346d3d36a41b55082b1b5d85ff861682d023ffc0b6490e702ea0fbf861b216140b0c2cee1ffe07fc42ec0fbe87ff815980ac83efe1ffe07f942ec0fbb845da18690cb8069c03500233d0c4c860a058f817a4d9cc1681186c849004af06c290bbc1b1745f504158873c190463b419b00d3204be428a061583328337c0942265e1176861a4583016100e92075e42a921a01363c1a061176861a427c813e80e7c079143aca25ed0cd88cda432401928191e067c33390680034501628553c10010b409b0f46a301a880d5406ec33b910560b65054906ad81bc010cc84c1179d040042d023ffc35d88d46035101aa80dd806f9080906bd108229af903fe016c90b8c6762113e1eda0b408c364873a1598177c6bb61ffe07f8087387f987ff83f9821ce1fd20b28167a20be2fba1ffe06ac06ad835981af606c106d3836bc1b8c06e806ef0379c1bdc0dfa0d6ca1ff10ff08c8e02b3109787ff869b108d808da023406b1c358c07f94873a376d0d4c0df6080906b21142e3daa08b8921408b51a6f148d049a322b1a9c4d5f269b8086c856607ff82bd87ed46568cff4168135521ab246fb21a981bb605b242e306acc148c8b37086b08ff35030c364809029190a1c0c56421aa2cd80c688af60c1105a0461b21918174e0c2e0523216c90a1c0ddb421aa1a98166c0df6349105a0461b23ffc34de1a7a05232143811fe0481021aa2ce90acc05640d44a2e9c0b648ddb4353037d8d41c1681186c8fff02eca171835020c56458b0fda820021be91bec86a40353035580d4a47ba08009012437d237d90d4806a606ab01a941bb604114c4f112884332152412fe216e1ffe19d503ff038e80ea0077c03e303e381f5c0fe703fa03fdc0ff299e64239069501f7e9a49457783ffc0af407624cdc8fda822088ba82d0215900ba8043642d9211e01bb686a606fb0404815f42cfa0a78691e0c68315a0b408fff03080176516fc05c502e3068e109dc04f003d721ed90ec48441044d045a87ff868cc0ec4857e0ccb88ba82a48296c345e8abe086b040047ff81524343a84160cf8010451f9c8d474352a15880d4806a606df036ec0a900b260ab906060c690b3f4d02068300b548a56043323ffc11d60857023c01e691fb49a0e45ff02bd82b6418590c84681a1a36869043240193819ee0c9b3339061a489d13ae834ca34d90c900c9a0647833eccce42cfd2212121f4cce22958850415d915dc8af6159f101242cd02cdc0df486a4037285768298820f80a848cf7467da19201934065c065b052c8847410010b408471435b235b90d4806a606ab01a941bb605b242e306760208c34ec313420ed113e0fff0f6d0c364873a37691bb686ee435201a980d5206ca06cf036981adc06c506fb01aa0202414020cdf011c50b0a058607efa159859dc23583376885710cd04b50cdb0866822108ba896184ab8cce41001186c88ef023c0104512768a464cd382fb9334c8566063d031590c6886061fad0be7086b0bee42b302678186c94b5062b228790c6889c6044f89d6840b253a0b7fc215c262c379d32a637aa11d6219a137419814873a1bb11bb48ddb4377235180d4806a603548356c0da00da706bb835b80d500a464ca5a62c4433440a87b5465bd32e20f6a48ab065e4148c8da748aa06d5820026544096484a40208a1a891a8c06d03297093602f2994982d0264d132aa0a464cb122f680b6486ec46a30356c0d82096644bf88668cac825991b0c86a606af037a80bec84c210cd0a5f22cd19374260035181bce17da1b4e86d546a3193a864d0cb68361236190d4806a6036883578141c88ef10cd09664360a1b091b0c8d46035201a980d4406c406c7837a80bec8bdf025b062f826241a981b0c1929096504c002fb264a493ac648c12cc84b24c97a3518c94c35ec49dc1a906ed416810a92643e1ab40d5e322b040042d021a880dd80411425305b282d0215240d8286c246c3235180d4806a6037601bc41bd464220a04049a0c898a4682a48216c43341b550d4c0d8612cd0515097d06a24354235180d5206f006f381bb8179e05b245ed05f6868da34790d208648064b819380cd80cf7066b8326c14fe8531040b210a4097c897b426904b4820e041184d3824982574346d31d686480cb107ac44ed98e3821110a68b26a121010f61162159c2b7e1174845c422106098238c5fd83d645bc43d6416810a9206dc036f01bb00a90055c429c85b2852325ca4c4e421585534323d192c8c9b43240325c0c9c0691069d81a40bc2c5c6040b41a986b7430d90a1c0c7e0238a4e402cf4369d1b5c8d460354841941bae167a157e29ba112c120a1ad60d7631630d6b037f05fe8238c325c64b43ffc191e0d06034a820590bd80531156d0400442b811c508228598022704828c46a628510ae62920d9006d50262a6288523415e830c23afe143612da31325fe2313c120a1a8c1bb20800844e08230ddb037c0436c30c462551a8c0d6b06bb189486b318918238a1438112c5fde25f411720d4c0d6e25ef18260801057a075fa3f5930ce18740c4323518c23430d91ad606c4037c811c518ac889602828179808b88d67435a21a900d4c06be06c781b54304a291a186c885702820110811748d6646b3a35180d4806f9035d011e91634315a0b408b5602f28617510ae61861acc22ea2454219a1b1e86a406b388ba82d0230d9307685ba0c23235181ad606c4037c811c518ac88960282811711ace86b4435201a981b1e06d504c3a2919143412da186c8d6606d3861010a0a6026231a1bf2148c845c447f81130231411c630708d4606b31813861b235ac0de406f90238a31592df28896028282b1808b886b4435301b541bd40a46484c85f6822208ba82248411850d012d81274261e167e89fb04d3812442d7e93884979a19a908520a9e0327060080cfc05aa4298103782002602c08e28d6e435301a94290a13a108b908960a42845c862b21bf10d5206b80238a225822e44bd040b4346d0d2086480327033dc193610374298881682cc0c7f86a306c982bd0ebf82cc04828b7883afd09101703455f02b180aca07e447dda5c242d7e0f2f4b8c05b3519ee867c467da19200c940c9a032e019c41a36069c03500327c0ce80692069b05da42f1007a04bcfa213c290a17c146a305f0d08008a370809217d00df48df6435201a980d9406a507b521341129c10462f7c97a92f7704004351035acbd44369c148c8a161ed50400461b214600a0a097e062b21be91bec86a4035301b280d4a099b4208a1278082c095a449388168bc6861a8238a104511ec0416080aa2059124e0a57043f04158bc481869186c9783428c014142e148d46036481be418ac863505ef813410c4c849e04ada1458bc5418d40c4c8642030006168b85978584d3012b9124e473a0dd806f92e51177f46c7a1a900d5c219a098c8490025722569134c0a26024f01e812e148d4606b581b240dd80471447b02868202a84d04ad485440102c887e299908bb42390215c0a0808cf459fa1869186c970d0ba285d110bd00be60ad4816a92b0807a045ef821991ab686ae46a301a900df20d8f062b2131918ae04900313212b912b48b1f028501458170c31da2e161bb22e8086f6435481ac043345c302e5005f647b5227982e5c8d460362021990d5c8d5f43520353c1b1e06d60262a2919142c12da0b408d7b06c7013190b7424ea0d4c1b56167e85a0430d230d90bc005e502f3016c918ac8b7e031a816a90c4c8494052b018085b742cfd191e8c9b43240193819ee069005432150914ac05300b551012437ca35181ab6219a199c866a432401938191e067e2d9b16fc4a55215f07eb4216c21a4295c54341bf10d521ae220aa5be6178c05090c4d0d6b037c84ffd2024051904f3132c84d311c683050626859fa585c2d7a84fe043d8121008b08658432ca32d90c90064a064d0323c0ce20d1b033a019a419f616bf0797a5b342d9095ef040b210582d8015a902d522df82b0807a042f8058dc0fc894fc1f770abe0563015940fc8937d1f7716c60af78816859fa10582d80168302d521250a66446f82004269c092212ba08008b3f4a83055b82bc60f2f4b26859442cf08416020085abc0b5491be2d070b3f430d23ffc092804ae44ad214540a200a26041781064106c08af432c219650cb48cb6432401928192e0c9a032e019800ce2069c0653019d00d020d160342833ec202a88fe44db02158137e8b6705b5018080a82062642c502c7c0ac02a9e080085a045bf016c90bca122302002379c17dc901248988df6859fa16812cbe05aa45bf057bc102c8c96464b832ec202a88f60238a35ad1adc86b846a301a980d520de706ed81bf00b64901202f28bee824a012b90a2c0a260300818590d32869a432401928191e0674040b210f827142cfd2c9405aa4b1f95a9845da34792b90577616fc15840af781e810be007e44b15210582c8015aa1f77163743762376d1a8c06a606ad835b808e28485086b040042d0216c9207405e50208a1a890d4a8d4603530379c1bec10120bf1159d040b23eed192c8c97065d8405511ec047146b5a35b90d708d46035301aa41bce0ddb037e040e8adac2cfd0b4084720487054181e5e88570ab70559d2ac215b407dda40e82ba015dd0af1856a40b548b7e02d9217942bde08164647a32590c900c97032c01a64197610154483811612be286400af802569170c185620be17e209bc185a124e043e025721454144c0458432c219650c90064a0338819d0a66433390cd294cb432403268087c536a1a368d1e434821920192e064e032c032ec19361015440b2241c087c116211768b3f42008532c2b5215c502d5234792a728c970483925282d022df80940158402d9225690f4085e50248053c11b1c8d8f46a301a900df206f4080914e68ad121004299615a90a880256d134c07a042f801f91157e55660b408b66024a016c9095c85ee04d307a082d0255c82b3a05b245b315828ac621920191e065c040b24055087c14e1448382afc08b087e4465b217c0193407a0433495848667033dc2b0807a042f801f91157e05300a8509a6049f895b859fa54650b548abf068da1a410fc886480327017c0199c0c9b03d022059134c0927095d0b7e05ed85465157e1f92157c0ac602b281f911f7695590a70955e8ab2240492ac01be62ac215560aa90bef8376235181ab610d22a32881642980323d20e8150a25608cf74a800cfb881d03eed2a9e0bee437b21aa40d6010d2167e85a042f002dbc0b648b7e02e30548d080214cb0a98a14540a2c153902d52180409280a56030b22db90d34864a0d250d1b468f21920192e0658065d822bd088c4056167e94fb44ada1250083205aa468da34790c900c97032c032ec115e8907202b1519455f81f910a92043446ada35180db806de02a40abb859fa5384102c8c8f464da19200c9c0cf70348137a859fa1280127c05aa43d02346d0be0064803f2233dca7e4269c092214ef4257233390cd28648064d01970196c52ce157e4ac2095c8b3f46672333d0c90064a068d81a480b548601052b0b6e828204c684fd8269c0922535a0b4085f84258a16f049dc20f80842205a186c92ea05ef8c56886185a084f711bf821f0295c150c8cf7467da19201934065c065b04055120e1162095c8cce4667a19200c940c8f0338819d0102c843e04db09be8667219a50c900c9a064781970196c52d20c3489fb04d381244095c8cce4667a19200c940671034e019d0136c0626430009bf82860f6a840b24055088c0907115f05a045f7a2fb918fe8b6f060d85b2882a235180d4414a542210fd6820021045086a8d5e435301ad0089822da0c348c3644fd014180a080c564797a18d4134e0491025723339199e8648032501a700cac0cda033a018990c000bc60271212f9082421fe13cc3daa27f030da08008c3642a48513d0872043a043b011b811bc0e9f0234839ed283889e604dd022dd27fa8d6646b3a1ad109520d46035201a980d8806ce037c835680d7c0d8f06af01b540dd40dea02cf22cf928a88518063f0285818ac84b6021a218c810b6898749b0093a861b213a9148c863c06338c568200230d9286a143b0a1ca27d813ee07b044f3029191b4e86d546a301a980d4406b4022e2225c208c279813de4dde186c8585273b13ac0a0ea146413cc4cc6186c854904f504ca40b3c8b3e42c30508908d40c4f0a0121b510daa86a403530373c0d680b1b444308ba8a0ea4ca4167c847808911183883513ff8200230d90872043a043b011b811bc0e9f073d227a8116e8d6646b3a1ad11a8c06a4035301be41b3606ea02cf22cf927b48c364633818c4272c30d913ec09f7148d1258091084718200210e40e7484f608be88ba86b321ad11a8c06a6037c81ba81bd410850b3d12231b4f05a046d7837181bce0dee09f404edc56bc16810a9210c514b705a042a482cf90dd286a4036c0371c15ac856a45bd0a5b89da061a85938c5689d601cc427828b2709e9a2c5c72dc30d9167c86e84374a37591a8c06a406a781bb00df20d5a035d037ec1bd60c56472da1108276c11ea0800859e437421ba91a8c06a6035101ad01cb6844227451362181f054909c7885a8667219a50c900c9a034e034d80c4c86410c2d132902cf22cf90b180b17082f8424d212e0d4606b59073845b21130208c3ffc27361cca162e1329167d05801fb5057e099483ffc167c8b171fb5059e4374235181ad60d7602410471884506e882d0217980c688bee42fc216e00b8a16ca13f609a70248812b9199c8ccf43240192819ac0cda025a0977854324ac014ae205a150c8a560b55059408e30c3647ff84cc509f807c243e283e390f940c4f031401ca90afc4da2237c40ea0a8c90b51abd1356421aa356d1a8c06a20226135785bb016e02fc416810bca05f842dd0987841ba4bd866741ba11a8c06a202088400820021524086a8d5b4357235791abe86b046a301a900d4c0d4f035481a880d540d7e036481b900dd806f206f78373c0d680dd6037b022d9167c9044058da15a0082292e644cda267d0bdc083a060f8aeb87ff84cb10ff88731482f90978991a3fd9264e399e2040375a202c347a0afc12fb083512d882ca0482897e04c5472fc1200238c30d91adc86b8435301aa41bb606fc081d041a42fc436dc20744b1e2616057e0986011c50b28059e4374235181aec120a260e30da08b20c36444b011c51ad686b846a301aa40dd006fc02cf22cf9164e0c56458b0e5b897d12dc897692c5820022258089842e6112c11c60c90194614ce16aa0c90323e199c8ccf43240192819ac0cda213b048021e508cf49288cce82d022fbd0bf085ee21bb05a0497002fbd0be285c902e4083b82d02474c10768a7623ab12da1ed504b51337057e096b011c50b284a5e186c8d6b435c235180d5206b106b301ba00df808b642cf22cf9164e0444458b0c5682a3214e0208c41a8238c192864fc323d24d24ae20b4091d109408a77895704ac025700816452b8108854341869191e8c9643240325c0d320d3b254f06410c4d083f02988542830d233dd19f68648064d01a701a6c06264320861583530ddb85f7a17e10bcc05e5062b22f682d94415881d43518374410010b3c92230dd10b1620cb0595021aa12091ab68d461aed0c36482f84195086a85f843190357d21de2cfa0dd286ea46eb21a900d4c0d4f036c036dc1bd610c8151d05c817df064122ff0c3644fb027dc0f94072a43c2213d8148c8da748c386d586f5241d4259428b830ac439c927435ad1adc8d46035301b040d4a0ddb087391508324019080d3218560d32185a0d328d36432403268191e0cfb24b30cce4335219200c9c0c8f033f0491c40b413d88e2c15f8777c15f815fc3eee0c90346e192e0cbb119f06480cb9066a4327067e82d0230d90bf08bef45ed82f7886f448c0667c20fc14cc1506191e8c9643240325c0d320d3b21b3057e245906480d3305a0461b2439c0bf08bef45ed816c90bc805bc062b225990df28d460d83064a19b510e7025924540894c10d472fc10d51abc92254353011300d68117208008d5b46a301a88208c11a0112c4876157e0a5f14fd0fff090d0467c3fcc467c90b415240d5c91a41abf07f8082a921382be0444835101aa81aec0d7e037601bc80df21012021aa1ab91abc8d5f435821a900d4c0d4f035481ac80d6806d6037b0116908b891e802fc22fbd23da040042d0230d90904850e062b217900b6485c902e4020ec208c30d909020c7b05232319862b430d90af811e042cc0120418ac8a46450384448200210450b408482450b81438143411d3041da14e80b8c05b242f8917382d022e384a7c16810b8c29de0d2016aa19ee867e432401938191e066a040b220fc127c256e1ffe119e4234046e40ff007f948dd84358377210450d521aa21ab6918023130c3642a48467d11fe0480021aa356d0d5c8d5f46a301a901a9e06f906e781b581bac1012059da1679148c8c67215b06a406a78373c1bac0b1b1677057e22fd0fff08c084048232e07f803fca462421ac41a808e2843546af2357d0d4c0d4f035a037580afc460e0d5206b808e31181202510b808010d5b46af235180d4c06ec06c31172845d223b859f4415437cc42688094190831341171217c1ad20b408bef455da2fb916de05c60bb50a4642412281c832c2dbc5f74439c0964903612cd10cf0dd50b3f42780223c22468c1702d521a392166347e09e0083e08848542859fa19250c988c9b4325032680c9c0689068781a40159c05aa460b856e86ada35791a8c06a6035103618080084b242520411843d0458841f0223c457c2cfd22120541441f01084102c8c8f464b2326d0c900c97032701a641a76069021c90c971a3d0b3f434e234ed0c900c970348834780b5485e216dd06a6035284118200223ac0822845a4351235186b34251c50f4168112be883b42dd017182d94447c2b8410d90d6886a61abd0b3f4344a44450c9405ce02e601a382d543ffc222884d8026d0f1a87ff81cc909b21c960d1086894324019280d320d3a086ca190830ac2cfd0c348cf7467da192019340d1b034e034d821b2861c21c70614464d0d368325069a830085aa8553a29f90d02864a0cf90581085f8544837424228238c10d50b3c8d5f46a78dd682cf21ba91bac86a606a781ad01abe42ee0b408ba605d705b2886ca19080c2a8616460b82ffc2d5431590bc816ca0c7c291a2194168217ac189a167e861a4869818990bf40bf60c290641060b06158352037982f8c1a9835a417300b9c16aa0c600b76179f05d502e885b282d0215240a5c8b7702dc85f885472151916ee05c80b650db743530357821ac23ac85a422e911d610da08e2841146b721a98352c1a986dbc11e02b54192819340689068782b3856f419203364160058dc1bb11bb68d46035301ba021122cee107e205a0d48371e17dc8bef45b78bcf840b216a91936864e0d2104b412ed0c364828909386a306f9850d05f18250081682d0230d90bbc0bbe17dd054906ad83738086c8478163708bb47ff81f181fce233e1a8c35ae186c8d6e06fb104282c60c56859f217e117de8632063d8c56867ba19f10c90064a068301a04155e8a9f42f41060863f0a468493097783530d8683240cf7861b21650164e047142c6011e018ac8436481106f9882a8d6b83190c56864d8816840b2193864dc30d91ad606f90238a165862b417805f741bd90d5206b0086b08bb473f83a58467c22ed0e52072e119f06ec46a30356c21ac29580a6041361a8c06f918ad0ab642a50ab7845da2cfd208e08cf43f803fa82d542cfd1f0c0f8f0b55057e0593059e862b21630238c22ed0fb80f77119f08bb47bd03f18467c16810bac05d20b650abf0a810400435101bb0082285a04253010d50b6486b042de01aa40dec17e2080085a0425201294082285b2435421aa4377435186adc1b591a9e0d5f086b08bb47ff81f181f5c0fe7040b2233d192c8c97197708bb43e083f78467c30d91ffe100803fc01fe51fec07c207ef832180c88315a186c8fff064381914191c0ffe07c701fd00ff8315a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18397 22492 == neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18397 22492 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.upC 0 0 [16, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.upC 4 1 [0, 12, 20] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.upC 7 1 [5, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [10, 12, 0] (by decide)), ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 14] (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩, ⟨(m.upC 12 0 [4, 44] (by decide)), ⟨(m.upC 12 0 [28, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 4] (by decide))⟩⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩, ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 6, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.upC 18 1 [22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 17, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 30] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [24, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), ⟨(m.sepC 27 (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [30, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.upC 34 1 [42, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 0 [36, 34, 54] (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 10] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 47, 11] (by decide)), ⟨(m.upC 43 1 [42, 35, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩, ⟨(m.sepC 46 (by decide)), ⟨(m.upC 46 0 [42, 38, 62] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩, ⟨(m.upC 47 1 [46, 39, 63] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 35] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), ⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 25] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 41, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩, ⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩, ⟨(m.upC 59 0 [57, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 52] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 46] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩, ⟨(m.bitC 18 0 4 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 3 (by decide))⟩⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 23 0 0 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 2 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 29 0 0 (by decide))⟩⟩, ⟨(m.bitC 31 0 0 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 34 0 1 (by decide)), ⟨(m.bitC 34 0 4 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩, ⟨(m.bitC 40 0 0 (by decide)), ⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 0 0 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 4 (by decide)), ⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 2 1 0 (by decide)), ⟨(m.bitC 2 1 1 (by decide)), (m.bitC 2 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩, ⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩, ⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 18 1 2 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 2 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 2 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩, ⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩, ⟨(m.bitC 42 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 1 22 0 (by decide)), (m.pairC 4 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 26 0 (by decide)), ⟨(m.pairC 4 1 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩, ⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩, ⟨(m.pairC 4 1 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 1 26 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩, ⟨(m.pairC 8 0 56 0 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 44 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 41 0 (by decide)), ⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩, ⟨(m.pairC 22 0 52 1 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩, ⟨(m.pairC 25 0 41 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 25 0 55 0 (by decide)), ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩, ⟨(m.pairC 32 1 52 1 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 44 1 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 52 1 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = false) (b68 : f 68 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 54, 65, 77, 84, 96, 121, 132, 136, 142, 155, 193, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| pos 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : assign p 42 = false := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : assign p 68 = false := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b8 b27 b32 b38 b42 b48 b60 b66 b68 b71 b77 b96 b107

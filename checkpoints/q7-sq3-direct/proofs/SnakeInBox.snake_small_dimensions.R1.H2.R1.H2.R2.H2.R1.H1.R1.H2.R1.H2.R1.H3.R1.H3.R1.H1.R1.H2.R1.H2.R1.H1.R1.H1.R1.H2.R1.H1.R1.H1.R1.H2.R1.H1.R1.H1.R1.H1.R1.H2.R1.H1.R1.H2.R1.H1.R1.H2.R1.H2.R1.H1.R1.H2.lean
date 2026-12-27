import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))))) (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))))) (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 83022725570691) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 118480929112868742923075716)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))) (.fork (.fork (leaf 1138699) (leaf 8247209713667)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (leaf 25840603766799))) (.fork (.fork (leaf 43433863553039) (leaf 43433863667727)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 84626873552489231146975240))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 3959676955)) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550643867) (.fork (leaf 10403078283) (leaf 12550627475)))))) (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517)))) (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 122606218076311)) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 125736550106432867944038544) (leaf 1335331))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894275589)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 56628003266567) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127550160255335989672951942) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739076749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408739961713229964))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 130572843752768134553338000))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (leaf 33538661720085)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 134702859460787) (leaf 134702322573461)) (.fork (leaf 134702591025301) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65424633159703)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 132384387839312852956790934))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 132990990575935767857922200) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 8657575993)) (.fork (leaf 8657575985) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1630279) (leaf 56630151028807))) (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768226848834)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (leaf 1646665)) (.fork (leaf 48933703852103) (.fork (leaf 48933703852101) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 110514274869385) (leaf 128106595147913)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 121509793849485) (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 122609439695047)) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (.fork (leaf 131405532717199) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843434513) (leaf 62127843385361))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 114912858284177)))))) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (.fork (leaf 123709085524113) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704470319253)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323896930263274913940) (leaf 135804250415303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804653068499) (leaf 122609976631447)) (.fork (leaf 135804116164759) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 123709622493385) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (leaf 68725718556701))) (.fork (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 123710025212121) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345474265)) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 147498100659037338362216616)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 62129856913489))))) (.fork (.fork (.fork (leaf 70926084202577) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 138005152948451)) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434676543674628493180980)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (.fork (leaf 8389615723) (leaf 8389615675)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980598971) (leaf 17114816699)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 141304224768221) (leaf 139105067245805)) (.fork (leaf 139105067245757) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 141304358985975) (leaf 141304358985967)) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889919) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 154751987681179281534091488)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4227345))) (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (leaf 4227353))) (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4210987))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4260161) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4211023) (.fork (leaf 4227409) (leaf 4292945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 4211027)) (.fork (leaf 4325715) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (leaf 4243813))) (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4358513))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (leaf 4424073)) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4505999) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (leaf 4538781))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424097) (leaf 4489633))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4506023) (.fork (leaf 4407723) (leaf 4440491)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4489649) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4555191) (leaf 4424121))) (.fork (.fork (leaf 4473273) (leaf 4522425)) (.fork (leaf 4424125) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))) (.fork (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4407759) (leaf 4456911))) (.fork (.fork (leaf 4489679) (leaf 4506063)) (.fork (leaf 4538831) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4522455) (.fork (leaf 4538839) (leaf 4424161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4473319) (leaf 4424169)) (.fork (leaf 4473321) (leaf 4424173))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (leaf 4407803))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4522493) (.fork (leaf 4555261) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 4424193) (leaf 9663807499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (leaf 286731))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 14228217940)) (.fork (leaf 1794059) (leaf 1794187))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 9663963152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 9664159760)) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 116557896908816) (.fork (leaf 14698020880) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (.fork (leaf 136349106503696) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 483347)) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (leaf 1990675))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 1794083))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 109962706092076) (leaf 123156845821996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 123157382692916)) (.fork (leaf 109963377180726) (leaf 123157516910646))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (leaf 1990715))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 1794115) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (leaf 1597555))) (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 116561655005256) (leaf 14698479688))))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 15772319828) (leaf 14228021332)))))) (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x8ab684b303b283c781eac07b547b783dda271412158aa48469024501d880f1c079d479f81e8e271412150ca0c52a428e828f80ed40ed703c981eb00f8a07c603e601f351f3e07d32044a15b409e807d6433c8182c0a34453903c0afdfe093514ad0d6286b3435a295690cfa06800341016a40cf806a003470b88d0b10cf0209ea790e89f085a92091812198a408492076f01de080d6860b0efb450e43b083cb80f3c87a003d21144d0ada0f4e433c828d809e8060b874b079943061120d6de804f51dfd44fd22852317889c41fe68a080fef03ee013d08906860b1fed44eb22803136109e9127609e844c1621a8fff860f03ef80ff804f419fa4483a274113d11f7c07fc89af4123227823cb80f49135e89da07f903ee44d7a27523bda270c1f8a2715138918bd13860878076103b201dd11ddc077a027a44c1a26ba3b781e5c0f5e07db01f711f7c07e2027a44a0827a4495827a0fb44899e44d0460f03bbc0f411276899d120e0fe9130e8998860b1e9d33f4226281dd41fec86791bb2028da1bf4182c0efb113a0ee6079c898144ba479b83ed80fe607f52241a1832231512d5081a0f6e03dd093a2241c1941894a8bb6065781de40f4407d403f1912a81facb7641ffd056d02d70faac7efa41267ef744a0420501dd88906860b0ef9449a42ec83cf8893644350ffb37640ffb4494624b112550c1912120818060c8907448c42061120d0a321d9e46c7219f40d26dec28910855203f3219e61d3d121524d2a1c582454483623687e5a218110c488f8846903b083c7888da3d3a88ee878d07b78dd94886a1ef688e48eee079f8de2887f61ffa88d8077403ce83c3d09cb04860a3510ca88be8772079b83edc0fec0f0e6230216a4814e856d07f7219e61f7cdda5fb84121588a4846a046b01e580f4607a6433c8dd906edac45302c8b33882d4ac86a21d91128889ab76407d73f129bc51031587f63ffe090a843e043f01de8609c8ebf42c40162c1dbe84604345a19f40db81d5a19fe877c82d4910d1609c8ebf42c581df10cf30e420a3240cb433cc3b5845f442d8243212480ecb02aa8810867902a0875690db886de433e81a001a7c0cff03641107908d20761078f1da3a209a1ef4573485a9220aa1e980ef80fae07f73f1283ba01e75859c3fd9444c077c220723cfdbc54de290f240796079b81e8c86ea1e6287fc8469079b81e751e7e440003cc216521f6cdd900a330f1287f08761078f43fa851b43b5828c90ed47a74194587e4865d03fc214640b210faa87dcc3ef5bb20feea1c80feea1f6014661f5416380b24fa9a87c643de43c683d5c1ede376521c843c1820403b581ddc43c15bb24390a1eca1e581f1e07e021dac3c1a1e7a16a48196ab9a21db30ed50f24079d479f81e8e09350f190f24079d479f81e8c0f4cb76421db300fa01a50ed40ffc07a6209183eb81fec8fff03be01f94877407bd2045bf1282b681ef4818a85a98197376d21d4215481e5c0f8e07db01f711f7c07e221d4b0ea916aea35a86ea3ebe62561e0e6ec90e961e5e07e0872143a243cf2c4e83ccd0e800fd50e420ca0c39714e38b16447faabca15c10a22c571aadce0b52439403fc43909faf9036c818a8b1e82190a3621c221dc80f660fb703f921fcc0fec0fcf5fb822d787ebe1fb686fc85da03bb01f401fee37e81fdf437447ab81eb80f6a8f7607afa182c163c05ae81bb0594824d413a03fd01dd00f9c07dd03f4212190c16321403f72be748076c1e6218183c3d845a086f11ffa1b8d0dca8dce437201b981b9e06f306ff81c8c0e0a070c039001cf00dfa075515a610724863407c3619881f0586028d8e46c7a1b210cfa0cfe03400347c0d260d3e035881a480dbc04d2480cb0cc80a86c335047fa10b411ee84a0024a211d9b9641215083c092e08e905318483432b429890ca882e0867d036e4241a193a36390cfa0d3e614f4170433e819f00d4606aa02c9086950d40868003598150d0a4c04d482bb04855bd410c594b010146090a87c16180a36390d94b0ad033e81a100d26069c069f01a0c85c684d2480ca88a80a660a1e17cd84c0928821621f54422f8087023ff4371a1b951b9c86e9437201b981b9e06ea0379837fc0e10071c039181ca80e700eaf038281c800dfa075507478ad308392422d216e2dea00a64054344c70bce809a49dec469f214a9f64412190ca287c36115909d484ee42c742a202a3c0a700539024a232f908ec05bd063f8142d3ada893f50cb826fc261c2e7d0ca0c2a30269234fd0d4086a14bdd033f80d000682036a81acc0da20db602a1b080508f042a905e722f3c0bbac2ab032d219880cc8064d45f7062b832821949726c2e7d0ad0064a028b22ff80aba15da098c428f433e8b92d173e8d3f435021a8519fc0680034101b540d6606d106db10805839c847805e788f8028b42e7d0ca08d1f069f01ac41b3e06d4036c040650a86c1ce45e7874b017ae05ea05e7219350c56864a0336014590cb4847802951ded8298814f2132419410db886dd433e833f81a7c0d9f036a01b601b5c04d2480cb07390ba00bd7104ea84f8326c1215173e86506123213188490867d068f834f81b3e06d4036c01b802032c1ce45e7874b017ae05ea05e7219350c94066e028b2196908f0066651f988ff833e0164a113413491a7c97ba033e819f211341215090c8b9f43282194509ca0536029a8196909188cbf024a832f909288649023e817180a2cbeaa4301099e84f70fb107bfc1a590d0406a10269307cc80cc768d1a7c8d3f435021a850cfa0cfe034001a080d460d4f036a835fc0da20db621070dea97d88058c47bfa13505a3c844d022808ce8242a1219173e84c620e722f3c179c864a028b211f409288495029a848c8242a12190a86c1fa4350a1a080d2d07d6090a848642692406583e608ff42374190832821a4d0d2886954697219f419fc0680034201b580daa06d106dbc1d48328234bd0d3086994f11a88d80cfa0cfe0340034f81b3e06d4036c036b819fe06c8026928694839c85d005eb817a80c9aa13e0c57065042eea17e80bf038950c9b054c02a2906791b1c8d8f436421b250d94867d067f01a000d040684034981a701a7c0d57035881b601b5c069906ab01a0c09a4901960d2a95940978040e42168132c11fe84fd04ff8150d41bab9260f828a3703e1ac2b44454418c172704c0a0c281f05146e07c35f568dea06f74418c047fa11b8090a848642990150d125c048c42500dcb024a41215090c8478023d01231092a3ea9092909f7028e2143082e0867d033e034bc0d4606aa036e086951a7e86a0467f01a000d5806e1035985ee882bab06a09a90693069f01ac40db021a54269240650cfc84bd067f017750d2405fa02658193513fe04fe047fa468c47bc12150cf806910697886951a7e86a04350a33f80d000682035601acc0d2c414760a421290091888df047fa10a847bcdfa906241215090c854342930293c149c0f7f4246212800928844b04672114106242e7d0ca2860b2096903110b5240c542f3018c80c660fd7601a3049201e43b580edc077a076fac1390b1005ae648905ae184d403498c340db87af3ed182d73f61a077904010cf20a360e71303708198253e42d482d5c81583ed102c41036c821840d41f948fdc0806e07f21f5407e885cfa19450c240613030a01fe11fbc87ea456702df841beb1900b0b07fe207d903f10fc503e21fff03de090c8492076f406b83f28fb441fec8f4e07f703eb80fcc3f0642d4ade98206812cc0eca0f1e07ab81eb80f6607b547b783dd86eca0f5f42c701ef50cf20a360e71216a4676f00d20cf2cf06173e86514318818c80c6607fa583a0fd78200212190832091f024801e790f4a32160f330a3667eb077c14ed0fb441e9c07fe07f740c49f94bf7096f48a230818028d61fed0b9f4328b02d10bcc0632031983ffd0f16b764190a03f5d409702a6814e856d2057b02a07e52fd861f5c3f0f4258878c8243212480ef101ae512100d27ebe812e813407d803f501f241f9e07b0076f9026d09ea078542589022d7065022dfb0cdbd0811c3051075f8c1481e1c058e20458b83109e8378a028cb6c2827a8162c609c49560b52408743e42dd903eb413d080f6079803f483b7c4096bf0a433c828d858b2320d14e3b2119bb2101d10eec4075445f0162d687cae683c4412156de8406e1f85221f87d603afe090a846a046b3761820021219105c082f021e011000882049103b103b5c0eea8eef077b03bdc103e0413202c301500b5c1dc209e837ac42c41014d6ec81df60ee0c04f80073f3451ec343683bea19e40a344048425881d817ebec67a80800760544a0fd7c0ee2b6fc44f70fb10767c22f8643894ce0efcbf7d613528900f1707f803fd01fc8802c1fa20f9c87d103eabfb385cfa1945802c8c5e0319018cc0cb8077a077b81e8c0f4a0f7603e981f881fee07fa600ca13d4163c401e42a80be992b7c3ffd0a34060b19fa8cb543f841e2d0b2804b1607d058d2008a3b5c0f2634270f9b06506001a2ed8176e0caf03bc83bd80f4407a403ea01fe509e82e464258bf759fffa3bbc0f4034271fdf3fda433c815040a841d5a436e21b790cfa06800349834f819fe06c81ff6a3b580ed807941fd987ce9fefaff8c7fd084b4025a899f83f28ff90090ab7af6f03043c684f046903b083c781e5cde060ee8077503ce81e780f6afe567f5c04f40200212197f748416021e011000882044203b101d941dbc0775428c8ff2008cc3fbb0ec106f3437a21bd50dc806e606e781df50e880e5e03960182c64282e1b0ee33f8b0efb3fb01fda81e740f3c07b57f2d34275a018f4e83c903d5c1f1cfdc20ec234270ee904f1054f02a7c7f4a84090205010f00ee8bf9e0ef904865fcea24781e3c0f2e03cf23d390a34fcaa7f1c3f9843b283d5c5c421ed67f28077503e701f71fba41001090cb4274220811080922c6120ec407921723079d820021219146c3f814220011080eeab19603b8acff18c34fdc00f9cdaa20f9a85940f03059403b003bfc0f060ebf03bf01e280f10fdc27d561e2a7ee236a8433c8ff6828d0ff69fb0a3f3d7ed80b1e684705911f8ba39fd0dc806e311ff83c390a3225105bd88cff47f74fd757ebc1f260c16c8526ed63eba6f14058e1f9a814647ea288be1faaa49a5b61494a11b9e0dde125a376883c2a12c47e6c926902002fce07e24b21407e72dddd151e067a080321d4d0ea886e4037301bcc0e0a0b7e08ae2dc017d52845a0218a8ec84f70fb107bf449a5bd6c1465f95c12156f502bd052c0034fd0d428cfe034101ab1a0fcfc490c16ccde08008f8f07db81f75082404151f8d81e11449204b115ca2373c0e58074a59fb08be02c70b065582afc4e090c865145af816c19f1c15412b7c3ffc0fcc07fe7e0d0fff03f301ff80fd885ae7dfd07ec583e01e310c18ae1a7dfc84b103c6213d47dfe07ec42c5b6ef82b6beab9f7ca15b409e83096028cbed283f6213d06f143ef41bb5078c845f0fb5524d22e0c428c8fb5c0b5407f15f6f2162015bc056e1b7d8811870008dcf039e8de8d13dc07c055dc0b465b74c95100b2036fb10230e0011b9e073d6f4705aa08ce07f189348b8310a32be6270ba1e320ecc07b643dc81ef07d9287be5bb2016b83d841639f63c19f506341ef96ec834030f612a454eac0b464577035e1469f234fd3ab40621033e833f80c5686a306c701a98185c0c2f1b6caade4260c7c2a0b1630ae585b304e834ca891d11b41465c2f411f585c41714a5cc22f8580cfa920fd0b7641fed04864328a3fd90cf2060b19fa8da9d0fdc8ace02ae8f6dd151e054b02a702a7c0aa03e2c4246816f074fa850c1f34a19c00c943dbc4667833387d0686e406f701cb80e703ba270e3040045cfa1b8c0e320e3f03a202f397cdc843102190144d09f484761dd121ce51cec86e6037501cac1c7c1d5c0aed0400420d28f256c608dcf0e03040045cfa19410ca2be3e1f2721b900dc60e3f03a20acd80834b630438021c050dcc0dcf039588f250aec863505ef03338179cbdbc42fb0335df07c10010ca28dee039701ce075228431159b21c890dd40e7e1abb0f6f1199e0cce1dfdb871820021945197e3dbc4338819c87c6086e41d48a10c0566c8b0f4390a373c39a41bc01c7e0732159b390a9d3ea1001090c8b9f4328a18987be286e4037681ca80e700749075f015d97bf03be7159b010e508443e0d45ef0333875be060d467ba2ff80ce40516423ebe038c168888832d412190ca286261dfd82cf916ee0cf74338819c87bfc0494437e21b980de20733721534b6423e81cf10a2a86e6038d04fa8328a19c00c943dbc4667819a0199cf76208008485424321b8c1bee0704073b81d4c092884a002e2811f4095a8430020d220d86f6a2bb8168c84979450c3608424621a000a50f5ee08008b9f43130377c1bdc0712038e01ca80e5c073803a48e1c50aec8afe42ce2b23c77d4860d42f801680113e84301bd9af6f50dcc0e1f027284d6839e38988328a189819ee8cbe4e718ebe820021219173e865143130e83079cc86421e8d8e9f50c92064a1eb3214940a90054902a20f5dd0dc80dee038901ca80e5c073803a4815d90c1a8bde02f70f5e4197c875443aaa1d591d5c86e606e781ba00dd4070506e701c441bfc049442e2811f4095a8430022e8106909ac083602108498457702d19092f28a181efe86800eac03539b6cc14b816eee1c6080084864328a37dc0e08070b038c838fc0ea60494465f2171408fa052e0256a13e80860d5d60800848645cfa19457a1c3d50437201b8c1bee070403a201d4c09288bce465f217140a70047d05bb818f8095a91e2167d04004242a1219173e8651431301c480e5407490757815d90c1a8bde02f8017b869541ceb065f21d510eaa8756475721b981b9e06e8037501c141b9c071106ff01251094005c5023e812b50860045d020d21358106c04211bda8aee05a32125e51430491c0918868007bfa35380dbc05286db3049502de0f3c474fa8b9f4328a19240c943d075e870ee890c800c7f3ae30738439d21b901b9e074403a981d65a5742e7d0c4c07c152878f3e10dc80dee039501cb80e70074902bb2183517bc05ee70e30b9f4328a1d100ea60bce465f218f9e17c19410a5a0a5e03e0a3dfd4a1e2cf5025d0196920328c6f24813ba11e1301f054a1e34a91be48be580f86ba8e1e56a14940a90054902a1af355092a053520e504865df38f1d8566c3bed020021219173e8651437681c480e4c072a039c010e50aec8421021102cf916ee05305e5a2373c0e1a0e36039e8e33909f434b605ff0d0b90928b43d39cd07101008a1710687a0676426b04985d6fc1001090c8b9f5e218ef9c78ec3c9046e781bf40e0c049442e28d2d908fa0e77439e21cf9095a86e4037301ba00860045d039501c680e1c0576427d076c851741001090c8651437c01cb00e74073d02bb2d2d809288df746ff21b900dd40712039703ab878f40cbe45bb82cf9084423be19ae05c4033b2f1bdd6fc12190eb8875d43730373c0df8073d70030400424322e7d0be005ee1e2ca373c0dfa070603ae812510cecb4b6423e81cf1095a86e60218016100dca041a4210857d8200212191b9c073d1a5b0d5d909288431037e21bf9083486e60374010840eb807111a1e819d909ac2bb802718ef207bfc19410ca2849502de041c9785e3b26420021d4d0ea88755437201b981b9e3a914390038d808620432027d0a2e8328232fc6972865a43982b3d40dd00f7f43ad123882432ef0c78283c155d3ea14e074f28cbf05bb8aee0780406505b88033591efe86150eac129a9dfdba7d8292815100a583be047bfa25dc20328d3e469fa1a810cfa0cfe0340036380db806a6035981b45b6cc3abd0eb286e406e7837dc0e743ba209290a371df8aee890e708e76437201ba80dc60e3f071f30c182432ef9c566c3bea4372037dc1ceee0060dda071c16478439824321c810e4486e6037501bf01cfce006090c86514297014b00a5a0cbe47bfa335c0b8822901de4019d90eb8875d43af21b981b9e06e8037e037d80e7a0735024a2d2d9d1f419410c38062b46178756032d41219173e875343aa21d551d5c86e403730373c0dd4071c039501ce00df40733039e037381c6c0dfe02bb2ee88092885c51a5b016a113ec3a3e423c0eb7d6bb205f00284a1520285411d90c3412190c6a3b2242a6015140a903b8242830190018fe3a35451b81d4d0ea88eae43e1a1b900dcc06ea1bd4037fc75be06fa039981cf01bfc3a3e42e281251430a2f3a1eff07c152878d2a46f922f9603e1aede50dc8075376a904004328a18980dda0ddf039501cb80e923b0942bb22ddc69720669031f02bf90c1a842102fb010e5113e842904d70862843241019469f234fd0d40867d067f01a000cf806aa068781a3440f037ff0a070485424322e7d0ca28df7073b81d10696c0494424a816f00918bb2905e72ecc456bc86504328a32fc69728669032d2397d0e608731567a8373c0dd006ea07bfa1c280e040715044f0d8c10d342e7d0ca285fc0311015d9197c872b48f934b98328219450c7c0cbe466b819690a6ac2de173e86515d4101f054a1e34a91be48be580f86ba8e1d82a19a8761286e4038581c641c7e0753075b8acd873c68cbe42e20d0f43b668126173e872a074f0869c2bb4121975ee875343aa23ab90dc806e6037501c800e780dfe159b0d2d875221252173e86515d6daeb9d0bbc0bde031f015d9197c872a431201b900e160719071f813e9a1742e7d75be86e4038c838fc0e8839e343008bce85cfa18980e54074974f70400424322e7d0ca286261d5d8eaac757a86e4037681ca80e920e9e02bb218350c828bfe05bb8d2e40cd238ce457f2373c084206fd0383010e50928843102182b4d873b8d2d9d59c2e7d0ca28bde031f015d9197c872a42e221a88243219451bee0732024a216f0753eb4b956bb0b9f4397239791cbe86e403730373c0e88072b1c6722f3917fc15da08008b9f42d422c3d08623a91437201bc00e320e3f03a20117973c684ce179d06ed06ff8d8c021cc12150a620543452781498149c30a74246234f908a6067d0351a3df8320031fc74cc85441d3c81f0d6f50d98a0aec85fc0c1b04854328a73ad0a720495023b016f0197cb7b5024621d4d08a606e406ff88614127e8f7f42218b16d522c1001090c8b9f43130e8d50ea6875443aaa3ab90dc806e606e781ba81bfe0708038e01ca80e9206fa039001ccc0e780dce071b037f80aec860d42fe02ff874743a45559b0d2d9b624121913ec3a3e42e28125108ec36306b2904864587a16a10950c2620a58050407bfa145068541f0e0800848645cfa1945197c85c41d0b02f3972788622075ba1d710eba875e437201b981b9e06e806ff81b940df8073d037901cd40b508b0f4218812a008bc84944296b6ed831301d110e8a86e4037301ca80e92075c02bb248c4306c2e7d0ca286260547015280a9a0a9e1ce821d110e8a8746474723a3d0dc806e606e781ba00dd40e0e038e01ca80e700749075781c800e66073c03ae01d541c6e06e902bb2e77d17bc060d42fe817f017fc39e3463f8ad3865f41f0509f434e1028a07c3824322e7d0ca286261ccc8e329096485fd04a7825380c1a8b0f42f7019cc695432fa090c86515c9aa373c0dfa0e0f072f81cd00eaa075903ae8e57c731e39b203e0a943c69c207c35cd981251126e049c1a5c82bf9197c861502e2019d90c38c94a729e121a090c8b9f5cb98e660733204b244a781298161e85a8473ba1cf11cfc86e4037301ba80e38072a037281c680e4430c102bb227d80bf888a26cb2121a0e708e76437201ba80dc60719071f839dc1c7ce2fa090a84864328219450c8434ae03e1ab380446c34e103e0ae59872e60b0f42e28171009288cbe424a81270197e37100246219691efe8533023d08911522c1001090c843004a701251126c2186439c239d90dc806ea0371838f985fc2e7d0ca2867305ff832f9179c8b773a8506351caba1908695c064d43e1a1b616ba636da090cb93c03e0a943c69c207c35ca3812c9094c34b6439e239f90dcc06ea038d01c88c3cc1219173e8651449b8127069720afe465f217c40b881243179d0b9f4328a190018fe0bce465f21710921c1001173e865146e701be01bec070a071b01c780e42072c039d01cf40aecb8b01c65218d417bc0bce42fb02ff80bf838ce463f8e36d0a1805145a5b0acd80a2c8505020d211e0106c04211c84032f90b88123143af21ba00de407350587a139422f412190ea68754437201b981c1c072e03a581ccc09648495024e0867915fc85a1091d22c3d135c04501c72a19f40cf8068606b70e38c081c85650326a217d0db286da467f01a001a1e068d61470d0e0345b09b8242a19411a5e0d37036b01231191e8a6e3c09040044fb01f0d59c038d005a7a2cdc141c84230261a26b967541219094cc2620f82a00d12878be583e1c1001090cb8be03e0a943c5f2c07c35a5b0acd80834842210c338b3820021219591e30c1020d227d80862050842d4224d80b8a04b2424a240a470741001090c8b9f4321017f4179c8bde02f8017b8712807c14285ab23c445e8936020d2e1900928843004a78e2610dcc075403ac34ae839981d3809cac132427e18ae090c89f71a700d2a409f407c343248e1bd0ea68754437201b981c1c0712039701ccc70e285b202de012c90940094f02530253820e4851342c32237c149c04c602bd0134909c80d3f5a100f7f82002e19859f410010ca2b4ae465f21d6916ee06e8059f21cc00844376315fd0df746ff21b900dd40eaf075734ae9be2094410b10383f4803219e80ea88755475721b981b9e06ea039981cf00ea20e6f06ff01219173eb05b45bf02b3816dc05ba02cb012510b4ca5384254011f4502c2c3e080086515c172419912bc256f46fba37f91b9e06e40375037d81cde073d073f83ab86fa6dd9a5880a04606e7837d80e580e6f039d01cf40e8c380302cb01001090c8b9f4328add994aee2516056709b9d47b6a538473fa1d01086206e40373010690ea60e5e0212010840aec85fd05e7217b815fc85b902dd032f90928867302542ceb970ca1395bfdcd2d824a495bd0ffc121511be04711a1f048c85b701574497e857505bf0c16c0b9ca516073fadfc10dc81d3608008b7e1bbe81069084204226f010a4f0637a0be83282307c0c200fbf02e8817540ffa86791bb20182c0c5687e9572c0367d0da285911922219f40d0005a9033e2ba4913f0165816fc0ace129c216990b948431047f216e50b641ac50d66867d0340019f1125c1941176c0caf02e90194c1ffca1c6033c8c1650b10cf420d268696433e81a080cf89a520d3292763b5f0a5f061b04e18314b4298242a11a811ac23fe5f22b8320a322e5d1b692c2ccead41ac50d66867d0340019f15eb42db8173c8e7f43a021b900dcc0df7070f01cc80e9a0713072f01d300800848655e302df809ac377d020d210840846377c44672a87c805415043ab486dc436f219f40d000d3e067f81b203b3c768e173e990658a9b13c98500400820022e7d0844042414f29609827a0ddc9117c0aff15e2ae9283c2a92d14a6e8dde42c42c6e82060dd903cc41645a01c1fb10b16c21a24d22f985c190591684f07bd42b6b75f824321274477c12013b20dbce0cf2060a1bab21e341eac07ba051b02d5c09e8a35a0ca0b739462f019600ef20ef603d101e900fa807f503fe01fe5146c0b5710caaa3f40db086da46dbab8310cfa06800342012c40cf8068d069701e290b16c2660ca0b72b43bb03cf80ba205d5032a01958146c0b571b888a62109ea1e220b785df6146c0b571b888dc8909ea058b185a0887440c8c2220efc0ebf0787a3c380f04078b03b001e040f120efe027a0dc3d0b58058e17062419940b4dac6117cc23e18fe48e26e0a2c5914e38dbcc6e0e0786475f8c835908c162c6168b40a0ed40791165421e050b16b2d6090c865145b7816e0e73c23390ca286f3437b21b900dd0075303a12bd3845f2b488242a11a811ac2c870efd04b11843078c82002121908ba045c6d892a454eac034f91a7e867d067f036380d4c06cb036a8db650a520526031e0875856f2bac20ca08543429b01969185e062b4ef310b183282af105a32062e4316a40d0187c36c7481b019905cb0655a0ca0865a566f219b820d2d8c024a4daec0fd0b6bc0787aae6916ae3fda0b16c17e0962106646fba1b901cfe36aa5b5881e1567ea36ad1f9d36ab17cc8c2e40f0c8b6e05bf33e385abb0ba83f62c1ec3c643fd969da365842a802a380a9434f70787a182c159c33f51a1c21fb90e54872b42ae81b900dcc06e306eb837dc0e320e3f073b81d100ea60eb7039c81d6008008486568c8aee06cc4850c1a570bc196cc0b4b6069f234fd0d4086a1423f0d40c0928867d067f01a000d04041a424a886790cf80d2f0355036380db80d0f069b01ab00d8a06d50346836d8106c107242d0810395e86c2f60f86b046685104865a5701455696c04fa424a2d574126c861a0c1635cf454f815180a9235fb057f82b38642807ee42ae82bb90e54872b439621b900dcc0dcf03718375c1bee07040399039dc0e88075003a983adc0e000e5e038c0d791117c040042432d8856c5c041a5b180c18024a416f008ea8662090cb555022e0125110dc84950263013340f86a2361a70841c90a6677b20800848645cfa19450c4c09ef55dc026b86c108836020d2d554092885bc10c2a127415fc8615030d030d80c568bce465f218700c90ad3a0ca08651492f21a000d4806a9036f0135059d407c34f370d5d83d5e85ea08f00aff05670c8500fdc855d057721ca90e5686e4037301b8c1bee0732073b81d400ea60dd6038001c240e720e9f1aef83c3d13dc0f7f55dd016312a0cd7646b2407c35a708b38068f01f0608dc3503047fa1f0d0d268696433e81a080cf80d8e4d2904005a7e8c8501e1e87ee42ae8d0e1159c072a4395a1cb10dc806e606e781b8c1bae06f906fb81c101c3c0719071f81cc81cee074403a681d400ea60eb706eb037bc0e000709038981c741cbc0739074f81ca06a9c35855ac901f0d13ec2ce017cb01f056b38847c020d220d8ee0c1001090c8494447f286190a5a081e032002839430a130e0800848645cfa11f808fa041a424a21138430c85bc0214224fd0beac162090c86515ab801f054a1e2f9603e1ad5d8197c8b771a5c82cf90928866a066723f782e230b882e2814e0095a8513422e899e820021219173e86515aae88618167c849445bb817146aaa0cbe42d4210690c90064905e7227d809841426173e8651463f81900197c8bce42e2019202d441714116e04ad42d4249bc0a700a770c9704004243219450c4c353c03e0a23b808ec041a424a2171408f808b702d4249bc161e84ad4339a8ea824322e7d13ee250f1a548be5809f407c35a818d44809ac2d191783234f91a7e867d067f01aa80d5806e1183503dfd6a3e08ef424f01274543e8afe42f984c4820021219173e8425023a879cd24c2049442a581510179c85c510e1a011820022e7d0ca28a6f028aa144d0c940649026682f39197c841a45bb81864084a2bfa08008486423f011f4083484750929321403f72d26d0dc686e40379a5d195a6237dd0dfa86e406e781ca81b9c0746125e21811a71c15300a9a054e02a4013d069be86e3437201ca80c1624bd190a07ee9287af969287ae4483058c8500fdc855d1a4d01f0d146e07c14243219410ca2b49b0787ad0e14a1e072a4395a2b380dc806e606fb839dc0e880753072f01d60695234ae1a578d2d8092885bc1a5c832f919ae065a45278b4642a1c1941197e34b40cb5047d02e285a8824a8b3d41efe8c36044f0afe829e34a785cfa19450c94064956c50b7719ad0d2f50d6869983282b464614e8536069f234fd0cb4867d067f031bc0d5406ac417d2e186881040045cfa1430688e051c44fb8d2141e1eb44046e7838d80e3c072c04fb015e115dcb24a45ef017c00a1488ee496b2ce005670d0e10e54872b437201b981bee0732073b81d400ea60739029901001090c86515a328d1a0197c8b77063f82cf953c60476020d212510b8a047c0b5105c402d4211e1676419410ca2b457466b819cc0b88065a4587a114059d49dfc4294811143c0611820800848645cfa1945197c864b45bb831fc17fe059c459f2a78c0b400476020d2b868587c1c910e4a8dcf03740d1000e5a34381e1f06f5037eb43c985e840e82e23076820021219119ea53c43413186125e87ee82388237c081c848c4264814cc3c8884fc0a870400428aa1451086a267a5a32bcea608c756a5e74b3aa6848340303f2b4239a0187bd82432d0490926d056088ca2620d2c08ff447b011e8081c848c425e029380a86850d0a010fae433c8182d9c54d0046808a56f46e7837380e580e6f039e81d18497886041a0283fb98f7c19e59f9cd0090cf2cff61fdcb91619dc055019fe83fb97234182d9f9c2d5841f68d8e433e81a4c0908847258d70679630d060b0ffd04864328acf4116be05b002d881dc81e6e07b303da01f301f6c0fb703f981fd467c205cb42a805ca873fa1d010e8286e403730373c0e640744072f01cb009e8051a190a01fb50aba0ace184a057699e0215480bb80f2e07af01f141f1c07de03f08cf1563d4cf0e5c4284b1027a01e0d0a34c4ae671484b303c683c781eac0f5703d701ee863fcb1ea077fa13d4146c339c126a094a11b9e0dde037c037d80e580e6f039d01cf40e8c28d645ab01ec50aba0400525fa2df862e4314142188c74821cc154020cca56f46fba373c0dc80e6f039e839fc444c86a14341036d844fc059603d8a2d584ab6327a090a865059ac214740a3c0a3e03b501e440f2607ac03e303e780fa4048802448cd8d63d40781427a828d80a8686b1435921acd0d68867d067f01a000d04067c0348836381a1e06a003470c27c09a4b0a34200b08e851b0b9190aa0256f46e7813d00e58054352ad292f416ac1f2a08008b9f599c21558155c076e03cb03cbc1f1e0fbf03f181048082a0bbf02f10cd1060e2ac0342a8075352b7c28d809e8321403ed22db86676855002588c8712b7c18984a50afff60a1051a198821de40f4407a407bb81f50432a86d846db236dd0cfa06820342019f00d420d2e198f0b9190aa0256f46e7813d00e582545125e8fdf98f501e2909ea3317170622d5863da3f7e0aa0106646fba1b901cfe227e12a28fdf820021219173e86515922214840a440523029203b580f24079403d681f40091c0cb6065b8cb690aa0054d054f012c40f0484f518c301f2d16dc055d183aa2df8159c0e7f43a021d050dc806e606e781c580e640e7703a681c740e720e9f06ef01cb0497a8576593f010e508440423059f228390d3c13d064f4078259678c9b516dc055d05bf02b380b96a4e315dd32c943962373c0e823186083807cb820022e7d653cb186054f815300f96b07545b7015741cfe874043a0a2df8159c06e403730373c0aec8e3f039901c741cbc0739074f83778654c043942108108808460afe459f228380bdc190608008b9f4218010c808620b0f4289817f102941001173eb18603e5a2db80aba0b7e05670172d0aec8e7f43a021b900dcc06e3038b01cc81cee074d0389839780e72074c193f0106908420422021182bf9167c84e002f7123a8200210c0086409de6099327351ffa1b8d642806e403e5a39fc8384c9c5153ec9be64dc854e1441b26d99360c8503e5c2e7d16dc055d1928ac9400af08aee42f7017c017bc3258437201bcc1bdc071c039c08681141e0b3e422508ef83718c94d3d0aaaa102c085cb925a840095dc062b992521ca90e5886e406e781b8c0dea7bfe173e86260f3d015e1179ca0a40c1b04f4020022e7d0c4c321643b201e381e3e07b80208810500bc005e3190d01ec916dc055d19150c8bd0aa0322d4adf062612942373c0e58074a5f3f06261911212c457288dcf03a501834159cc14257f285500833237dd0dc80b7e60ef0dcf06ef0439990c02d59706412c4630c1e0263d831eb63fd0b56162c8a71d900c121550f2048452d504838697a1a650cfa068006cf81b600d900c9e464fa18e040ac2b740bbb2bca143c8b1342074b8850aa0106652b7a37dd1b9e06e406e701cb01cde073d03a3039fc44fc31ee497924bd02cb318182aeb1e398f4a11a589d412c52b84c7450aba31e342a80419960f437de0800a533526a0373c0df00df60396039bc0e74073d03a3092fd62e40b7e18a0a10c40834842162a70400424322e7d0ca2b1ae1299a95dc49a80dcf0396039bc0e7a074603a902df8159c059618aa216950862041a4212010840aec85fd05e7217b849b485ba024a211f40950064b433d019cd8b44154012bc106652b7a37dd1bfc8dcf037201ba81bec072c073781cf40e8c0e7f0757318282002121908800442040f8104c0ee2b18e05b7015740af88e5e437301cad25ec1cc90dc81cba630c077145b7015740af88e5e437301bb821cc2d58538eb6a64a2c0b7e5109059662ff0b9f4567255385cfa194562a88b7e0567094e10b9485b9065f219200c920bce584c216e82002108808348acf0218810c062a8855d05b70c59d25fc9458587c1219173e865145bf0742560b617fd494c09458568c05ee057f22c3d093a06730477ac3fd197c854456730b7e62770b9f4328a842116dc11990c832ad180b440b9e526d22f781cfe866905e721b90197c85fc1864204985cfac4ed497e9906456702f78bfec1659448c1001090c88d70236011b456c685a905ab03cd90aba0b6e05bf02b380b3a93360b4d055202a9815500eda0ede03ca83cb81ebc0f8e07db01f711f7c07e202028203c0ba60bae1886a154020cc8df74372039fc621e85ae02c8889f85f8c1f661f5e8b57617d310207d7a89180ae08d76435e285710d000684034681a89205c15b451ac85a961f3048642e6239fd0dc80df703822cbc85ab01f6509ca30f4458f1199820021219173eb0c342c40b101408c2e2046e78878c43da055d05b709b9d16fc0ace128b01cf4497e8e7f43a021b900dcc06f003a6839786128b0d205e725ff50bf804310587a12a022f41001173e85ee05ef091f515fc990642c2010946098106a0ca28539053b819d061307426319a21ed499d0400559b0b23c20d489190dfc1215121c04516137058b5a050a364b8306490b510a4f0a871d874925068b982e0edf836e21b790cfa0680069f3040827a924486c721b290cfa0684069f01a0d149c406509a490be0264218a820721120085611820860c132203284d244bb825d90e641120230412c55d0413d565641001086223fa0b282ba05c8d0b9f457ba16150bdc05fc179d060a607f069503500134d4458041e047b88ff833c818296acc14640c18308242d4ae50964b0b0450ae6867d0b53019f168bc49a492b4183092b41b9016fc0b6e073f85ca83120676913f07cb83f82937160521ce208008b9f42ab02ab81f6e07e0168f87d88328214980a86853602990196940f00c2f0637852b4281411755a6c3fbc0ff2079d3b13060c609d0b7e02c7115c966e21958200229780a5a21110262a213c59f4ad203c4cad203c1416443acc15da0eec07794789040045cfa19450c4c04310219a6cd836e21b790cfa0680069f033fc0d90768e16aeae1a173e8651462f018c80c66063403d183dd80fa607e205df01784605a0fd743060ae6916ae3ffe5f9cafa1181421ca90dc8bf7a090cafe918032123460282fa74278815180a9804f6028c8c0610dc80e7f05cf2bf247ffc1be40e160e3f144b08fe8200210d815deafa44313013c41ffe860d451b0bf1c0e9487f046e7816e10c1412190c4c2fdd57fea12a40b9c874146e781d28306c1001090c849446fba1bf50dc80dcf0379839fc1b9c05ce45cf2bfb1086c0434057722bd8232c1001083485a35f410486454f8bf790dc806f30467a11a10950044c024a294e837e439dd29c410010af08aef421b0bf590dc80e7f5f3d0400424321b8c1bee041a424a2be88084c48d25f8a8a9f05bf01739233c2d3a0b7007f0433c82d5946b4befd0dc686e40379811a1089874fa5f4e8a8f0a6dabee50e588dcf567b040057d8810693d5c86f546e781d280c4ca23a08920468437b21ba00e8405ba055f075410b96858115dd102446e781cf529c4753145e41bda420c121a0c163ffe157c2bba0c1a15e20b46173a0fd085ad0fdd048c446f08ff85ab878c97c8a45743cc414c85a3206505722219110c1cb9445ef8af8b17c4a1ff516ae1fa60fac8b570f912e4705bf0be000fd8878545ab094dd1f9c858823310b5702d501fc50b1c46625dd407e903e401fb116ac0fce57b8094dc0f0aa54107bf227b90b5c12150b1021ff50230373c0dd8073d03a30bbb116dc0b9e45bf0ad181cfe86e4075b8aee05a322f355522a75601a7c8d3f4350a19f419fc0682069781aa81b1c0d36035601b140daa0db6179d01f095e242f4342988150d0a50052902462114d04fc2e7d5df08bcf09ef030b8179c864d4315a19290bfc14c8131c0543429401498ef64bcc80f84ace059d506504328a14305e0c8d3e469fa19f419fc067c069781a8c1a9e0d36026a0bc483e148cbf065f219240a720676430e018ad13ac89d743320198c0a6a08bf02290872921ec103a08008b9f4264079b95cb0883605e781069179c847e056b819282d44100109a684d25725a13183cdc867d041b010700d16041a4230211f815aeb9220ca285dd5778818ad0c38227c465fa16d8328230bc0cb4864310782e4c95dd02bfc2c642e7d0ca08b5702d501ff40fac07f1573fa16200b16056e10ffa1e311b9e0b7e1057a85ad43c6074803a5039fd0a8c09ee037201f0157701d581522a34f90d40867d034001a8c0d662e9d03e22baf05d608bcf061702f390c56864a030e0188056928126173e862602630ade5179e0c2e030702f390c568ad6032501870301c13491a7c86a0572c219f40d000c3e03518353c0d9806d6036e01acc0c568bf7574e832390a6c2b503d5f065044c7014c80a86ae94032d27c290c4013060c57101702949e1b97400958c5d18ae5f0269274b1140419415cb005dd4269236390cfa06b106cf818b90c5a973244e7ac1e861f2e67972f8134d09a4ae6612b18b99d5cd605dd46c72363d0cfa0cfe035a81ae41ade2e6e17368570841f855c842f018842b3417a80bd804be0ed8a40195dc062d82fc02fd80996216210ae015c1107e103a1a7c92750d41067c50b1277ed0cfa05f82c310d3e4350219f40d000d8e0368874e02eec8a1c7eb4423c225a4652083c23fe0c86063d0c9b067c06c71da38647864d8228086e854fa3b0858f2e2197102e2f8328296004aca8d3e435021a850cfa06800341036380d6606d106db0193518de0639032d289f00a68062b52620543902302e7d16fc05ce473fa1d050dc80dcf0737039dc0e88072c5a0304d2566504d3970bab865200c8753437201ca925ec15752b3422dc24a487fd1b9ea1aa173e8ace168fa94a14a4e8bdf06e7839bc0e7a074602cb25518242ab48119dc0a8f02a581538153e10064d9a01d4d0ea88755437201b981b9e06ed039501d240e40073c06e7039bc0e8c2d6b42c40b699117c04f502c58b7885ba42de807ff01ff40fac0519587b051a16f1a3f59432aa4bd4a9f2cc751ad040045cfab3f45ba8896f025c01e380f5807b807bb81ef90a342bfd12ce87a98242ab73108d408d6024503cf80f442c860f4d2dc707ff01ff40fac051958792dc3028d0b6f5571a86563a708d9f4368a19f40d00051a4aad24b44242a19410a342db6428f028f964d4a71c2332040056d601069106c042402072aef558e892fa080084310219ac75943c8103958d6b1465b46878455cd2cfd96cfa1e380efcad5c444f04f416cd21eb01eee2b630f7d2d8056c78b6485b2a2d810f192b9a11ff8b6303f641e29573423ff1fad078855cd08ffc3f4cb605573423ff03e40146839c4a9c7162c8af2857a82d7a0f85078156c72d6c16be89aac3c6428d8444e078151ad0b9f55c68120d47fa8c9e464fa11e01a7c8642033e814590db804ce10d72b5a9113878a83282b58918be063003d103ff90c98ab9202792b8d8242ab53908d408d6024503cf9110c1df9573423ff0f312cc3051b090355a822d1d4b33818b50c5c867d11f60363909ec19415a7c8c1f030801ff50c548d9f4368a19f40d00067c034a81a816a0428d965dc28d809e88ff609e82d2116930b4dd0f08ab9a1124acfd969921ef9229c051a11fa2cc49694ab4b947fe2d270f192d2a55c301e310a348f525a4e1fb25a4e22270f190a36598d07ac03e301e055734287a0f91051959552bf7594b05914a3d062113af068b035c815cd59a415ca0d62abb60d672cd0420721a810d448680034201a340d787a1e0ca08c1f030803cf80f10862c4368a1b4d0d00068406bb0347842ce15ce0cf284ee0b2c253852b4217f50bc41001173e862602ab02ab8177e05e2143d87d88242a1498097404d34f1181a810918868005371cf384c71dd08567243984c7013491a7c86a0433e81a000d460d4f0359813512b9c1b7144681b7a0dbc868044c706d8436ca1b690cfa0cfe034001b380d1a06d112762cc882322b1d8231c134d09a4acca4346a1a001aec897a08c8a53608c706180c5d255a595129c70f6e0b1651fec19f10d06867d034201ae41b3e06ca430f04ad092906d14369a1a000d080695068f2cac8358a1acd0d68867d034001a080cf8069503470120d593212124ab425104242a1941147c790e591a8485432821478147c079103c0a13d40fac8679051b095682a1c119108c68837385d06b946bba1af10cfa06820342019f152a410010844ad4659088f3e03d101df909ea051953b5058b47c30a36162c8481828c8194158f68c5f031801e2909ea2b8d03270ffe9636a1e2109ea2b8215bf9d38820ea3d582cb23db85cfa19080bfa0c9e45e722f3d4e74373d620413d0587ab16a1b1c86c843652a1c10cfa0680034201a2c0d26069903418120d081c8485423c8b0742464b0803504a3603c641a4d1a5ca074033e81a101b6e0c9f5037a05e9626a34b940e80684513d048542422120d08e004790246234bd0cfa06d80ba6032790bba8bee25c90486437e81d0512b4a230090a9db610e72120d5852125e514301a003b5e068803468b0a95408a664023801231089004a108c12c1d57fd0485420f020dc11bc04d34f11812310d4084a1034001a34230419902a1c1215092c08de0e170460820021048082a252846e7837780e58043958070485434581a4c08c8846342422120d092c08370215012848974162808a8125208c7040045cfa1558155c0aee0fb1264d081d0a0f4eb0218d408dc74320872a5341bbd08be15cd0afb10f1c07ac03dc03ddc0a3204f414460a3583df4121557ca848a079f01e880a3204f453b5040045cfaae8c57988556055702efc0bc4224903ec2189847fc8dcf039601d2943dc36380d4088b256d888b2173c85ce45b79d4b82692134d099204ca43150519027a2bc086c7219f40d260d3e47fb29d755772bba0b190d9f4368a19f40d00aece577c07c851db0594577905964a712bb151f923ff86bf2aed86bfc367d0da2867d0340019f01b1c06a03b470b9f51f908ff91b9e072c073781cf40e8c256850bc217f44a70a86f0b2d069547fb0650462f818c15cfc81191ffc13d01ffc8679051b0ae34326419410ada2b86462f81de40f44ae4e0b2694a20a32ae46146c3ffa09e80ffe433c8327d0db08db646dba19f40d040684033e28d783282adf50cb204f457010d9f52ac06d195bf219e43fec1464a1e4ad200f3a07cd027a2b5c82640263c0bbaa9a30bd50d8e906a92e4864fa327956b4a05602f4019690cd818ae1a7c86a1433e81a081b6c0c9f464f219140c88817a146ca35a197c8bce45bb818f8ea0c81250b8832fa09ca0519569f0650469f21a810cfa068006c701b4440ac20a50bbb04230a1713060a8728691fed05c40ced05c5095b048644af812b824a432fc32d412c40b20acea090c8753475721b900dd40e7f06ff017394b022e7a090c86f5037ea08c828cab3382dc8173541f8750a08008431021905168242aac250810043c043f021fc0916076103b203b580edc0772077701de8478884f4158d2a6850b9205c805478152c0cf40cf61536ab0b958ba33b851ac1df24dceab0f429f075690c5006dd467f01aa02764ac3053c0a9d7520504f652050a9f154d900682002121955c02abc420c0106408d208d70236011b4123e049003c981e840f4a04101579233b8151e0a9f033d033d809e8a0561e9c86791570813d0173ea5c1079b294cd16dc0b7e06e781ce80e7a074602cea497c0ac02f3a09e8a6e60800848642200110408840491024901d881dae0778077b8a250559c84f1027b0a9403ab41ce20efb0651446721bcd0dec86e4037401cc80ea607420a7ba13d041ae05c102e6aa94016dc1d5a14f0877d827a2aba94aaa6e7955b23cdc0f9828d81fdd048543282aaa90a3c0a3e051f814800f220488024481954195ca69e54a48cee054782a7c0cf40cf6155125aec3d34aa5553bc39fd0e8486e4037401b8c0dec7bfe0ea68eae437201ba80de60dfe53ad0400424322e7d0ca28556055702abc1f1e07e003f202efc197c875343aa23ab90dc806e6037501cb80e96073306ff0a9e90b740b8f024a211682c3418980af8a6ff15ef04864328aa3581f5c0fff03df01ff84f9a8cbe422512138200212190ca28cbe43a9a1d511d5c86e4037301ba81bfe070506ff0a968512e845802188a251095a4f32080084864225010885128893f20150696035123fd94f30a76952441b710dbc867d0340034f80d7206c813ad125e87d70a7d05372a90609a484d3485f013214d1ca230545c854602a48a368545e902e473fa1d010dc806e60380076d8439c846e0241a11e0297053364d261fc60ffc0400550f21ef0082204141294295dc4dce8dcf03a1237780dd006f6021d29d6852f04e094eaa3ffc4dce8e7f54eb81b9051b426e24597076d824bc868010e721a900d5206b3036f0120d08f02a0402072993508540495144ea14c4a66c12150cf8867e433e833f81a3e0d3e03490134909a690be04c70132011eea18a04870474820022e7d155c0aaf03f001f905372287c0243295dc4a2c0494422d017082c3419e54edc2bf90be248ea11dc0561167d25c150e30e7f43a121b900dd006f651d328d64242a11a811ac8846116ca4362c26121a090ca40452e8a85910b7406f342e1120c836c236d90cfa068206c701a84512a1776538806834a491d9d833e21a0d0cfa068406cf81b600d940c9e464fa81580bd05086090a865054d0a1478147c0a3f029001da80f220f5603e283e780fa40488024481954195c07c843eb219e43a6a16ef2be9097604bb902894c9a12d0096a04b6078f03d5c0f660f6e07b781ee81eec1ef103dea19e51fb4194152f685d802ec81dd81e7c05d102ea819500cac07fd433c874e11b3e86d04368a19f419fc0680033e01b580daa0695036d1d118242aa4050810040a021f021f810fe076103b203b580edc0772077701de40ef42958427b0792952be04d34269225dc099005dd436421a000dbc1d5a52050d3e469fa19f419fc20c44353014a50ea48eb4520aa9024243222d8521a29484372037dc0e640753075b8a4200b9a85c209e625ea8200212190de6072e0757823390894044c02268a25d08660432149921d510eac8eae437301ba00dd40e2e0388837f9361c1219173e8651548c017350b8205c2065f212510df886fd437f21b981b9e06e8071701d180e2204d504efa27790b04062302a202f3924d69ade0ca28b8e02dc815e8197c8586453b018900e6c84f043750e2f83a129af10dd0044a037b08ce824321945171c976e4168222712ea873883be4a3bd176c07a207ff212150cf22195436c236dd2e18867d0342019f01a5e0d2e0241a16b04b563f7e51c60798146c07ec84672108544bc14e8312c233d08d0844a0226010014200121a51c0a8ab02d6079a946ea16b051aa1f6651b005ac145687f18200820d9434419e546b41a852a141394e71412150ca0a8ad42a981550080a05d303f2a15c50cf22403435ca35d91aee86bc42c4873e80cfa0680034101a101a5e06dc035981a581b6c06a2064f2327d09088483431d031b808e0065a4246219b040ea862b526484d392e709705352c12150818046a046b01e99442404804349a34b940e8067d0342036381b6e499e0ca085434294014a809a879ca3b68126a39fc1002133c14520996134a153e100651ef08ce856705a691ffa94e8372c2b3c0c1a2bbe3ab486dc436f219f40d000693069f033fd1fec2b382c342db8173c8e7f43a0a1b901b9e06e350d7044c23f3060d0aed23ff444f04720b860a1c0193e863806370177541aa5ace50d21fc63a16363a16bc2408526a0373c47fe072c497b067939c5056d1431a75690db8a75f0dbd2840427b027b84d801ce20242a19410f8089760edb0756009a69e23069f234fd0d44867d067f01a10367c848346a7835b80d4c06bc046f020dc107c100e02b8a12310cb4856642508132080841001090c8b9f4328a9e45151e054e033d033d8502a852303b601e500f5a0f8f03ea83eb94b8207cb45b7016b016fc05cb473fa1d090dc806e80371838fc0e640e7703a801bd808348458056b82c3d119e843102190144c0b508bff0c9704004243219455012280342200110409240778077b8233947bc32fa1f6e07e003f201f994b8227d40fb504004243219454fda27d945af816c00b62079c03da03fb94b8207ed42d60172d1cfe86e4037181cc808348458056b8586820022e7d0ca285e50309818500f4207fe52e083f7916dc05ac05bf0172d1cfe86e4037181cc808348458161d27d343d283d394b820f3645b727b593e6a97044f9c07b203f827a585b727b78200212190ca287be07ff89aad197c875343aa21d551d5c86e403730373c0dd406f30382837381bfc041a422c010c53c9c9ecd0f7805ac05bf115c820022e7d0ca2a7a54319018cc0b580b7e02e5a39fd416886e40371839dd37541001090c8651465f296a40ea6875447572889d083486e4037301ba808b00431037981c141bfc08ce42261d4085cfa19454eda85e402f2818480c260614032e819780ef007a10200212190ffca5c107ef22db80b580b9e5273a39fd0e808dcf037201b981b9c0df70399039780834857e422601251115c05c0161d0400424329d5108800441046721bd90dd0074203bea97040ee28b6e02d60b9e833e81a001a7c06b90364074b009a684d242eea20fc17ec15c608008486539c21060083208d70236011b40f4a0b9f47a7297044b3a0f3643c822db816fc20af42d6039fd0e8086e40373039dc0e880739092f88f742cf41001090c86515391a2d7c0b6005b103da03edc0b9a8e7f43a121b900dd006e3039901bd8083484580467a10cc2c341001090c86515385a14880a4807ad07c789a541f5c87cb5057a39fd0e8486e4037401b8c0e2c06f6020d21160119e843204ef1ce2820022e7d4df88aae055781f904d2a07e64e7121f69116c05ac4dfd044d186f251605bf0586820029ba1082826f603d92970531e41ef9415e85ac1273a1d091b9e06e806ef01bd839c488b6021d08cf820d210c45a74139537241219173c9ef84a2f26e010aa89a5439c41fc608008b9f4328a18984d2a1ce203f8a9b204d9286e4037181cc81cee074d020d210c408660b7e02d6016a1161e867305ff8625873fa0af82002116008b4041a4e8026a4826a812510a74277a0b12221d11e8858142b9c10011cfea6b64372010c485e4186457bc12191cfe8742437201ba01bee06f60467211300928853a299b0651433d033d80f7c0fff104b0cbe931e2693824321b8d1b9c86e406e781bcc0e5c0e7f037e81251089805ba0ea7223390b061736439e9a4e0d4288b24cc8267f4349a1a510d2c867d067f01a080cf80d8e034e81a841aee040e4269a1349434a085e0260215642b8c1215090884834239811c04c9a21d14207244b90cfa068142510347c0d380d3e06af81ac40d86068202a1a134d0d84052b42602165418ec055932df048553238121109068470132688745081c912e433e81a0d09440d3e03588367c0d0805434269a1b2809b4052904bb889f0315c1215085a04790269212313afc34fa0d268696433e81a080cf80d8e03508103909a684d244bba1cb8242a19410802047202ad012112f0e0693434a21a550d2c867d067f01a000d040689069781a8c1a9e0d6e0360836380db80685068781a980d6006c4036281b540d6606d106bb815c54c0a04d41303017754c18048c4447814d40840854345eb825fc0a568665166d0485448701158418885b3063b0b3685f79cf48242a19410acc859512fca2fbc0b348599422b218ad0cc0090e0b6d04854328215990b2a05d005f782fd80b3485994315a19800b6c8c77424c825f880a412190ca288b6046721bcd0dec86e40374037dc0e640753075b81d0816fc05cd42dd016e409288cbe429d04990a66c194516fc05cd42dca0d982342233d08b0828a090a9d5a436e21b791b7e867d034001a100d260cff034d012114b56120e090aa5b4064fa1b611b6e970c433e81a1008e40470033e034bc1a5c810e090a8c6e031c0835427fe94920b59a4b9029128472023814548328a1b8d0dca8dce437201b981b9e0e7f039981bf40eaa10064b1b065052c3893d4193ea041063781969416e86de46dfa19f40d0006840349833fc0d348f6a16fc225242e6a16e4197c862439c506d846dba19f40d08067c069720e382dc106e833e21a0d0cfa0684069f01b2809a684d2425ea10986ff27be10dd40eae200d053204c707aa0f3bc93511ffc12190ca286fd03a08419916be05b00b95040050fb0b9f8f3f20df8269213250c6419f10d06867d0342034f81b3e06ca0ef784d3832125388358a1acd0cfa0680033e01a540d408ff615dc855e05e7217f529c43f7d0db08db646dba19f40d040684033e01a841a5c0b5647fb09ee12a087c0869723fd8ecd875603ab4898624a4114b4a61044c02251009837301cf016fc86720a3494420838042b081d0dcf4a51074103aa84018f794121508c6905702290123149fc1056107d98ce83aaa518927129350200c875343aaa1b901b9e072a03a324bc857721ca90e5886e406e781d4c200c902220d0173a0e648733437201b981cfe07543de51e3a4a0f06dc436f219f40d000d3e067f81b203b3c869608c68485482b8114849fc1d9e0ed78633920ac1232090a86c8436521a000d08069903418123120ac103a1b1c86c84365219f40d000684034981a640d068f6a08c88463422301114f1f4182c3dec12190dfa074110f28b9e8ea6874182c88878c4810a4d406e781cb125e42db80aba167215fca4d643972738c80342e7922d42bfa1b9c985646e781bf40eaa2214236524b1125e81f650fca8b5632d104da030c213011b3c86800d3d0526027f0186109a69ebe0d9d055d0567057682aea05f820022e7d0af08aef42af02af8441e2f3a0ad2106a08008877440f087690e2890610ada059112042373c1b9c07e5433c828d80ca0a22412498119148c8a4380697a1a690cfa0684068701ac41b3e0dbf0224218b90c5a8c2f04db889fc32d412190d168d1e4ec2219f40d080615036e01b4c0c5a861c1239812510b8405ce473fa1d010dc806e60399039783464840045ab01f65159c0b6e02ae82c3d15fc84300210841a8200216e8173c8e7f43a021b900dcc073203a9839784886844e020d22b3c0860455a090a84864221890e0091884a0024a216e8173c8e7f43a021b900dcc0732038003978488686d1436921b4d0d000682034201a540d680d1e0231a1284094808ff42a1a11b80a4a24fe0800862e4316a18540c380afe4212015d00834843005bf0b0f8242a1219121c0495024c01258092885c202e7239fd0dc8073212138118d0d16868d5211068e82280906d1b3e86d14369219f40d000682034881a540d68182111ff062d430e02b38587c3ebd0ae08d76435e285710d000684034681a8808c6851948130a3605ab96368231a146809d0134a0dfa074103aa88abc8d9416410b2c28d80c1486fe0c18178a3c4b21d2080106fd47b904d24269a120d0908842d020f040e829c0551825a080f43dec1468f6e424bc23a41b8d1b9c86e406e7839fc0dfa89620d728d7646bba19f40d00068206c701b441b6c05dd4a27862d827aa21f83250bce826a20c48e7186f383200bce83a0a25885bf05a68241a1211090a88df023894548216040e833c88bb845ca85e60d728d7650ae219f40d000d8e036e01b45087410011b9c073a020d211d459f41215081004090205010f010fc087f024581d840ec80ed603b701dc80ee88eee03bd01008080c090f027a23af91139006828c88eb10cf21df245e00edf51be8465c1d7e84b10bdc08e65474485a9467d22f7031721b450d0006a0036d0134d17ae0c9f0ef9236011c981df142f29edc026404d282d488d150c2a237442a5840190ea6875651a201b900dd007120388889713b3604d606c723b390cfa04e1469f012e4269c1a2d0d1a8d1e433e81a000d080d8e035001b4cf17c22f82f70236011af2152046d00ece514c219f41a7c04d3425ca2ba861788d6009a484d3425d0818546b284ca41fd1e4a4ecda25c91a883b39185e235951798d9f8b99062d869f21a810cfa068006c701b44451a1776089a234b1184a12e409a6a2991a7d0400452f0297c238e920906e7a316914d062e820021d5541f28dcf021c021bcb034100144c00ece517b818b93b080d9f436821b45232e067d067f01a001d7e9e4a036e01a400d8a06e1034a81a800db404b10bdc0134909a684b9025e82f5c0ed0852c022688c484612900643a9a1d550dc80dcf037983738119c8468421821cd8328281850ef8864d432202d58143e065a4b9a88ff88f0216e8173c8e7f43a021d090e8686e4037301ba00dd40e1e038981bd80e5204e04467286202a8c18580bd404d3469f219f506241ba00b7448d645cca2d91174818b92f1686d142f6182f82f4817a8298615ce45368b7245c48bef02fc11fd8316a85700da28572434002fd891b48b3d45b0229a0c5b0b570ef90bef02fc013491a7e86a2467f01a100d6c06bc452905dd46c721b210d92867d034001a080d26069c069f0355c0d6a06b906cf81b781aac04d24269a18b90c5aa2ae098105930226813910e248713437201b981bee075303a002e794428173a0ca0a29f02b9215cd454e065a461f91328328219900cc0055c4239814090900850e09f305aa02ae015c115fe44ca452e8d9f433e8363912e418b90c5a8c2f2e65228e0ae504d24269a1324ec94367d44d8492e44da15c20ca0862e4316a30bc0bf0061d3ae90b571ffd0d8e4365219f40d080d3e0341925c84c7840e866f054385b702df82e5412150ca085dd430e817e009a48d3e4350219f40d0006dc0359819690a3c0a3e0a8705aa0ab90d9f4368a19f40d00067c03500134909a684cb3b2506a00e96125e912e230b812ee485e0ae4a1813b6310b102eea18b509908712090c859002e7217040b8422450929048642e6a16e8092891af422d015e8587436380d4086960f0885940fb112763b3d1e240f071edf0ca30d3e435021a850cfa0680034101aa80d5a06b3034b0888d0a8688ff427e04f88697a1a650cfa0680069f033fc0d9088b21c6c071e04fb0a0f82692842509a49d2c43a71e8d141f0590412d04b4025a84d082c71ef8829a051290cf86dc827a01465108c120144240693434aa1a590cfa06800341036380da20d77430f048650ec065182a0a1f09101087c1107415a820d41e9909048693434b234b90cfa06820342036380d420db70ac885dd90f80120940e81e9a090c8651437e81d040eaa11b242e722dbc0b70875e0af08aef42b4015a4179c8abf08351d5a436e25721032412190e54872c43720373c1bee074108d9217390b7473b6090c865143a221d190dc80dcf073f81bf40eaa11b242e7216e8eadc471424a425dc185c17b6185e137a0992103a10de87360cf8040e4239076d8242410e020d4103909961776090a87c803cc03b7c2464182c7ff4182c3f2c48dc368c2e7d0c900676430005a883282154c0aa807c503ef03ebd15bea15c435ca35d91aee867d034001a080db806d106db1ed185e78bce833e81a001a7c0cff036421a58372204985ef0641826204e490c621349099604d3425e85dd82c90468891d864d82ae816f02cec2b382d2c19410cb497323e0f044e127f126b031f0b3e83282317c0c6019361aae86ac433e833f80cf80d3f0207212f0269c12f4097840a209dc135a3b1c18ba0b782cfa113c05bc127f10170cb50741173d0573441f84d38328219450c38066c033b0453c32d485a832842e7d159c0b7e057722bbd0b9c8bdf073fa2f390dc81d120abc2bba40928649197d0b7e42c921684329215390a3a1508f4b21074232482d05cf416404168173a0cf88cff433e81a001b3e06de42ad06b946bb219f40d0006dc036887568316c1640416882be0bbaa0d50f830d8e8328219693ebc867d06c7081780bba8c9f49241036836e21b790cfa068006cf81b600d9013d20c5d06600c7b066c191f05734ec58572908ca84e10cfa84d20d720d9f0faf040b107ec19411b1c212502b9a35d91aee8680034101b441b6c062d464f2327d0cd80bee40bd1667020e8177508c8868d468f21a000d080d760369815c917de18b60ca09e9c0f4b0327d0c5c862d4330017a106ac19450cd4052d0c830650461f818780cb490360bbb04ca0bbb0b6e02b0859d8379a1bd90dc806e806fb81d08f9b41b8c1bee40262496367e41aa18b6217a1d62181e06050bbb075343aaa3ab90dc80dcf037501bcc1b9c0dfe3d73048542930150d0a6820dd4537013e40c74048c42da0237c093489b60a01170c4241a7c1508e275460aba0b6e15ef0485429e014d014dc82ea197c8624411505c103120b0e83282832c0cb486dc436f219f40d0006d8036407a7464f419410c3a066c02eea827864f41a8c09a87c2a0ca08d4f036e019690c40053609d9048542a1a14c80a6a04f902462237c281419411b1c06dc40b707425056a1ba008b006f6119f0b7e02d605ce873fa1d090dc806e8037b0233d08d0845a3a9106430cb5074443720749820021128089875263ac419422476363a0db886de433e81a001b3e06c80ec8862b824321d4d0eaa8eae43720373c0dd406f306e7037f8119e9eae201508b60328a233d16fc06f3437b21b900dd0073203a983adc0e840b0f4803032f90b9c8b3f053b06768242a1941147e13e628cc12161a5c92ee434202fb81b6e327a0ca08693434aa34b90cfa06800342036380da20db7102c8c9e8242a11a811ac12060ed28a370ed10ace15dd065046c701b710224810432d445606fbc19b00c8613d10c5706504330018d83d3a18ae409605cc473fa1b901cee0750032585a882d6016b87e7419450ea60eb73df31e6c42e01856893c05dd8246275902074327d193c8639032185dd8206812d4096c096e03b181e341edc0404040701750175e2012424a880ac09e804d0469f219f4f85419413d822027453f9f808242a13d009a08d3e469fa1a810d42867d067f01a000d040d2f034801acc0d2c0db602462150d193e84a2063713c5827a200a8328a1ca00eaa1ee40aa30e360390813e828a47efd3fe8a0001000a14f0297e0650436e07fb432d47b30ffe413410d42868206db1f7f8328219693fee866e0a580c9e82a1a1acd0d007c023f9a1edd4328216203fb0853c0f66a1941297c867d0f6581ea9146e07a84268214981a7e86a04350a33f80d000682036701b441b6c0c9e433601860315c19413d98065a4a5f219f41a5e1f3503d4228dc0f5485343d9706504f6081ea1146e07aa426821a810d428680034101acc1b6c0c9f43311e288e71212193ed89f820fd0a7e510a4a1fab064f219100f548a6f02a8a39390dc80df703820125108fa05c03d190485424321b612e18867d0497034bc3e24048c4f6285518328219690db886dd46dfa19f419fc0684036c01ab80d340c9f4fad0c9e8a5f852c00ca08c9f464f219b80a8686b34d07816b80b58068007afa1ec50d2a04844241a2cbca04419413ef886623d8d0c9f4637016b03d8c12150b5807b146370327d0db086da46dba5c310cfa06800342011c01a5e06b306971f148faea7b040f509f2a0fb087c3d0a4a052c07a7a13753d861a9a185e0f4f42961f0f8f7186508faaa14943e547d5a090a991602462789cc16c52fcfa9c7d283e547c3e090c9f1202a8a39390e5286e40375037dc0e8673ba090c86504328a7ca83e5614be433e81b700cb48cd70f9a81ea10a5c0cbe43a9a3ab90dc806ea073f837f820dc173a090a84864f7d87ca50f628b6f05cf239fd0dc80df73e3b14bf1a5f05883dbb04854243219410ca28d2f036e0196919ae0cbe475721ba81bfc049442500123111be05004356233f80d6406d93d4b048c4a3304838298829bc3d961eaa090c922e024a214e824447a0a0ca08d4f036e1eb0836e25c34316c12150db0970c433e8237cef241a802684233d08d08400422c1cf1831d011ccf5ec19d865f437dd1bfc86e40375039fc1d5c1d4a0ca306504f26213411a7c8d3f433e833f81a9e06dc035307abc0cb485293c390a5f197d0d9f036c018b90cc0327e0eaa1d3f236504d04328234f90d4086a1433e81a000d0406dc0368836d80c5a862e464fa32790cd84b620cb494bf0db90650435681b700a2286440cb514b0193f0e4e4250120c867f034fc268431bc3d669ebb193f0cfe1a7f0c9f4281a1b6519fc1ab2080084864467a11a1115e04593a89051806378293c280c19690c4044d2080085900467a11a108b004490835065042a1a79184eb419410a300a4e064fa32790a868c6f0337065a85f705dd836c21b691b6c867d034001a08f45c367d0da286d3433e81a000d08067c06bb03478f44417c05e741174256c19f00d1a0d770207215c90858118e0894057e4a75046882e7215450e8686ea0e530b9f42bc279e80bdc2f3a173e8aee42ff05788242a34bc3c90845309191e700801065a431004ec8212821382704263c0990798a090c865146e7261591b9e0b7f037e81d5423649d3f0929040e492f219f10cfc86834340019f419fc0684036881b781a7c06d806d701b28203285dd42f504f780c56864d43100c8f877fa27b87a7c3afd13dc3b3a0d460d4f30a106200295065a8eeb85108242a19410a3c07d6433c85438242a19f01a5e1d85081d068b4346a34790cfa06800342036380db806a00369875683b3c04d34ec2218b509a485ea02fc05dd82990543823d014cc288418302b84162c7d7c34bd0d32867d0340034f80d901d9e09a70c2f09bb1dd70f07219f41a7c04d24627876791b1e86c8467f01a000d5006a4205506a306a781aa80dac04d4027c027590a228c3e03100646833684a58345a1a390cfa0682036e01ad03ab4150e3bc677660cf88cff4341a19f40d000684069f0367c0dbc06ca0269a75680bba85ea0c5d047411ff04854269277411a7c847a033e9de484e7025dc26ec34bc246413240994040e433e21a0d0cfa0684069f01b283b3c770a3b961d9e3b7f06ad4357219f419fc0d3e06c787678269413492c0806aa0356813e02884363d0d9286ca467f01a080d0806ae06ab01a0cedcc76c0269c26380a6404d2469f219f40cf806aa03568103909f008f60a21069349251da9867f0d368300899e85ff099e842f040e84bb85dd8697a1a650cfa0680069f033fced1c1a4d0d2c867d0341019f00d4204d24264042f80bba9d2c081d0c0e3acb0684036505dd8328236390d90867d03400367c0dbc10340e4a917a84bb040e82f505dd8349a4928ec3c15cd0ae4862d42f482fbc2eec49553afa0608030305dd8228848c8345a34790cfa0684036e01b4ceb1c19f4697c36390d9086ca433e81a000d08068b034c81a0c856c13490cb494461a7d0cbe45e721d551b9e1d1a0ca286e346e721b901b9e0eaf03aa9a978ea691b2830485dd823c84838ead062e86a781b70808c1001173e896f025c0a0e82f8050b88e304948328233bc85941b710dbc867d0340034f824bc897609a70479081d04684a75057c8226057c86e7872c8226046885bf8cbe891985ce8e9f041a8200212190dc60df7020d2112424a431f80c32335a2430125216ec32fa090c86e346e721b901b9e06f320190650460f81840315c1740179e1d160e8d07488303888be0c140613ce95c12f8269c3279193e8bd70ac9219f40d120d4f036b05ea4bb34150d0d6286b3433e81a001a9e06950e7804838e89a17a42cce858b2aed05880b33874492b1e5eda163c1f22193c8c9f4241a12112bea73ca2e18327e0cfa0693090905ae0567016a11cee873c437201b981cfe0754209504004212010690dc686e40376843a8368a1b4d0d00068406bb01b00e7642fd8a5441acc2a1c567c2074112820d410b4085440560b9c85c0092905710b1904864328a14e00a720494465f237f90dd43aba0dc81d4e39ba8404040701750175e6f460ca09cb60e6007328396286100308817440baa062b4e16a367d0da2867d034001a5409068484446f1c028242a21f810fe077602010101831721bd1461f04924a4f412150ca08c1f0e58a21f810fe04020203062e429486f460aa6040504078174c175c6a0a25e4048342422724511bc18b90e16a30f82924040e4216810b80854161e432187251393a867d06a7872644ebc19410db00c9f43301916832821a8c0db804d44617865a8315a1b450d00497a0ca09c4a4e35871f4351c150d032d26fed0c6c1a87441b81078380e06a306c701351216209be4315a40ac3534121529fc14e90a27050842a0e048c4c2c0135108f4040e44d7820f8306e173202eea18ad2e1a363a0ca097ac0e2fa199009b213064351a19f41abe06d80295a27f864fc12150ca09a8e0e21a19f41a5e06a306a7836380dc4048c426a217752162053502508128c185e04ed432d217e866fc708d387a1a8e0e21a19f43804861638590650435881b600a868c9f429b12d88328219903858867d036a01b60193e89fe02f4018f52e6404720e16a5248293c842a081d1bf0347504854328234bc0db81c024246219690ba004a127c104854e07253a4091884790250811e827961c14433e819f03804840e42e8020f8c24419410db01452064f2327d0cc460b60ca09a8e0a868196937f686360e01219f40d62145202a1a14d4bd4412151a5e0d4f06c7012312162053528450c9f436c21b650db4867d067f01a001a5e06e10359852b42a1c1941101c080f0defa307c0c2006560315a367d0da2867d034001b580d2a06da0241a57d464f4177525e40d8e46c7a120d0cfa0cfe0216823d8085406d80354036b82020530236d4855302ac06f00347484b5025b01d941e3c0f5703d981ed51edc0f6f07bb06bc935f26eae090a86504204821f810fe077604878177525e413e006c721b210908867d03400347c0db006de064fa1969165e69ae090a86504d1d212d0096a04b6078f01ecc0f6a8f6e07bb06bc9121c1b0e429b06e45372c0c9f433001969288c645a0db2970c467f011c00d6c1572242e865042c406e002e180484464fa1a4d0d28867d067f01b700d6c065a463701984367a2ade090a846e0238024bc0f629b79431a9b7083282327d0db086d9433e833f80db806e10333065a85b70608116bc0f5f42c585cb89c2c1215350484b3025a012d4096c076303b283c781eae07ae03d981ed51edc0f6f07bb06bc9121c04950d7c86c390a620536029901ea92f540650434881b700cb49b47064fa36dd0d080d2e2b5b0650431a8198018dc0c6f03d8a1ea1146e1b3c0b0b048482c594b58242a11b8092c18300315a6cd42c2c120e08f06cb20e38871d437201b981bee0753072784198a62413a4364c18cc07afa2d78163c641a080085880c1721a000d1a0d4e0230013741dfe8f4f4258827b80a580b6e0a6da1134299a978408d5a1b90084606f3020d211604674150d0d6286b3433e81a000d120d4f034a81b682ecc8484464fa64112d54046e0238018d40b100f5f43d8a2d78c83412150ca0853c0497014a809089acb0d2704854d720327d0db08db7433e81a101a5e0d4f06970123109068535025084ea8242a19410c6a1ad3024221a4d0d2a867d0340034bc1a9e06dc0359812310a6a09d64a6f85438328211b8350e1a964292814f013fc1ac7433e8353c0db8129913ad0485432821a2c0d260d5f06cf8120d0a569ab5032d21b751b7e8cfe034201aa00d3404ea4250848c8242a12190ca28cd70310018ad13ac861504db81aa119fc14f4034c04198091884a002508125108c005ba077fa1130127e8dff4381a1b900dd40753075b0401819ac32fa0ca09a8e032d214d80c40054344eb24f18358c12150db88dbf433e81a100d62069a33c7065046370198818de19ea08e9048543282634c34d4840a043f021fc0eec090f02eea4bc827c00d8e4364212110cfa0680068f81b600dbc0c9f432d231b818de11d2090a86504d1d2155034648571435ca1ae91aec8d77435e219f419fc0680034101a101a5e06d6035801b540d6606d1034b036d80d440483424223279193e9a420246214d408f405434647a198813fc06200295a66d0315c12150ca08470046f824b80c7a8543433014cc8328210390cf892a9433e8307c0c200d9f0c5704854328215541dbc0f2e07c703ed80fb887de07df01f881f5e99684cc7a18d433f29a090c8b219f40db8065a429b0683c0a86892e0527014a009088694434b233f80d04069d035081300269c1ac90d668cfe034001b540d2a64520ca086600295031b80fb28b5e0c83812110d2a8696434001a080d6606d10350853142a1c12150ca099e146370198818de19ea023a012110d268695433e81a001a5e06b333c70485468fa1a410cfa0cfe069781ac8091885350a8704854328267500cb486dc46dfa19f40d080693036c01a6809069944193d0485429b01880337c04844349a1a550cfa0680069781a8c1a9e06b306bf81b44091885434315a4c1809d88453022a858c8cd9a19f41a7c0d5f03588367c0a86862b44ff014ad09b4134e090a8d2f03518353c091899a30a86a18ad282c86d1425081a0009d886a0026a226bc269c1215333205434359a1a000d2a06a00241a128421be13b2090a930602762128408a604550241a1a550d000d7f0b19048543282327d0db086d9436d236dd2e18867d067f01a000d080691069781a8c1a9e06dc034801b100d6606d106970120d32d6048c429a812840a86996f032d21880260e18ae0ca0866505278166023a41215121c092e304306504caa8327d0db086da46db219f40d000682036e01acc0da206a10317218b52068065a4332044102a1c12150ca086350c88864983284867d03498367c0db00483481a032790cb48dbf434201a680918847a305b04854328234bc1a9e06dc0246219690a6a0620081a21b410da286d2467f01a000d0406b0034a81a800d68048342422150d094209fe02762134d135e14ae090a86504c8b219f40db8065a429b040d10da286d2434001a080d2a06b40242224b82a1c1a4c0da8048442380237c31ec194118dc066003eca18b916bc06d1434001a540908846e02ae82db8c104194131e898fd0317240d00cc0183831bf04854368a1b4d0d000684034a834780908849608c904854c75a40d11b3e86d3433e81a101a5e0d1e2141048543282637d0cfa0d2f036e012310cb48535082ba19882a121a3a0ca0868b03588367c08c684644317218b509d2066002a1a26dc8b441620317a18cc0c67263343ee4453820742c787d7c19410ae6978b435ca35d91aee8c1f033e81a000d0406dc0368836d8206812d8193f040a03ba2598c0b203afe0ba005d102e90174c0ba80bcf0b5d84b5c255204834242261e0315417b60bde18968242a23d830b0892e0c4d8327d0db086d9436d219f419fc0680036e01b840d664b420c6c05e80c0385434305a327a090a840e4bdb0609910fc087f0487822f827c01886431c818e027a08474436e219f468fc1941193e86d8436d219f40d000d8e036e035fc0da210bb432d21858c25413e828ac12150ca08bd602f48599d193e86d8436ca1b690cfa0cfe034001b700d2006c5037081a340d660d7f036884b400c56862103100196930b0040e421f021f808c0058c42ac97358203011e4bd441b8d1b9c86e406e7839fc0eaa412a09a840560db4868006bf81b440c5c862b4310858c8242a194125ae0483424222378083c17a84250811e8306e85e8030b05eb0193e93e0289114460cb51825431b0601c193c982d4310018ad0da28680035004d3832821969191e86dd467f0dae82f4017a8b5a45f28c0e4327d30028db7420f170b8a5b0543859f258250e70902920cd17ee03c2a1e2c0f00078203c203c381e1e878903c084b5c2552048342422103908f0047203c322d78159c0b7e2ffb06d8436d219f40d0006dc036893de864fa17b50db28cfe0d970b9f42ae82db822b805ca473fa1d050dc80dcf073b81d100e5805a845e7217f42bb412150ca097df428f028f80a8686b14359a19f40d00067c034a81a80081c95ac09090485496b84aa4090684844207220dc11bc17a84250811810d16868d468f219f40d000684036e01b680da613de193f0485421f021f810fe048b075fa11810d16868d433e81a000db806da09e80c9f82c7016343f441640163e1fa21dbe85940ee904854bc385ec909165d7a2f4c97af0bc4840e820f05ea81adc58420bd00c2e29f7067d2b25098e191f048549ba848c8242a5e89091212d70909159d03282327d0c6c05e80bc5a162c09088693434aa19f40d0006dc0368818ad0c40065a4242a19410a3c0a3e029001220bbdc15cd243418ba0cf897520cfd058909e2248682b9c1b8d1b9c86e406e7837fc235e84762ef9044c0296893f833e01a241a9e0d6e036b010392ec40c9e464fa17a017ae17664bb1812090d288cfe03428343c0d4c0420426e888f8275227590c42115a143e323e0db48db6434001a08acb4121525521375096b84f0910fc087f020101018121e13e00ba70484833e833f80d720d6f27c31749433e8347c0db013dd193f065046b701b7027a0065a464fa18580db286da46db233f80d000682034801b140dc206d106bb84f1027c4047442da8293c333419410c4010b148af865a832825bc9096a04b607ab03d5c0f6607b547b703dbc1eec04040407012c42e12170c064fa12110d268694434aa19f419fc068003448353c0db806b603688157127880c6e094c94a8833e8d9f86dba1a101a5c1212090a846e0b29219f41a5e0d4f0b7b21b651b6e8cfe034201ad81a5c055c4241a11c009188535025090af864fa18d4165e161a0f6306504b77a1964a1e45b59107c1652433e819f01a9e0d8e0207242c40bba84cc0b6d0520d2d641482064fa18ad165e06d042ae233f835b412150ca08a3e029009d68242a19412d7a851e051f028fc0a400488024481954195c153a4abb219f41a7c06b906cf81b6027880c9e4aa2230f8189c16170899057289ffa30f8b59c12150816046a046b012281e7c07a229151241193f12ee090906d8436d219f40d000d2f0a4101b4428ca18ae0b16163642a98599cb51420f8083a0484492104648242a5a542d16887e043f8122c0eec077908cba598d0d1a8c3e092b949e82008114824889246434621a3519fc0680035b01b68b28419412ce60c9e464fa18c02cec04844349a1a550cfa068006c701b700da2062d4317240d00c2010b1433003d5832d4121508d4083e2ca90485436d236dd0d0006840346834b808c8848342422107411ac595217ac05e9064fa4920317412150812087e043f8122c0eec119749f001a2d1a3c867d0342036380db806d321a1164e433e81ad40db0055c45978c9f8242a19f01a5e040e47ab058fc193e8b2f02ae21ad919fc068c082b81191092c1232090a86d9436d233f80d0006b603468157120ae496e090a925a42b9a21f80d748d7646bba33f80d000682068781a340d6606d1034b011910c5a862e424221258106e044844db813a42a1c327917ee86d8433e86cc85b7016b0b04c34f826941004b01c1a590d0406a109a708cf4234211689e64134d0d4086a2434001a100da206bc2b2911b2459f2373c39d4373820d420f8242419f469f417751b1c8d8f433e833f80d2606b5036c036b80ab88c9e464fa2cbc090488f6191f15c74a97214c82bb615af467f0363c0bba90b10af0815c50bf20bf602b1832790db0867d03448353ca5441ae51aee867d034101a440d2c56b62b9a0571435ca35dd0cfa068206a7836380d2c05dd48588120d0998042a13af056402170177509068d8e433e86938ad5a14c82b7695be46c7219f40d2606b90980848382eea42c40ac854022b5e8cfe06c781775216214524315a19f40da28691034001a54ad6c1a480d2808f70907041e09a7153a433e81ae41b3e145209e2017751b1e8cfe0354035bc2a8e15c608e404710c7b06d8436d236d90cfa06800341035b80da20d7702b8a4f102b3434f8269c327d17ae134e0802158246a7a1aa50cfa0680035c81b601abc0daf02b8a32792340323e2a8c0571435d235dd19fc0682034801a581b6c0c9f431c818e0ab1c558917ac055902f602ad8193e86d8436ca36dd0cfa0cfe0342019f01a9e06900356034b8081c8501023a154e8a9d219f40d260d57035a81b500db01452064fa17751b1e86ca467f01a100d5006830aa5810390ab88b2f0241210a8085a13aa107c083f02ad0140031ec15990858085e09d5153b02eea4f6d1b1e8cfe034501aa008ac842b13ad05fa09a5068906a7836380bba90b1027622759099805fa022b2327924904f122a3c867d06a7836382a4205dd4858815c513ac8d7742fd01a081b6c327a0bba90b105fb09d6835c8367c0db013c4064f2327d0bd0057142fc817751b1e8cfe0345015cd189c13db42160456829b018800c5686d2434101ad02a1c19410d4686a5433e81a081b3e0dbe2535062b4a6e86d18328219880a520c9f426a21b610cfa1a8e197c85b905bf05cd8328a37dd1bfc86e4037503abc1d5c1006065f216e466b447c837a419411a5e869a433e81a101b3e06d806df818ad193e86200331065a8340035d82b8c1001090c94cd437201bcc08d088cf42250116808b00494420d21bf51b9e373a297a121a0ae28d76435e21a000d0806d1035104410315c40182a8c1af10d0806a209a70c8f193d067d069f04d086fb81c10092885c2022d04ad8226016e849fc14c847bc343c1a6c06a6024d21374447436d90d0406a109a10485429a814f00918892f0ccd048544eba27590948115a187c149e436c219f41a9e04c813af0650464f2327d0bf4064304eba353d0d50867d067f051490dba4b620ca0867c467fa19f40d0006d80a2921b7896dc4bc82414520d17dc0c9e46dba1a101a5c120e25dc120e0ca0867c069781b700dc4146509770121125b68485432821b650db48db6467f01a000d0406b60359835dc260a048c42510128c0a868664032d2190c66fc12882a1c121517de0bee064f21b651b6c8db7467f01a080d0806b606bb834b80ae28484441f04c14081c847909190d9f036c018ad17dc327a0ca094450315a2fb80c3a0c9e432d21b610cfa1b720ca08d9f4368a19f40d0006dc036d019690c86327a090a8650460f818400c220776079f017440c568d9f436821b450cfa0cfe0340019f01a5e0d4f035b01a541aec0483424224c14091884a2025084ec8328219f119fe867d03400367c0db006de0315a32790cd8196a0ca09277433e81b700cb48483434aa34b90d0006840368836dc0c56866c193d04854697835b8091884a202a1a1acd0d000d76269f04854328217751b1c86c84365219f40d000684034981ac40d6a06b9036a01b600d320683064fa120d0908930502462128808f2054342072198813fc04720c7b055902b30571829b018809edc4a70328418e00c7211d209d88d4f4354219f419fc0d9f036c0363c0c568c9f42f405dd8328217a00c6c13cb0cb5044c092905360310018ad09d88d9f433e8d4f823a0481831081624316c12150906848449d2219f41adc0d8e036e01775275e86d9436d236d919fc0680034101b840d660d7726a90650464fa17a017ac0636032d218800c5686d14340035d895e412150ca08d5f035881ae41b3e06d4036c04b21193e890e029a811e40a86840e44ff0198808e4083e0295a18f50ae685714617016240acc862b46b7a188019fc06dd0cb5078b03c103c381e1e8789075f83bfc0f02078303c401e280efc12f2099a84aa416fc4daa0ca08d2f434ca1a690cfa068003420367c0db006c806df929e8242a120d09088478023704d310db086d9436d236d90cfa0cfe034001a081a5e0d6e06c701b700dc206b306bb8177525a0048c423c81039107c057342b8a16242b343279193e8642031a84d0d0cfa0d8e02eea18e097cc1ae4259084790207211c8107c078642b8a2db80b580562059f216a1233a1ce20ba00c3e097202df809068484423704c9d0cf88cff433e81a000db006de26010485498e219f40d6a06b9036c04c14193c848c42fc811e4978412150d460d4f036e04c010db286da46db233f80d000682035b01acc0da20d770315a4c140918853502508150d09d884d909a908de0238010390ab8042e0ae30650464f2327d0c860635032d231b80f0c8b6e02d604570167c85ca485e8739896ba30f897741039107c15c60ca08693434aa34b90cfa0680034201b700da20db725b906504697a1a690cfa068406cf81b601b7e062b464f2327d0c8606600cb506934925a34b9250e868402f4036dc64fc12150ca0892e04978150d0a6c065a431b120a834981ac40d6a06b9036c0327d25728680035c01b200bba8bd602b9a15c50b1249c2090a8650434c81b780918848444970237808e005434207214d8085c065a42b8a18d82ae419410cf88cff4341a19f40d00068406cf81b600dbc06ca064fa17750bd006360315a188032d412190ca2872e472f21b900dcc0df7038201d4c0e8010660803017350b7405b9024a244bc65f419410d2686954697219f40d00068406c701b700da20db702eea18ad193e8620031b065a83498483834006c8833e81a001b1c06dc036891338217056685cfa15b010dc8601161f0b9f42f9126583060182c3f6417750c70327e0be8335a0c480b0f42d20676830d0130427142b582d3433fc0d4010be081d04700919058b0922248f42b9c1a0036d4162c213e10ac0856a1a2d1a3c867d0342036380db806d3226705dd433e8d8e8315a485036d41868271c4911248412120b16118e0c4419da24781a56247e134e0c9a86a143410db686bb21a00346c19f436c419450c4c455e186c335a0d0006a009a50742173d04a808cb0b9e42dc920b85cfa17f40bf819da0ca28df746ff21b900dd40e4e073f83ab80aa28b9e42e7216e48e8c1219095811d042a8a16e40e528b9e437507438368a1a006bb41708256c134d0c5c86a0434006d188f881d4d1d5c86e4037501bcc1bfc46b2205212520b8232fa0c2c199a090c86514379a1bd90dc806e806fb81d4c0e840494465f2170c2e7415c909a486bc434206a2820022e7d0aac0aaf02dd02e7922d415f20dcc397a0800854b080321f980ea6875542dd01b901b9e06f306ff8373808d088ce449fa10c00844106a090c865148e402e790b9c85b908e8012511bee8dfe437201ba81c9c0eae02a8a19d465f412190ca285c30256032f90aa2875343720e4e88df048688e2048682dc8170c65f41bd40dfa07410467212510956173a1cfe874243a1a1b900dd006ea06fb81bd80e5204944467212a82a8c1d040eaa1006173d0486437a81bf42014233a0a16871c438f21b901b9e0e1e038a01358270412150a8684a211ff085e02170510873fa1b9073bc1e311fdc059005bf02db88ae41215087c087e08c304644231a10f408860452022a016a822c684b4025a83d5c0f6607b547b703dbc0f740baf03d8a45dc22d2867d036e045e90da28680035004d18328240d0216418ba0c2a058e05b7045a50cfa0d6e02b3015c116fc055808ae02bf90b9490bd1cbd0d3e09a30650432d21b710cfa06cd0c31114508a58453822ba42b60d9086800dbd0b570f4d055008032172d0ea686e41cff0669186f06504328a18700c400b0f432d21704197e32fa0ca0867c48a410ac8328234bd213e867d060f8184080d41e880ba405d6089c810390cf8867e433e833f80d6a0d6f02ae10ee820e842890ae0869848178566829b09d6881a10bb82eea1599205e363e14ee12b6200a1216090a86504345a1a310d1a8d1e433e833f80d000684033e034bc0d460d4f06b701af40d7c06c606c701b701a6c06a6036281b380d4006d3081a0434021a28bb7065781e880ba405d60329843b009189103429e814f80c5a89cf09a510ed02072111021f4855a02b8216f80acc8579206310f5487ba14a030c416d011bc126a0c5c862c42a00188421dc883e02da049a82b30570822910c58242a24380a6a04530873210048674103921ba86210316218b509d88541026a21360269c15980ae0841d041f8134d09a28541053f018b90c5a861842731007882610bb820481de485dc12150ca0848c429a8114c215e040e485da32bc217e062e44c78134509d484d809a9054104c784d2837307408371841a8328242d90c2010b1481b065a8328218b10c5a8c1f033c065a832821840848412d4096c13aa214440ea0ca0867c467fa1a0d0cfa068003420367c0dbc06ca212b0485482b0415c246419411a5e8699434d219f40d00068406cf81b201b7e1034032d219e0206c062d461f05dd835ca1ae91aec86bc433e833f80d000684033e034bc1b1c06dc036701a340da206a2081a041550804040302020415820ae10590831a41ac0c5c862d42f5106d8242a1f3424642df816dc172e0b84125209a284e808c70541023221070269c17080b741252090c895e025804948242a12310ca08f9e032a81775187c062c42322111430c412152090194208a6118e088811922086104d420583cf80f44103942eea19e082244125096804b509a310060b9d10472075065809190485421f021f8231430f8316c12150ca085d102e901750206c1039081d2122c32d440c8207412150ca0848a0cb50678030b062e867781880316c1148231c188408a8160219fc35be16dc058e173d0ab60ae70cfe0da104d413ad06e41bef05dd420721b290d081a0e0dea06fd03a0811a1119e848642e722e790956093e09290d9f0c59051a030584d38527828bc2a1c13c82754194109e6100e032d214d80c4013b6185e0529137d06fd0467a116824a41251115c106a09e6137220021946081c848c467fa1a0034cc19e819ec32fa

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13668 17763 == neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13668 17763 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 6, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 27 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 2 (by decide))), (sz.lift (by decide) (m.bitC 27 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| pos 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b45 : f 45 = false) (b48 : f 48 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 47, 65, 76, 86, 90, 96, 99, 113, 152, 168, 193, 205, 207, 215, 248] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| pos 45 ||| pos 48 ||| neg 49 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b23 b32 b38 b43 b45 b48 b49 b56 b76 b84 b96 b102 b103 b107 b124

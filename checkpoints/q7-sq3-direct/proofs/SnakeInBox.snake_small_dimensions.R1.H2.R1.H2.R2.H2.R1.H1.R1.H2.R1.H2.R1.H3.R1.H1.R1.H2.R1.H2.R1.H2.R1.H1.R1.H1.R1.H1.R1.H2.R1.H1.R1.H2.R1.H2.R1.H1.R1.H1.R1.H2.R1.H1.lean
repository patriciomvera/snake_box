import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 90719709601923) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 110512261111943) (leaf 110512261111941)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 25840603766799) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1187857) (leaf 44531361898509)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011296305306026116) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 100615985488007)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))) (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 6107160603) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 10671579275) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128104984289447) (leaf 128104447402121))) (.fork (leaf 128104984289445) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 34637770711055))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 1450033) (.fork (leaf 35737416622097) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (leaf 106114751766697)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996995749) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702859460773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 8657575993) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 1630279))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 57730333810761)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 120410416455883)) (.fork (leaf 113813212455051) (.fork (leaf 138430640403998419151503498) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 130305886871693))) (.fork (leaf 130306960629957) (.fork (leaf 130306960629901) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 101553901350691461298487368) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 132506252353743)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 64327672045651) (leaf 64327135158341))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 65426781003799) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664121374) (leaf 140202833862863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 144474900589715786290544798) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025179297) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 16309330147) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (leaf 66527500738633)) (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 1941613) (.fork (leaf 68726792429613) (leaf 110016824881924623630630988)))))) (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (leaf 140203773452495) (.fork (leaf 149311710749391465442230446) (leaf 149311710744885116767158446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507192107185)) (.fork (leaf 132507192074417) (.fork (leaf 141303419347177) (leaf 132507057856689)))) (.fork (.fork (leaf 149916247450678124604948656) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 151125025727869210456785108)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672183))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 140204310323383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 136905775456441) (.fork (leaf 136905775325369) (leaf 136905641238745)))))) (.fork (.fork (.fork (.fork (leaf 136905641107641) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 70926889607285) (leaf 70926889607277)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732019293)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023808577))) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485))) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4276487)))))) (.fork (.fork (.fork (.fork (leaf 4309255) (leaf 4292877)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227393) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4325719)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))))) (.fork (.fork (.fork (.fork (leaf 4292975) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4424069) (leaf 4407687)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4538783)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4407731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 4522495) (.fork (leaf 4555263) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))) (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 745483)))) (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995)))))) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 98967321215016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 113261241024556)))) (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 113261912113206) (.fork (leaf 12214558774) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 745539)))) (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 136353267253326) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 37850546188) (.fork (leaf 38521847846) (leaf 38924746820))))) (.fork (.fork (.fork (leaf 39058980934) (leaf 39730249820)) (.fork (leaf 40267268206) (.fork (leaf 40401535092) (leaf 5046837)))) (.fork (.fork (leaf 5128809) (.fork (leaf 5210739) (leaf 5292669))) (.fork (leaf 5374599) (.fork (leaf 44834103871) (leaf 5554845)))))) (.fork (.fork (.fork (.fork (leaf 5636775) (leaf 46981849669)) (.fork (leaf 47787254343) (.fork (leaf 5915337) (leaf 5997267)))) (.fork (.fork (leaf 6079197) (leaf 6161127)) (.fork (leaf 6243057) (.fork (leaf 51277341265) (leaf 6324987))))) (.fork (.fork (.fork (leaf 6341373) (leaf 6406917)) (.fork (leaf 6423303) (.fork (leaf 6488847) (leaf 6505233)))) (.fork (.fork (leaf 53962023513) (.fork (leaf 6513241) (leaf 6595163))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ff81ffc0fff28bf18325909607da07db03edd0fb80fba0717038bc1cde073803aa01d540f380f3a03d703d781f3c0f9fc14707fe07ff182fcc16e8500072b01d240f280f3a6e1e87a183ff03ff80e6a0752079b01eb01f3edc3d0fa907fe07ff03ffca2fc60a103ed03ed81f6e87dc07dd038b81c5e0e6f039c01d500eaa079c03d703d781f3c0f875db50fbb83ff03ffcb8865c6e304a15dc41c6e071c039e039e81f7c07c66cd9609187ff81d39b8f570be0a328b16430b21ff81ffe57712d8921f880eb407a007b303d9c1f4e07de03e3370bd159e0adf03df22698a3520ed644ff976c8b49ada8602908149009aa077843e637b40be6e8afb02c282bfcbff86035702b8796d09f0078442fa02f9c189c86f646f7237bd8bd4869e069f81a84090206b006ad01b140dc4600e166d08d7430b21ff80caa8656465721914191c06480322019640cbc0d2e064d032e80cd21839301d22368090208ae043f8bd418bd405320627220d917ce093e0f0908d76c0ba11d5088c046112350400423622c590c2c861246f32379d0d3c0d3f03560356c0d8806e0037b01ac409008c4e424081758166ce00e432aa1959195cd8174322832380c9004020223011840c880659032f034b8197406690c1c824697a84235d0ffc1f2e0f2da3c7d146c09662e7d013c908ea88bb0232232d9119e883e032401160191e412a080088d74236218550c2c87fe05f701830bf7686e04370a1b891b8e869e069f81a841a8e06b00355036780db00dd606af037bc1a8c0480462721204189e5fc10f970796d1e3e851e051b01800b9f40bbe023aa19650cb48cb6465ba1914191c0648064b819480d380c8f034c973f80c3c88cf463721184176c040a443f45fc832ab605d0c8a05390230833f85674235d0b148b166fd1a19550cac86450647019380cb20685064d17c6808eaaf504240822b810fe05322fc8020d9166c84a002d40b26858b21ff83e5c1e5b478fa28d809f0060003c222cd9166e04a62fc837e39117e5cfa4467a1ac908a8cdfe0c2cc5ea28890401446ba11b10b148b16430b345f809020475432ca1969196c864506470192019de0cfa034101a4419fe0c8f068702c990a70463a4563a10580a640458043f015098c7a8b5702d48313c189c86f646f7237bd0d3c0d3f0350835d80d840dd60350154a5139e8bbe020aa276c121c07ea4260a3f390fcc8ffa042703f5d1fee07e843f621fe81fb487f807eda1fb91fbc8fdf43f8216941f9e87f143f923f991fce87f443faa1fd91fdc0fef43f4a1fe515740ff647eb23fec3fe42c590c2c87fe0a2197b90be16df280f97179ad1e3e90e345ff818001b74944a166d08d7432aa19140c88064e032c81a14be34159557a8211d59b3204580240de9c846ba1629162c87fe046d022fc111c5817429c8211d0960095e059323c7d166e681e0ffc061245eb97b840f0884f8022c8283c3cb68655432b232b9195e86450647019200c94064403270196419ac0cda0342834b819740669066f060e40cf404de44dfa1361127c186102310bd41209496c1044714c18236237992e421bd208d88b16430b217d017ce0b366f6a91f04189c8480437b25a70871c11b10bbc063c4b4fa4b986fb4235d08d88b1643ff0245808ec05802f001794808ea88ae043f979fcbd381f2e0f2da233d1e3e8a36027c022ec08c207846f55818490be80b3642d4025988bc6b1d6432401b192b3286a1022201ad0248c37990de8869e0350835980d880daf037b01b78092284f24587a12a815ec4ed3986f0615430b21ff80caa865657a8377050c8a0c8e020b014c80af00579069703268161ec5ea030f220d91b768632024d024f81a7e0c4e43c22355c1b0c0be78de307fe0306179ad0cacaf506ee0a3238082c053202bc03268161e883646dda1268127c0d3f03c22355c1b0d1bc608028b16430b21ff83e5c1e5b478fa13e017fe060003c222cd9094c05d60627237b98bd4c57a469f820581b3c06d806eb029ec177cbefa0b148b16430b21ff80cb2865a465b21914191c064803290195419fe068406930323c1a1c1f2e0f2da3c7d09f007846f18a2ffc0c000b36459b81298164c8538231d210588af451120b1486166f078233d08a804580825220f80a72463a059322cdcbc328be72f0ea18c8189c86f6434f01ba02ec43ff8a2fc0afe02ff0ace8200a18491bcc8de7434f034fc1a760d86020aa12944e7c1001162c88bb02308102910fc45fc4226216a008880b364248a17d01acc98eb0c25058a430aa18590ffc0ffe037021b850dc48dc7434f034fc0d420d4706dd037981ace06c5036c037d81bde0d460587a15e015ec0c4e4319177043e5c1e5b478fa1478146c051c05ff973c50c24863c45eb977090cb2865a465b232dd0c8a0c8e03240325c0d340cff0342034380d320afe030f231690b380b26429c02d5c0b544ed32e710aceae7408d7832aa19592b2aaf50432283238088c0458043f019640cbc0d2e065d1605d89f2121a11ae8519458b21ff80b6c0c1f0306817180b820b36437021b850dc48dc646e3a1a781a7e06a103510351c0d6006c20365036e80d540d67036281b241b3c06d806eb037d81abc0def0360835184f765c9143e6374c90caa86564657232bd0c8a0c8e0324019280c88064e032c819780d0a0d2e064d032e80cc00669068d8329c19ce067a2ea9013681e3e84f6023117560ba928524026a812f8949887784272828dc0f0884592eaf2245808eaaf50443f814caa62c235d08d884804a21a120415f73b56baa68519430b21600145e5ab6acd0510e11ae846c428cb74f0ba928511028b01201619e510e0a328616452ba283845c60c4e457f8510d161e863c448b015e00bb5734e0a3287fe02908135412f4077844efb13e4aa7c89b609b3051943ff07cb83cb68f1f451b013e00f08dd2142908149012f404be18eb2273d11760454119f0400446ba11b10c2c87fe2e4a81de1b9e20c4e462782bd845c605ce0587a2bec0b00048045df01204b9f40475432ca32d90c8a064803260323cb9fc08cf423081029b97e8532043f0126841b4115008b03b13441f104a845f82238123488cf432f211500c8a048a432931e4846ba146515fe0a2e0a21a18f1122c05da2e70811d5b93e88ae02550233d9da608bb092304004200a1969196c8c8e03240335c191e16cb276981345092284460463d725846ba19550cac86450647019100cb20cce066b01a1419740475445701219112e087f021f0261c209496c1133f0400446ba16290ffc0ffe07ff945f83cb6851c027c01e11139e84540467a22fc08ea8659465b219140c900668067d01a080d220c8f02bd010290a64087e02b0b18f5167e265a11ae8519457f828b82886b1d6448b022ec08ea88ae119f0519430b22ebcb5ccc9d2b9025c894677a19e50c8a064803220329e6cec10010b148a864543a14e00a72053102991813832ca32d90c8a06480329033bc191f31aa0ffc0fff049381c001c8c0749074b81d390ea40eae03aca2ade877d45f810b45c342e24b70f1159e5c612e3223aed15bf12fe0ffc5b89455bdc5da8bf01d0115be08661cbf5c3628bf1714c982c8500038403cec0f4aa8ce42e44fc3828cb45f81c2e079407af83dbd49488adf02e4026ba048c3ffc0f88073103a703cbc0f512fd60ffc073e075b83d180f6a0fc6660b5771ae17a2168b8685b8d439a81d481e6c07ac982d0b96039d03ab80f3c07b097eb07fe2e15a3ab8aee23efa0a3287fe28bf1705d124e0700072301d241d2e075203aca3aedb71c0ab719ce8f9a8b3781dbc030a2293a88941ff8aee25b1243f1038dc0e38073c073d01d680f4007a107b303d9c1f4e07d403ef16e38b3740519458b21ff8673a59bc2dd536fd909a404d4076b227fcb3e48c2645af0171859b414650ffc5bbc03df339dcb4f40ed66d43018450c28994645f70279c13fc09fb035081e111e3e86d203790162908c4045902b50233d9ce80655432b232b9195e86450647019200c940644032c819c019fc0d07064d033ec1a0c0ce7033296f1d0b504c8bb457058a458b23ff8166c8c07459b89a350c640b2645378256c86642c5914fc5bb0030a2309916bc0b3642e316eb54f76cfcd5ba28d5b828ca293c13fe194667e6a1a846a7414650ffc5b9144f38293c13fe09fe04fd865191dac8784478fa1a8409a806a0036901ff8b72a06116d3d0eb103df41ff80c1c498020e887be858b218512534309a17af6d2e0ffc5b87039e01d640f400f66982d0ab72dae96db0b6de5b772dbe96de90a000e5603ca4c1682270395c0e5d305a673a3e6a2cde5b7482960396c1e4f305aa2fc4f3b2db481d000f4b305a0dfc070a0386cc16839101d280e99305a0a329dbc2a05865190d4206a003690377c91ae540a0caba26ba268545f8124e0700072301d241d2e0ebb59ce966f03b78512d2a0582e9c4bf8990f565e21a841bbf502a0800851942c521ff81ffc517e2d922249c09280495049701c001c8c0749074b81d510eb28ebb455b966f0673a3e6a0ede1502c134c51124527026b8184e8ba703a122fb832e69ec30747213d40a24096f4b5a84ea87ff16c49b62cd77103ed01f701c5c0e2f073781ce00eaa079c079d01ebad8141ff80fc40f6603ef5b0d83ff03ff8a2fc0fc76bb88fbb83ff03ff8b6000fb74717038bc1cde073803aa81e701e740f5e07cf3b6a858b21ff8aee20e37038e01cf01cf4075a03d001e841ece0fa72d42b6b95168c5aef426a5aec858b21ff8b5d00ed642e082cd9b364ce7609f40adb5f3b0a2e189d07fe2d43166c80a32858a43ff166f0673a1946435096a681dac89ff2cf92309d09a40521026a82fb80ef085682d59a2cdc0be8078445078116409f01bd6432aa1959195c86450647019200c880659066d019c00d0a0d2e065d019a419bc183905932137909b0846204af84ec82c522c590ffc0b364c86816a00c000f1f43e6266b11b74869e037b08b7117ce0784427a0283c08b21e5b673a01959164c8c8e049f956a828ca1ff809a85a9144f3827f813f607845d620f1f830b21ff8184e87cc4cd6236e90d3c06f62cfc82c590ffd67feb4f814660ffc07be6420939dcb378339d076b21350b4f569e6149e0529b49b4845162d04fa2d3b16900613c14650ffc09fe04fd81e111e3e845902c523ff808c4056a0467339d00caa86564657232bd0c8a0c8e0324019280c8806590338033f81a0e0c9a067d8341819ce0665198502c9912b60bfb025ca13b116ac0a26051382bf856741ff8b3e40ed6426a168940f7cc841056f966f0673a06144613a2f5c162c84fa02b50796d0caa86564657232bd0c8a0c8e0324019280c88065903428326819f60d06067381994b0e0858a43ff016a00c000b2659850f1fa8d482c590c2c87fe2d07b68314f768d5b46af2357d09f441d1034f01a841a8e0f1f46f301b880df20c2745ff81802cdcc1ff80c28d9b2b37907fe03e633478162c87fe2cde066b1673a0c2746dd21a780dec59fb059b218001e3e84f583a3061643ff017d017cc07844627227bc17fe41d11e3f0401458b218590ffc59b8273b81ef9b374339d2cde01851184e87cc6ce406519335886a106dd235bc0d7406bc02b401a780dec59d2459382f98169c0c4e44bfa261917fe7b16162c8616459b216a017fc0b670627225fd6db80c4fb0ad0519430b212484f768d5f46a381be4b37e0c5b189d0616431c031bca424379954ae1bd20ffd66ca75422cda0ffc0acf056f81ef9134c59b1668f07cc8200a1465162c861643ff01f31b0de58822c9ea16a0164e595f062721bd91bdc8def437ca1a781a7e06a106a3835d80d940dba037401bb81bcc06c9036c01a801abe59810309216c016ce06001b6e03c7d082a9f2f5b4d359280b0a058003bc317a90a30050e14af051942fb365d50b0a058022f52143014ae851844b3025fd128c176208d8851943ff0438c090089162cb3a271c128c0a5743bc21458ac941f2e1e3f0b1644bfa2619095405b20ada2259c082c5a5a0a328aff02ef02ff829088916051785a7d0c7896ac034f037d91bee86fc4365036e80ddc0de6069f81a840d440a574587a18491a7c06e1037301b640bec89c70834212a82b6884162c830401428ca2c590c2cd8f8059b21b810dc286e246e3a1a781a7e06a106a3835d80d9406ee06f301ae40d8a06d806fb037bc1a8c0c4e457f8510d122c0a2f052bb64680c248c6f1b4d057a5d8b41001080288d7428ca1ff80c1805f644e3818f1142e04e104bfa26190bb40778425501098082a84b5420b013c15e96af50045d828d8119e88ae023aa1969196c8c8e03240335c191eec1a0c2c8b372c091637d1aec86bc46bd21a780d4206a20367036bc0dec06de037a8313915fe17244587a2c590c2c85a4054d0184918ded93208028519458b218590ffc089604bfa26190954042602d202eb80ef0d8ad062721bd91bdc8def434f034fc0d4206a60361036380d940de6035c81a8010dc8612425aa1058106e09db02770273814ae87844288213e009021e5b57a5a1955ac94d817445f822380c8a053828370519457f962790d3c06b8025aa2ffc145c169f430921bd10d4206de0871952e6c48c18590ffc089603530379810dc8612420b031bc17fe1484478fa245abbd4100508d88d3b06ad81b381b5e041542402da1c154c8aa7420b024589da68a365e970519458b21859092427bb42c315de51ab68d5f4a2181a781a8e0de6037c8313918de05de03092169059b41465162c8616461f0313c15ec5854424909eed0b0c577946ada51202e481443034f02cd90d6c0de602d4016c80b60097f5b6e01849afe20be709530400446ba11b10a328b16430b21ff8112c57f302e701758175e0c5b031802cd90ef086e04370a1b890d3c0d3f035081a980d6c0d76036101b281b740de603788357814ae8b0f430921240180e84ee04ed0120112feb6dc026135c8d09cc8481024d021b908a8083e2c0b8796d119e851c045f811d50cb28cb64322819200cd00c8f405b08d7432aa4bdd0c8a088e7c5f058a43ff01268094804a603bc21e11141e04f8022c8796d0caa8656465721914191c06480322019380cb20cda0342832e80cd20cde068d8329c164c89ba4cca2257c26c416a0175f5f6a0b1487fe07ff03ffc128c0784427c011643cb68655432b21914191c0685066f033ec1a0c0b266bbb214c40be2050802bd0561828ca18590ffc07786bc721a781a760d5b036201b20af3405ce062d818c0af8086bc46bd25ad10d4206a202c0036580dea0a5743092180028c4100508d8851943ff1592812feb6dc02612796d3e5c049a020aa147009f00f1f421281e110c0004f142792184909c4051606f3a12011a7e06b10245221ec132c86684334a19a90c8a0c8e032401910194d17f2080287fe04b30259c1e3e84154f97a1448082c564a5b7b22becb5a435d80d940dba06f302c3d0b000519430b21ff818b6063003092295d0c000518478fa1b253e5e8d3f069f564a827b1615828ca12480b0c52120ffc049a04a301e110be284c20a328fff2a4fa12d8135c576a455b9eb9823623ffca2fc56a22bad95d3d0872047e047f01bf80e22871a071b038f8ad821c8208d88fff28bf0113811f408fb06fd81cc91cec0e77073f95b043a0c3ffca2fc18ed2ba1a1c301cb6079503d4a3d6c0f620f6e2b6087b88236214650c2cd17e2b5735b7111fe05000282014140a0c0709072b03a580f280f3707a381e9011de08f60310831180f4c89ff02e402698adca0f2e6b908442eb80c1055082c102a6db804a912ff0b16459381e69177405e446eba1bb11bb4869e069f81a841a7606e00372037780d7806f42b2681851184e878845f707cbd08c404f6032aa19140a240cda03380275943d226be08028b1642f22174832bc0b36437021b851b8e869e069f8351c1aec06c206f301b140de20d46030a2309d0bec8c074be4af49d12ee04260272220dc20ac2c596a3234f802f2217540ba40edf459b216c9be6c14650c2cd17e2b69a18900fca89ff02e415140c78c1465a2fc56cc2b6321c880e6a56c70e81051968bf037fc0e280e3f44ffcedfa8bf15b011d4e0eaf03af21721693d45f8ad7685c8080c21f659cec1465a2fc56b343ecb3b3d13fe06de4cb08dbe828cb45f85944cedf44ff87e187ff81f081f0c07c407c703e3c0e200731074f03cbc0f3007a83c47051947ff945f8159e55d103e103e180f8807c507c703e3c0e200711039881cc81d3c0f2f03cc01ea00f5207c844ff8172015be1e966b43a269eb42c3ffcacce0ee643e0a2c590c2c9999458b218591bae8dda46eda1a780d4206a206ad81b380da806e0037b01af01b2e1c66054b158d4166cbb0b5c1581750189c8c773cd70aff0a310fff026281f0598ca0b1647ff958c11bae8dda434f01a840d9c06d4037001b900dec06bc037a02a58ac6a0b3642d402ee8ac941f2e078ba180012cc10680c25058a432aa1959195c86450647019200c88064e032c81a1419340ca72aa282c99089885310447011188d9645db5ea10b16430b22c9c6d0e309998ad0401458b218591ffe05e442ed02ee81776560942d2016980ba20c4e437b237b90d3c0d3f06bb01b081bcc06f104bfa26190c2484aa02130301d082a89db020b020dc139c0eff427c0796d5e968655428a01915d84c10050a328b16430b22258166c9a52037021b850dc4869e069f81a841a9e06b006bb01b281b7406e806f301bc41abc05d943092719818be06300603a2c3d14ae8afb02c00144409dc105b5b6e025fd09020415444381268107c048a422a15765111c08bf120108cf846ba11d5204e86594299021f8106c86450c990401423622c590c2cd17e2ad6a15d815dc0aef038b03a9c1eb60fa607d7811e011ee07d942e402b7c0baa07ca5bfe01748166c86e04370a1a781a7e0d4f06cd01b580d540d9e036c0d60d102cd60608d8d17e2ad2211f80e340e36071f01c8115bf05fa31da046c428ca2c590c2cd17e2a93a14000a080505028301c241cac072c074b01e500f2a0f37079f03d1c0f4808ef047b01884188c07a668dca27fc0b9009a603cd2d8e86c7817be42c30559d0bb405d5076fa17380ba40b36437021b851b8e869e069f8351c1aac0d76036101bb81bcc0d5a036281bc41a8c5561427c013d81df487885b0caf49d2f92860c04bb84e58f2da19550cac8cae4322832380c9006440327019640cbc0cda0697032e80cd20cde0653860e489f255346aa281131132c888e024d0bd4109c88416116f04004200a21f8330a840a4255020f9d8b410010b14c4e40593214c40a8485390205221f808b1176e1df485f6022c81849180e84e81e93a1360095409ba449f3b0982fa01298272d45f8aa3c844e06fd839d81cfe074142e402b7daaed54690e440e5b039f4ed684d3154551bfe070c071dcbc4a8bf15290aa1e07b803f281d7a5dec10010a328b16430b227fc0b900adf2a50b0245098a059902f2817a40bd40bd607a301ed40fac0594059703dfd0c248de646f3a1bd10dea869e069f81a840d4406a906ad81b100d9c0daf0354036181b360dae036f037681af427bb1b43817911f36d4b92a5e8796d0caa8656465721914191c06480322019640cbc0d2e064d032e80cd218392a6202c3da95e058003c32c35508b2083e0205214c810fc093e106d046c457b8161409008aa7448b01110acac13e009ec07866a5c0791854d4210823621465a95e8af702c281201154e8516024704f08200a11b10a328b0f42c0012010a1804e54273220e8841ed60a1d5e07b107dfcc1882e407f01aaec3ffca34c54894269013500e480769076b81da81d9e072503b601d951d0c0702076381d881c0c0ec603b082adca393315231da0fff2a3e237fc0e44074a03a603a791d5e075c074321754a5f41d12162c861647ff945f8a89685e502f4817a80c480625071d838f80e7c0e7f07a301ed41f7e0f8f43f2a1db1156e04fa2a3122b3c15be2f9d1eff05196a28a2e3c1efed459452789eed184c98eb1ab7051947cdb311c184c89fe04fd81e1975881e460c228de6434f0356c4f764c471f370fff2a1e83e180f880f8e038801c440e620732079781e600f5007a90f62076582002235d162cd17e055b947e0a804840902270227c08a006fe072b0396c0e6a0739073d81d010e48b39d0ede017540e4cd40b0ca321a841bbe06f42a050309d0c288bee05d3865cd0be81ec3059b21ca10b500512027a8255813ac86704338a1914191c0cc61cec21a19c13ccf0028cc1465162c8a4e04ff097f144948ba70593adf3a8bf14fe10a580e17038681cb80f280f5f07b7b4acc3d5545f8a7dc0769076d21c940e040ec703b103818a5661d9aa2fc53ae03d281f641c7e07b8039001d040f4c07e103f20ce7409f453cf42db041140f8087ce428cb45f815b653d542949337d177707ea0a32d17e17ce14efc1dec84d69f9f051968bf0ba790baa0529077b265190d4206a0036914ef40f80a4661c2d9313c15b608d66936846a858b326012188d1b44200a66b117740a7706dd215190d3c053502a6036bc6c9610560a32d2b629d0a1c300e1c0e5e03ca83d6c0f620f4f45c78b93d9086ba7a080088d742c521ff8a2fc5386443b021dc0e300e3a0be121949194e84fa02ea819140c900e07466b01a140cc80d170d033041c0b7885a90256099f82c5218550ffc0ffe07ff945f8a6e48b9702e602e681874058c02c7013e80baa0eee6121a16f11a2cb9ec1a2f046c430b34c190a0005040282814180e580f470477818841e5c84fa05c7814650ad4533f29a9a27f813f60efa43c42175408b20edf699122359126c095b0657a79f44b7c174808028b16459b21b810d3c0d56035b01b080da006ee06f3017540c2885f66984214d40a90841c041b84e482d401629a6441e5b432aa1959195c8caf5c26a1914191c06480325012a80c88065903428326819f60d06067381994164cb2f4198501e210c000c27662809df828ca162913fc09fb077d21e2108b24e74046b22c990caa86564657232bd0be206450647019200c940644032c8326819f60d06067381995985422dc129e1392a6068716295707ca828cb4b60a5f28e7e039822e3c5d3c84d60727215aa2a7c15a8a5e88b8f0ede2387d9cec1465162c8616574f214a4149c52da19ce94acc328c86a1036901bd00c288c2745d3865cd0be80b3645ff031390dec869e06dd0162534161eea0e3c454f31eb08d7428ca2c590c2ad17e0281028180e140e5703cb2ce74673e8b8f02948293809ac1946476f21a840de806144613a2e9c17dc04fa0cb9a7b0c0be80f0f459b225580b5004ea4839b9d8853f14a8015b74a520a32d2ae19ce876f0a470ba7a08d88b16430b22bb815de08f72767a36e90d3c06a906d781b800ba435e5166d0718071d05f090ca48ca7427d019140c9005d503428199070aa381ea518850003850395c1e4e0f36079d948f03ccc1465a500871a073b03cf80f6207d21f350ce743b7850aa691c0f97a904949f10e3c46b231eb5223693ba39f81e8e07b6a4795269427d0be7011ac846a6937216e03d64b9878db115275d1bae16c198c9b63998b0401423621465a460523c44530229c103e04fa2920216d80b7c1dbc437021b850dc4869e069f81a841b7406b90362837bca48885220527812d05f3809de046b211a90e528956045f01180097299b18d97061642c4a162115ec422e0a32b355426b11ac872741465673a1dbc19aaa14a40a420a4e0cd63311c1b74869e037b4c3d8200a2c590c2c8a5f0298039789840a7bb45d38357d21288d4705ddc7bc83cd03d581f34521d4ede2399d9cec146566aa8529052701358162c84fa073383b9d673a194652330e16c0d421bd61c3aa1bd00f0085a80d068614823622c590c2c8aee057781c581eb608f72767a36e90d3c06a906d781b800ba40b365af287caa8bf02b3ca3d68714039a83cd80f5807d207d701f651d9e8adf17cf0f77a8f3211380dfc0e56072dced6a8f0a1c681cec0f3e03d8cc18a8bf147590872070a038681c780e408e06456f813e85f3a387ea2fc51cc429601c301e4e07b603dc23b1d15be2f9e1e9f51c8039281d88a0321d9aa2fc51be46fd8395c0e5c0e7e03a0a2b7c09f42f9d0e6151bc4384cbc4a8d8946e4a03346daa2fc07a6456f8f2ea8d9a2b7ca2fc1f3aa2fc51a70f8151af42805033a8d6a1e527d1546ac1f34be7aa0328f47027d0be71bfb42b7c3dd43ffca2fc0ae6071381c540e680736075303cdc1eb407d003e881f580f8487d8455b945740a328b16430b2ce743b782e9e429482938328c86a1037a01851184e8ba70cb9a17d0166c8bfe062721bd90d3c0dba0cd607c9828ca18550ffc0ffe07ff81810a2ac8ae6061d8389c0e2a0734039b01d441d4c0f3707ab83d681f3c87d003e883e9d0fac07c2660b0321c156e515e4269026b81d9c856e84af515c680c87c999ce8ce7c9e7c0f76476721352610c10010a32858a43ff03ff81ffe50ee449381250092a049606ff01c000e420e4603a401d241d2e074e43a901d510eac0eae03aca3ad81d6e0c87055b943bc673a3e6a2891a2168a25a513115360a92e25fc4060208a074244338e9a828ca14a4135c194643a121a8410ce06a003691235c74d41465a21c05d50743a2698a22489ae03a1227d812de8cc64332219140c900cd6287a22ddccf24a9b00bc88ba713330e9f82db04060208a0742474d2135013ec096f4663219910cca86450324019280cb20cd606970329c19ce06950c0f02b68182c85d50743b1d461144146509ac42284447014502675406474fc14650b14861543ff03ff81ffe50a342c802e58172e05cc05cd030e80e30071a039c839d81d5e0f3e03d881f480fbc8fbf03ed21f11982c0c87055b827dc134c0519458b218599830339d1f3514298a15485290290826b8328c87694350930d10da40b7707bd23e5d33588dba434f036bc0dec50ae05d381748189ccc37459b22bfc16cc0aa642a60546858b22ee84ccc85d6166d2a6c02f222e9c4ccc3e5e0b6c101821228769828ca16290c2a87fe07ff03ffca0b0859202f281798179c05e8061b838e80e3c0e7b073f01d701e8e07b607d701f800fc487dc47c733058190e0ab704d3027dc0a32d07e44d7013581dae877942b74772a83aa2b3c3cb68658464b81a580c128a37051d506082002ce74673e2e9e679f03df90b6c0ed7456f018291a4e8695434b219140c940c970322019940cb016a5663904ba828ca2b3c63d4c2ca522e816d80f0a84fc6ccb08d7428ca18550ffc0ffe07ff93efd0a000501028102818140e0708038501ca81cae074a079303c9c1e5e8f3603ce21e780f408f46046d8237c0c30061a064382adc9f8a5013280c02698a0642e9e680c8799828ca26b809ac0761476f268050c90066a033601a380d201042443f14084746e8cc64322cfe083ff03ffc16de05ba05db82e7c133c896e09910acf9077051944f3827d86cfe89ae0ec30519430b216d89f924ff603cb21724208a8761437021b8909a809f6034f01a840d940d5e06f789eec48ba323105d381df11e1e8c4e451713fdd09ad0ad264e90ad214fc4ff3641d8799828cace749e7c0761426a027d89fbc84d6076f2e8dd845e8cc64324019140cd4066c03470410910fc100644abc25a828ca18599fa0852213dda1ab91abe8d3f06a3837d80df20ba70627276443ccc1e65174e266685550401444b010e1102c21be159e339d082282b683cb421689f844be6519d086603cb21725467410010a32858a43ff03ff81ffe4f3742960296814b6052e070b81c341cb4072e03a601e500f5087ac03d721ec01ecc87b504038101816360c87055b93e81159e483b0f55339d279d93cf81d8c84d404fb13ded15bc0b7702a1233bd0cf08679433d233d98d6886450647019200c940c97032c833581a5c066006538339c195e069503330607811ac96a5425d2305d868404dc0945051947a724114673e85d50294814840a480a4e03b82651933c886a1032401a800d740d87036301b48195c0680034a1235d9e88056e046b211a908a808bb0200a235d0c2a9f2e045f8c7f10f1288ae02792401908ea8bee0322832dd329a8c97043d81a64303c060945eb82f68139e861e420e0888e3ec41005162c8426025a210550b6863ca0a3289ae080c2d278433010c81e9cce771d8d0400446ba14650ffc0ffe07ff93b41089c089e044f811400dfc0722072b0396c0e6287350737a1ce80e78873e064382adc9e08885a278d9131110cd3ba60a328acf22622219813ee09ae02342397d0caa865842e481914192e2a6c0bff85f54677e86700342834b80d2c09fa0c0f4ee5a77d2135013ec05d50393223390caa9e59432281a14c2bc14650e4889ae04fb823390caa865843228325c0ce00685069701a58303c4ee8456782b789cee397e0a32cee344fd01ca195d336be9dc00e5f42e4b4ed8c1e4c5599ce8406054d805d505d3897f10b9c05d21c15b73ea41d8e66823aa223848d417680aa40551616909f79d97046c430b215d815dc2c3a0adc051943ff03ff81ffe4e8c421c837ec1bfe0709038601c410e280e2e438c838dd1c764c16064382adc9d380e1e675581c09135c4bc419ce8406054d8224a52fe22ee83894162909a80b770be121949194ec0ba4322819200d0a0d2e033201a50303c4c8d09734e9903812172674bc1350861a90de0a3289ae0bea85ffc54d811a919dfa13f813f4070556460e0e83ff03ff81ffe4caa2717139f41f6c0fb747dd038bc0e700755079d03e7c7ca63e1e0a3287fe273ca321c3e641ff89cd21f329082339d267accf98342a34390d10864503240325c0caa0cb6064b011a99cce235a1ffe4e630f830400446ba22f808c11b1e156e3f1c42db139659cb6076c426a02ddda3ed33449ab03dfe0a32ce30425b026b89ca28e36073b934edb32c14659c648a7e271e939251c2c072c26bb37f5828cab49d9c88870e072f4dd6a7212269909a53901134c94c20a32b66566dcbf1b828ca1c581cdc3759427f027e80b9c05d503c121dd5134ed0a60f3407ca66ab0766666818578200a11b10a3287fe07ff03ffc9c1284120413010f010f4047e047f01c451c5e8e36038e238f808f44d1e0643938501c0c84d41f3422dde6bbc1465135c2ca52706a16d80b923f2f1c3f061645d3831394276bcae0ffc0ffe07ff938049c068a7e9bd10fff26d887b98236214650ffc0ffe268f1379d11f408fb039c239dc1cf48e7f0643937b00e60bf2f428ca16d816ee335544d70725853f01ff81ffc0fff04d34da7828ca1ff81ffc4dca43ca83d6c1ebc87b207b3a3db8190e4dd166ec8c9fc763c1465135c05c91b3fa13f813f4077e5646078a828ca3d3d9b9689ae1fd28fcc174f46211f97c14650ffc0ffe26d9a3a581d4e075543ac01d691d740c87028cb36d1135c4db542e48d9fd09fc09fa03a32b230747cff5c74dcc9fc743534959b2f36c299a2fcbe134d36b6182c85f898d107fe2669a1ff81ffc0fff053f0796d0caa8cae4322819200c8806590653819f0155c089a444da1001764e235e0800cce611af046c428ca1859190e4d79457702bbc0c4c0fa607d7823dc9b0489a602ea81dd589d80ecf44d7017246eb2b7fc7f210f775f97a14650b6c188644d7046856eb28bba7f214d5e43d24d72a65e1857827f027e81df4ac8c0f11051942c52796d64fe0655432c2f8dd0ec48645064b816d8135c0cda033801a586fea84fe04fd0c88d9a561e229a82cd4626ab213500ed8cd47453f017266a1d351d14fc347d42e481db1993604005926011a911accc6e4230819140814882e329b3f2f1eff05b626a1229f8134cd1f699a23dfe9a34c83b6693134a46cfe9e8c428ca162964fe1e5b43b5219550cb084fe04fd01914192e3223478f233680ce0069602fd02d5e502c16d899a885c969174cda0a3307fe07ff03ed81f6e8fba079d03e7df29c1ff81ffc0aaf02ac0fb7828ca18590ffc18ed267f33409190e0c7f0320831391bde86a10371133b10ffc05b6263e1340d99ea0ed64f2db1b190bf4902a0ffd33da0ffc0ffe07dba2f19f1641ff81ffc4cd559ce9338267a533050d420d5e54a94c880f7d4860162d07fe1f21133bd4f76cced1abd07fe0ca321a8499d207be636fcce283ff1330464fe3b5a10fc087f02052111423ac1ff899141efa64fefbda0c2ca7bb46afa351c0df2425a09a409ae026b01da989d83bbe7ca63ede7e5e3dee0f7cccbe4c1e21a151a1c8688432281920192e0655065b0325811ac846a42002235d115c04586b4f06a00369046a64c041ff87e5e1efa11ae87fe07ff03ffc0d0a8d0e4322819200ca40655067b832d8155c089a444da235908d4848273f307fe07ff03ffc10b44bf507db03edd1f740e2f039c01d541e740f5e07cf8f8b87c3c16290c888c8f464b219140c900c9706630349c0d300688025ca6078182c8c1742d60cbd0593531f076a80400635d91b1898dc846a446b21914117e046106778349c8dac102a0c888c8f464b219140c900c97069381a600d10181e9779046a446b210840832102a08d488d6445f81186365c226d764a226a182e8c1642fd40a6858b218591a7686a046a321a780d420d4706eb837bc1b8e05e445dd02eec166c85d1189d0ada62cf4c32174f2ce743b783b6a4a88379a08009eb245bb016e00d0a86864687330b0344411b11bcc86f4434f01a841ab606de02c4216250b00638a162c861445d38999832e6a2dc341b0616462722bfcb4fc146509ad09120e4a076c076381d881c0c0ece7ded0645064701920192e06520334033981a340cd7068f8325a13b42b6a12bc185933588dba434f036bc0dec0ba7133310958567920ec7cbc14650ffc0fff042d12fd5172c071a073b03abc1e7c07b103e901f791f7e07c4464382adc0a32c4be421901da5135c05c90bff85f5454d82a4b59dfa2b3c15be09e7027f027ea24c4146508644bba25dd92f8422184be20fbd92f9189a0cbe7464392f4897872f9a0ffc4c420a3289ae97c70fff375f0ab756b308661c3d05b6226821ff82620851947ff8321c16fe05c402e412f55156e6ebe4d2c4bd20fbdcbd184330f7ba5e7a219870fc3ffc375ea86b058b22cd922184bc319cea2b3c10cc0e1e9785483b0e2508661e5d0400443303df81eec4ad30f81483b0f9d483d182d08660e61046c428ca1ff81ffe0a7e2420926d1159e0adf25d2a23e811f60dfb0399239dc1cf48e7f15a0a321c95b409ae56b30400423621465162c861643ff03ffc969807c207c301f140f8c8f8e07c781c400e220e9e03cc01ea40eca87c8464392b68135c085f042d827dc0814a998032221919191e8649464b2f9911dfe86450647019200c940c97027f0349c0ce20698066d81a20303c09af257483c5d96ac17c946bb235dd0d78869e069f81a841ab606dc037001bd81b6e0d96036f0376838cc05e44f16230f80c6005d1062f8295d166c8b0f424802ee82c242c591a768d46434f0351c1aec0dc702612261912cc5e7e0a32ca85464392b6895bc89ae259f92cf10e18079507ad81ec81edcad6608d8847e047f48e782002235d162c86164c7692b3d0b3405e502f4817a817ac0e3b03eb01f9510be085b04fb923f00814a998032221919191e8649464b2f9910f0c86450647019200c940c97032a819a019cc0d27065f019c4196c0698066d81a20303c09af257481e4596068d3b434f035d8130c85d5024d026980ef485ce227c98898200a146595c68d7646bba1a781a7e06c406c312bc109640415425281395139c8a3f022a013c1117611a20a3284f144efa22ec147e0468422a04e682c522fdc08c4320a04eba2d5c593413092f9204aa03c8a2fde502c1db00ed40ec707034acf8200216d80b920ece076b81c081db4885f042d827dc7cc8102a0a32cac7076781d880e042b5942690135a3db41465135c4ac146ff83a581d4ead6608d88519458b2185995424a8f457301c501f5c0478031001f650ba409f714cc01e0909fc4aa242928de00166cb60c4370237191b8e869e03510351c1aec06c106a33cb99bc025fa8236214650c2c85040282814180e120f3707a3823bc11ec062103d3227dc53300efa427f0dea1b06414655588aa6c0bff85f541c7e89f719dfa13f813f512460800851943ff01f881f8c0e37038e01d680f420f6707d381f501f7c0ed647e3a217c10b609f70205219110c8c8c8f4324a32597cc886450647019200c940c9702db0197019cc0d27034d032f80ce20cb6034c0336c0d10181e24e91293053300784427f12911092427bb42c30356d2e48144d0a2181a780da1275611ae8519430aa1ff809a404d503bc313e63cf41629162c87fe25199286d0da086d246d3a1a780d420d4706ad81b800dec0d96036f035ee51241629162c87fe069da1a811a8c869e03508351c1aec06ca06dd035781bde0dc704c3327b8164c85a802fd02cd90c1284a605ef878482c521ff8940886e0437121a780d420d760365036e81abc0def083cb27b809540b2642fd0182517be07844be483c7d08c45c620b148b16430aa185993aa8d76435e21a780d420d5b037b036580dbc49ee0593216a00bf40b364304a2f680c3c86322889046c428ca16290c2a861643ff017b86414859c14cb82fdc0bf00784478fa1879189e0c4e45170295d141c050c062d212010af00581161f058a458b21ffa4e0414650b148b16430b21ff80a50052a0320831fc189c86f646f7a1a780d420d76036801a800dc4107944c3326e0166c85a804b302c997af43c7e0802853404a709bdc54741465162c861643ff03ffc918249944294014a8190e0641063f83f180e380e7a03ad01e841ece07d407df01f191dac8c4e437b237bd0d3c06a106bb01b400d4006e224302153858b21ff81ffe48d524bf83f180e38075a03d083d9c0fa80fbe03e323b59673a1946435081a800da4486024238b16828ca3ffc926e496303e101f141f1c0f8f038801c441d3c079803d481d95135c05c916208aa744d2a987c0c87a702813ce06a106cf81b880de406f437e304004236214650c2cc924428281c240f2a0f3707a3823d80ec489ae04d3121e513ce09ff027f027e80f4c8efa442f8216c081486444647a19250c8a06480325019b819cc0d16069381a68196c0698066d81754303c05ce076fa283c0adca4f208d88519458b218590aec0ea707ad83e981f5e0ecf42c4a26b80b9206de4880297e90d4205b103690a8f858b3239c923887b207b702cbc54beb39d20a7046c428ca2c590c2c98ed247a216680bca0e3b03eb02cb80c44076c44d701724301c1808434f034ec1ab648fc10a9acfc4413006d242c4216250d420af706cb012010920295e0a3289e704ff813f80fca878645ef815b94cbc1465162cc8e359ce86519149c06a1035001b4891ae8dff02cc0414d5acc146508720e0644d748588200a2c59673a1946435081a800d7806d2246ba24bc0b3010532efb0b164822c8478200a11b10a3287fe07ff8209c082808fa047d837ec0e648736073b839e91cfc0e7f0392a26b80b92180e55eb046c428ca1ff81ffe0a5602910293c0a5204922457223e811f60dfb0399239dc1cf48e7f0392a17255acc2c590ffc0fff244b03e180f8a07c647c781c441d3c079803d481d9538cc9db506af2469d58822a9d03508abe80a9089864371356283ff122350f2a0f5b03d903d9d1edc0ec742e4aa5f83ff121e491100e3703ea486b823632211087208fe90b1046c430b321ed0aec0aee075383b3d161c85c967e3485e46ffc854823622c590c2c87fe0283038581d2c0f3f03d0a1e900ec485c91a8c8dea086242c590ffc485e07e301c700eb40fbe076b29eed673a33f845c70170859b5216090a88758075d03a190b92b0ee1c6c0e3e07032172556249eed1abc86a10371063b49098876c42e4b3f88822aa6c828ca1ff8190c0c871f8f054850dcb3b982e00171459b41b490a52651e0ffc0fff02ae015683e341629818040660800851942c53136d09a40529029081490149c09ae026b11da514fc0adf241221250092a0dfe039081d200ea207426261c43282002235d90308409044f0227c08e20472039c839ec0e48c4c4700f0400446ba16290c2a861643ff03ff81ffe47bb452d0296c0a5c0e17079303d5c1ebe07b40403810181d8ca4a403b823dbd09f419e44324032b80cfc0680023522359117608bf022a022b8200c8475432281969196e8652067b86535191c0c970557021ec0d080699044d211108fb0061e457f0313c17b40ac7455f22fb80af04600062722eec15ff16e608d8863202fc02b1d15f647c123e402c3d1b748dbb434f034fc1acc06b1024881228240411b10c2c8af6057b83139090096cf1bdd061646afa5dcd1a8e0af6037c8c4ea3cb2e024701028ce02190100111ae8615476703b5c1d7c8eda442f8216c13ee040a432221919191e86450647019200cb80ce6065f032d80d3044f90c0f028f90a280515023aa187910fe08ae02bc8486a3c683b381dae076103b481c081db489f715cdbef8846bb095c8f0288e6038c038e81c7ea437427d02dbc09583e4109734778479d81e8809f407a559260235985688458859b476e027d11dc80ef20ef659261e5b82c53153d16340b1e8e41058a430aa2e5c0b980b9a85b3058a430ab13408eb6859002c882e5c0b980b9a030e030e80e300739216c87698200216298ea08494024a837f80e42074803a8910c83a141450c14c235d0c2ac72c428081408140e0708039503c980f44061803b0a1e591dbc84fa17ce011a98e769eb24c9ea24dd280c1001845eba374324033190cd4066c03470191420848644043f01029088c0421099d058a430ab1c410b240c36071d039ec16340b1e076ba1de509f41e5b4200219550cac8cae4322832380c900644032c833581a3c0669068d8329c19cf09da080088d7638321024113c0724472fa1c9909f4246611ad08d76379a389c1eae046e023803b390ee88f76427d0be7008d488d64230811604a0210064f59066c4d0351bc00bc31b8e116e273e0800880f0381238791c0e84fa0be121949194e8645032401a140cc8e1568d480772475f21dc17cf460f10d0a8d0e4322819200caa0cb602352f8e846b4100111ae841a022a8150908ea8ac6065ba3059192e0699303d0400446ba19100cb239fa0815058a432aa19613d0a8645064b818f80d0a0d2e034b10300593417e83cb686584f42a325c0c7c0696182d0cef5b46867a82002235d09f4385b1233011a911ac88bf02308f8e808ea9eb2022a86d95d1bd151c8a9e0764634da27dc7e5e9e5b4c1e260fc32ac100108028eda62d207cbc3cb68760428f028d80a3804f8075fb19c1122c088e045f8233d08a80458233c21920191e040a441f119ec8b7cc60146f7b17a9088206a10350041582c284ba428a044b2194e0cbf02262246910f60afb2300a2bdcbdcc235d0b148b1662fb811d50cb28cb6465ba19140c900c9703260194819de0cfa034101a440d340c8f068701a648c6a85a8058b814e08c7484160299021f808b0044c4467a20d9088808bb024d118f5189e4648179545be830b22bdc0b0a457a0bdca313909228bff035aa18f11a8e37ea1ffc0fff02bd3b05820021029088c046102582f488200210050b148615430b22258164c853122fe221ec10fc040a441f0111808c205390467abd210a8484540255016d81674059c2300a15e015ec0585062d018790c640c4e437b237b91bde869e069f81a840d4806a606f301b140db006a00371021bc082a90bd02a7010790c2489c613bf45be437b317a90d3c06b009150400422621118081484588bc70481043f822b8119e88bb0230917688bc68648065d812190af045be423621bd90df2869e06a3836e81abe8b7a0800858a46478326c1a1c040a4593214c8094020da0800861642d4014e08b70864806478326c0cf2067e0205210580a64083642a1212680b6c457a22df215e015ec058502b0a313917ae0bff0309263acb4fc1859174e0c4e457f82ffc8aa02c3e08d88615465d81a601a7415994243211100af00579030f218c8176c05fc063722bec161e977306dd2c0d82404235d0b148615430b219550cac8cae4322832380c9006440327019640cbc0685069703268197406690653860e489f2457017a8211d5082c0532043f0115409020486441b215e40934093e0250018791d7e8b264319016a0212c8b16437b237bd0d3c06a106ab01b080dc408b70d0689cf820021629162c8615444b02458111c08bf02262246910fc1985457d815f8081484b00a2184ba428a0061e441f02578164c8c4f022401d81166e17b942ab22cd921c68b660edc8dba83ff03ff81ffe04fa0f2da1955195ca46673d9040042c5218551ffc0a5a052d814b816360b1f076323d3909f444f045bb914910cb2865a4322832380caa0cfa034101a4419fe06840693011a937ac1f2f045f91495185c0afe02ff0ac782f944eb846bb14810c900cae482f08d743ff03ffc19760cbf03350339c0d1c0698227c9141c08ea887f045702359090c865642bc83238173e0cfb0349026590ac089360be50615444701450117e0a3e4235224690cac857e06470187919f6062803150abe846ba18550a34050a050b011d50c3c888e045fc4e5846ba150919dea41b0cf5357a43c508d747ff03ffc0ac08abe4483057a82bf091a820021629162e053802a1214c8081484a102581994a11b111d9898438091c040a338898644cf2214108441d9d0e5a10cc9c360c2cc4c415c0a41150dc486a106af037bc4f760ba70845c2558219072482190742a25e912f8886088661d3508661ef50400446ba146514fc0adf02e4817912ffe17d506eba1a780dc0445544f3813f813f44484224c21024113c089f0228811c408e40739073d810140e80872845fb811a10caabe374322833b819fc43bb0acd040042c5312450b2007180783aa5dc3c74235d570288e60473838e81c7e8e0e4382a2fdc08c40bdf022c8b220234410010b148494024a824b81d768745474722f7c08b20bf70231026f9307c275e0800851942c5310c5092804950497037f80e42074803a882018886a910008811115115be05c9075da17912ffe17d504fb8375d0d3c06e0222aa13f813f407454747291750a34c8c6502e2c5a86e805e4553605ffc2faa0dd746ed2376d0d3c06a103510356c0dec0db606cb815c50802851944ff8425c174e11a15b4d0438c70048916020aa28386db8a8bd44bb9696846ba1d0909a8907e483e235e134d108a080088d7621410dd5101e08e60473838ea1864100111ae84090238811c81cf70c0a08008401428ca16290c2ac37221eba16400b980b9a030e030e80e30073903b4a440887d8437402f22a9b02ffe17d506eba1a780dec303744ff90fe43cb6865543228191019ac10971b4d01055082c36dc4205212a8088c267e0c2c84f8027b03c1d0f1c908c028ca1859174e11a146272145817fec28e080088d743ff03ff81ffe0a7e056f81f8513ee1e5b432aa32b90c8a0648032201964194e067c05570226d764e226a080088d761dc90e7d0812089e044f8114408e20472073d8101411bc4302456f81d010c2a8ffe053f027dc11ac86555f1ba191419dc0cfe0683840a90b148b5614ed0400446ba1465101e08e60473838e80e04c30c42e485f5423520adf0bff838fd13ee17c24653a1920195c1f2e046b2383908b209fa0be48705a16290e6c1d9c07618735438786eb439261cb30e1c13ee3b6a8122c37520a923b1a1c6d0e008716409161ba905491dae40c40ec90a7e21c383b5c69aa3b6a162c85c902f22a9b02ffe0dd759de91098200214650b148a5a029703b191edec37542e48d3b509fcc49a8122c0901fec9018820021629096c4319452d0296c1c2e0e5a079303d5c1ebe07b4040381018163642c507b7a27d8867e409147a7216d80a848cef433c219e50cf48cf64322832380c90064a064b8196419ac0d2e03300329c19ce06950333060782d4a84ba460b2305d86840bdf09451829428a0266caccc29f863f885d503b82235d0a3287fe07ff03ffc33c8abad032401e25195c0664027e011a911acb67f445f822b80b6c04754803212e909728cb743228325c0ca40ce6067b865350d320aae04c7060788452226a11aec30b2180a239811ce0718071d10c3115be0e3f521ba13e816df02f2841a387a080088d7444f0227c08e20472039c839ec700e420d1cbf058a430ab0b310b6c05e455360375d0d3c06e02173b0b15172e05cc05cd01870187404fa0f2da19550c8a0cd602ea83bb9847e888e028a04d0a172a1756171502450fc28b771ef5058a430aa29f884ae42d045cb8173017340c3a027d0796d1ddcc23f432aa22380a280645066b04d0858b213e86cdc43124a02615e849a42c58585058a430aa1798179c0c3785730adf2048b06ecede5095c0b14861542ea813e8856842b642f302f380fc8860a48729e5ba0de07a3077b4235d0f4408db046f83b793cb23a3742352235960f8331a0baa0400446ba16290c2a87fe2146a14040a040a0703d10237c0c340ede5d1bb09d5845e8cc6458b812700c900645033501a400c88098f45db821f84818ec260800858a430ab09650bcc0bce058d02c780fc887794305308bd1a4e864803228329c196c066a03360339c0d1c069003220e915c7dc235d0c2a87fe07ff909650a02050205038236c0c300ede6117ae8dd0c900cc64335019b00d1c064505cf819100d0a04ca4264221f83d441006422304cea1068cee03e0418551877084e208a8544037021b850d3c0d3f20e201b60553416290c2a8b9702e602e680c380c3a027d017541ddcc239212021922117d08c446bc235d0caa8cae4322819200cb308c2845e8514044722b085dd82ee80c2c8ba717958c4e865b07afa11641001191e066462c908d7465b019a8ccac266c51f4100111ae858a424a01254092c0dfe039081d200ea20e87425c23319198e86450647019640cd20475443f814284c7c1f6113ecceda10ce9c360aa02c3e08d888967cdb040142363031082524180425b0135010ce41fa4209010e40878087a037f01c8181229dbc4370a34fe04b506e58386075e071f81d0009f408d74236218590baa0ef660e881e4983b68580057f902d00ba405ca42d40e61c174e0c4e437ca351c1abe04804240811d5117e1e5908d50519430b22e9c7fa8c1d0434f01bd80df40c4e45171d869d619f2f828ca18598388852213dda1ab91abe8d3f06a3837d80df21d86189d0dba7fdd41bb0ede237fc0e4405d503a2213e83cb2796e0a32c14c0c2d058a42f22375d0d3c06e00372105a509f441992048a37fc2f8486524653a19140c9006850657019900cf238274f97012a81c1c9a02458b22cdc0a620b3642a12180014de16d6080088d742c522278113e0451207da19550cac8caf4322832380c940cfe0342833ec0cca382760c182c9965e805310ac1058a429c016b02b3505f810cd05e6087206fe0390238190b91024682a405e460402375d1bb4be6a434f01a841ab606e006a701af00de827bb0bbb1059c1c7e074081230400446ba14651ffc09ff20ad10245113c089f022882378119ec1380cab09a6058b25f090ca486450342904bd0b5043120a328616609f83b691d0c1dbc4370a1b89673a8d3f0350818341bec0def05d38313915fe14434517863c858b2172016fe05c403af02cd98120ff660c8a0cfe068381a14825e853802b3215910bf82bfa0b148b16459322cdc166c8ba76319051942db017911bb486a1037a103e48208411b2048a1c910e8089ff043340e382002235d10ec08770433026980b1487fe0be121949194e86450324033581a2e05d5208382de916ae05a9133f058a42cf01671b92413503d6488670342a19140ca40655207d85f0a048c10018104235e13ce0a3b051b0219809f40400446ba162981c64091443b021dc080817c24329219140cc20cd6027b01341099c85a909630400446ba16290ffc089e044f811440e8088cf432aa1959195e864506470192819fc0cfb03461032917dc05aa030922de917ae0b3b0ac1058a43ff015992f088538059d0b7a83021023115fe40a181650615460b2305d0bf0fc760bf417c243292329d0c8a0648069701a50f2ac18592fae373a0c2c8ba7062721bd90df2869e06a381b681b740d5f13dd815c4cd6416290c2a8bda02f70610030f4100508d88616421c810f010f406fe2048b02591a7e0dee212d0b1646cf01b605f988b5f0aa92b8166ab1018437121a841bde425e80fc05e446eba37690d3c06a106d7836d820be05717cd5089e044f8469839201c09aaec1465162c861642db0ffb50a940ba71ffa0ffec7ffc4064434f036e80ba40a9a02e522c3d16bc052213dda1ab91abe8d3f06a3837d80df255b208008615430b21aa41ab60d7f06d781bd80df427bb0627218c8807c8431042f0219c0e480702020521911191e8c96432281920192e0d27034c01a20303c061e54df2146513dc07604517018f117dc0bda181f0401423621465162cbfff42d402c9c16be0b5e0bd3815592d3e84da022201444147e0520051782a68090093094587a1204107c081606dda1b790baa0d3f0350826981adc094f2001100650e04c0001c1d4012075f21d8113dc19b7075fa283df40410011ffe09f60b6d279200c9004ba43288329c19ce0698022626078105e044044c70a3e839221ca113ecda620ba4172a162c859502cc05ca86e72373d0d3c06a106ad81b784f76ffba7fe2869e1ff7bfd583700406110ccff5e15342c3e10cc040142362ff7d08240439037f011e823420e06426a027d80baa357a0e090b165fea22dfc0b883fd7059b21b810d3cff561bfe07227f8d3f3c0a333fc8030b21748174e0c4e437b237b90d3c0d3f06e701b603a34172a0c2c8c3e7f8904b61fd2bef682e90fec17f74869e0871a36bc0dbc9d1a03508373c2e5411b10a32bfb0434f0356c0d9c0daf0240228bc21845a7e0a328b1646e7017290b301d1a436ca4ba50d440a2f037e1d86828ca12d8135c3f3344d30fe750f2a0f5b7e63046c428ca18597f1c8aee031301c581cdc0ea7047b8468517743f8f4527a5fa82f0367f8200a1465162cbf3a1fa6a24bc09300499072383a58081a041002cc0c78d0b6c3f7042c002bfc13ee36220747a27e87ee8869e035601191fb9c2259f47c1b100de0060209e33f5e448b017540e888400446ba27dc7cc83e3702352235908b008ae0205211d5107e163e42f730f68a2185c9025d2145002f00447515343f5402ea8fa9df3641a991a9c869e03508356c0dbc27bb161f3f464396054e46c9e851944f3827e9b11c146563c69018437021b890d3c06a106f781780212e1567424910b88200a11b10824047e18f1a2dfc0bc042220f3407ca18f1a16d8080088d744fb8f9907c6e046a446b21160115c040a42110117808ea8659587b219140abc0cef0a8505ec0c3d09f73d190519430b21d99135c17d50bff8f53854d8364f59aaa279c0a400a7e08d482698677a2f2b1f7d21a781bae05e442e902e9c7cac8c4e4370a18e8607a8d3f17a2215381ace0d9e4e2306e002e93e56828ca1359a69c1465673a3ee8437b21be50d3c0d4706dd0357c4f7619ac1f488ba79135c1d9a0a3289a61f670ba790baa052904d703a181d7c89f705d382c590c2c8c4e42e902cd9573a8ade03b3266b115fe0dba434f01be82f4e36220ec1061642db017540ba40ba705e3817807cd88c4e5f4f065190d420d4e035e0fa45162c8aff0cd6236e90d3c06fa1f588411420300b3643b225e9c0ec089ee78ab0401458b224bc0930040d0208016601d0c905342e4810010a3288960437027dc15bc097e427f027e9f46c14654f76849206ada1ab90d3c0d3f06dd01aa80db03e91457f844b058741d990ea040620d4c0d76213307464747a283c0a243d474c0f234b90d308645032401954191e39f83d8d040043ff0f51d303c8c7b0697234bd0d3086450647019200ca40cd7068f8323c08988bb7043f06160268c243844343af90e8840621baea8c5202d3e371f20812e57cb686444647a32590c8a0648064b8349c0d3006887c610400446b211a908b0042108150b16459b2cef59de43ff80fb407dc0717039bc0ea8079c03d703d781f3c3b6a07ddaf8b813ee056e04d30f8710b6c7a32198c86654322819280d0a0d2e034abe30846ba9405117ee7ea0caa865843228325c0d0a0d2e034b060798b3c196423ac27dc7c5609a67c390ffe1db023ff80b9207bc5daa21911191e8c96432281920192e0d27034c01a21db5cf5807ba0bdfb1e50821981ffc07bc5f098f269db043ff876c08400428ca18551ffc04b6027f027e81e0c8f1b42b70217c10b6040a43222323d0c8a0648069381a60705a061e45eda9978200214650b14861543ff03ff8303207bc455b0f7480ed0bc9a427f027e81e0c8f1b42b70217c10b6040a432221919191e864506470192019cc0d16033881a60303c299745ef02f6c0c0a0b7b430f22d5c144e04ea44db8a3e8c2ba6044cbcc3ff87af29ed307ff0f6787b8e07bc42b70f6c1eb1c2b681ffc3db003b42e6257b8004ac2d4b051947ff033190cca8645032501a141a5c06950c0f0305d182c8bf614db03c6d09f83c1a0a32861547ff013f813f40f06478daf57570428a370513819550cb08645064b834b80d2c1eae0c3d051947ff0f64116ee183c43b421a1509fc09fa032283c191e368655056f3821828ca16291ffc07bc42b70f58d09fc09fa078323c6d70428655432c21914192e0685069701a58303c3d7a0593216a8b8a42fdd9054efc973168def435081b887adaba6e1eb8015b9eb343ff816ee3ca00ed10ffe02b707b4c1ffc3d665ea30f0143b443ff80f78bc9a07ff01da172aee6960a32852a05273bf2830aae0850caa8cae432c219140c900c9706970339c0d2c181e1c16828f90a12187a162c86d0434f01b800ba40ba71c080b369e918a3e828ca3ff877e48c7a052301498731686f646f7237bd0d3c0d3f0350835d80d8406c5037281a800d8006e20f6983ff8793407bc47ff02b781f2ca21b47ff0f4686c063c1a080284c25b6e0da3c4ef4339919ce8645032401a141a5c0694060baa6d860b4f42479963cf9469721a650c8a0c970329019541a4e0cb71e0e22359182ebcb8022a02f5c4e7c19110c8a065506938235908d48c17460b2115011760bd705f70273d09ccbcb318eb04da82002100579963ce304c3225fd084c0415420b020dc081489cf422302f5c182e8694434b21920192e1599432c0117823541005162c84a502530f2e0082a8b36453d02ee80b6a8bee060b25c4c1a4e8694434b219140c900c97032c8335819b40ca7032c3c2a86732339d0ce886450324019280cb20cae034a0195011ac8c175e0e2115017ae09cf4273225dc2f92136a08028b1647ff0f05078622cda162c8ffe03222323d192c864503240325c19cc0d27034c01a2078280c17460b22cd9536c04a61e0d0ffe3e530ffe1e3da60640f788ab61e4b8efc9792a9ec873170ffe1e46221b9df92e62d0dec8def434f01a841aec06d003713c0d8200214651ffc04fe04fd03c191e368a0f02890217c10b6040a43222323d0c8a064806733c6a87ff07b4c0a328ffe1e2a0eef509fc09fa078323c6d0a2405d503bb2283c78d28648067381a60ddb41001191e0cae066f819c878ba08d644672303808c009bf449f040a820021158115e040a5c0e8257808d4860609d90ade6c45051947ff031e80a50398b437b237bd0d3c06a106bb01b400d4006e21e0681ef1307886854343234391a1e86884322832380c90064a064b819480caa0ce6066b819c4196c0698066d83259e1542538094c04154783212c8141e213c1e370b1647ff017540ba40776459b2f0710954214044b301468141e0f1b4c1499b882002100511aeb6dc020aa20f815bc39fe0815040147ff0850112ce0a0f020aa129478341005162c91a9083ca1748166c896702da375f87ff0efd5166e221b5d1ba680533f00cc6432401914194e066a067381a380d300685778f0b16459b22b79cabc100111ae851942c523ff8777a84d204d7013580ed0877644fb010c843c49a014cfc02ddc0c903a374653819a80cd80ce7034701a400d300cc64c0f019140c8806851de3a2c5c093838d10205221f80898888e023aa1428147c899a131f058a430aae914164cbbbb425601468142c3b0945db061e84d301749dd441001746e9a014cfc033190c9006450653819a819ce068e034c0e9140c88181e0205228f9088c0514607f0400458b218591ffc05ce02ea82e9c0eecba6e0bff8edd00f7889f71dba867ac0ed097d50fb2241e547a21f3a059b2da6c189c86e04370a37196a32869e069f81a88159e0dd7035c81b140d8205e44637867910c900c8f0657011a911ac88bb18ea01005082a84b5425281364278495a5d7742c591ffc3adb47ff016a0705637f403b42219dc21c2b694df414650c843b51442d03ff83e508ffe055b02e3c76be04320ed10519458b23ff8135c09ff0bea85ffc0ba404c251e887ce9d76410010862085e08150ffe1d90216d80b7c0b8f02e401ef10ed084d402c52ecad162e04fa0256012e5198c8cc7433221914191c06480322019380cb20669068d8329c19ce040047ff017540eecba450205211180a74084744631599827d03ff81f2c85587427088e022317cb820022a19150e8420020c040a828ca3ff8760889e71d8aa26b83da605d21d772e0add38cdb7020ac3ff809f41da208028896020aa112014f6044102aa22a68245414657056295e08008644066b06164205417c82b0c14651ffc3ad503de22ad875d68a4e04fd827f813fe0f1b478321da109a80ffe02ea817480eec89361d77216a012ace4ee162c8ffe75b73ad9166d0ffe1d7181da109a83ae542b5395782b50e7ddcefc1465162c8ffe04d705f542ffe05d211e882cd95e5606e0434f0375c74743e5a14fc09a607ff0ea500ed0baa01d5907b4c0a328ffe181c8bcac757c89fb04ff03c6d1e0c9bd64657ae06d0c9405b804ad9e5687ff03e59162cba3a46eba1a780dc00b36459b815c0742885b874bd051947ff0293809ac077652330e16c1f2c85581d51a2b3c73be85b802560e905d1bc2c5974da431217cc313a0a328ffe02d40ea5909ac07765c2d83e590ab03a39729d0ffe0f69b843823621465162c8ffe04d7027fc74dc17ff07cb2e9c970560bba02f2244081bae8dda46eda1a780d4206a2036401b700de80d9712c48b2d0184e8b67030002d9812feb8364a8fa246c583cbcadd30417380baa0ba76e7d0ffe3da7061647ff01b810dc4869e0350837981bde0c27430a27cc8189c8be76d1d0b1648853a3a858b2e96c742443120800851947ff013580eec84ac1d1bae16c198c8cc7433221914191c06480322019380cd20d1b06538339c748a3a06081508d7430aa1ff81ffee846198c86644322819200c88064e0653ba058bf986169d128e8d4732689370975058a46632331d0cc886450647019200c880cd603428347819340ca7067382c990938e36e08009eb242a081a150d0c8d0e434421914191c0648064b8194819cc0cd7068f8325872b0226e7072056873bf0ba75a230937043f01131111c0475428502659131e8b9f43148266851f41119852c100173fe040a429d011187262566611ae887e02262223811ac845508eb091708eb08af11ad0ffe053f0886d095839f11cf4896f83ff03ff81ffe0cc64332219140c9006597269058a449b8796d0caa9e5957a8219140b52088e028a1c00828ca3ff8731207bc5cd2a135873a41dda0ffc0cc6068b025bd0972849c0b790b16430b217380ba40ba7059b21b890d420def0627218c83d1e058a430aa19100cb20685069702c990c3c849c050b0e6b07366384d04b7a11a90cc88648033e022fcce34100112ae040a443f026590cd2a4533cb7040046532329d191c0648033481991207c2c590c2c8ffe02ea81748174e0776459b21b810dc4869e03508375c1bde398b06272e6383db0179208009a06425ca1a2112aee1721ffc0b8f0cf58fbb828cae2a030b43ff872f8886e08008659465b2e2990c8a06480663034383d6416da442304b982002162972163961025d27ac90d0a8686468721a210c8a0c8e03240325c0ca40ce6066b8347c196c0c9602002235d71a2193d42052142810fcc3de0b148cc64663a19910c8a0c8e0324019100cb2e38e10fce3ee1ffc05a81ca7216f816fc0fbb43de2d5e81ffc886e1ffc38141c8e229f8443684004f2da1955195cb84d43228192012ae0644032c8329c0cf819c64bed840a83ff03ff81ffe393004b7a19910c900ca7033e0653cce341178423c10010b148659465b219140c9006520663019a0191e0d0e025d225bd164c859c04ab8102910fc33b74266044c87ff01ef10baa07765c46010010a32858a47ff0e31471b8852a05270e16c6af40fbb5c7d21270126e0b264342a1a191a1c86884322832380c900c9703290339819ae0d1f064b0e34420543ff871d604ba44b7a64f509540956050783c6d1e0c86000f61a16d51bcc869e0dc9058a46632331d0cc886450647019200c880cd603428347819340ca706738e36c5934e14dc21c100111aeb8d10205221f814cc083642262223808b411d60c2a87fe04ab85c29088c0514022621345099c84c605dba319851f41465162c861647ff02d9871360fbb43210e0e5149c0c2746f321a780dec0ba70627218c8710a040042c52e24509380937059321a21192e0c9602052255dc33c190018fc313a0b148659465b219140c900cc6067783438164c9eb2123504ba830aa2ddc34029e54032401a60303c0c16460ba17e097c4185509749eb24c9eae04c687414651ffc3854426b01dd948cc385b70eb058a430aa3319198e8645064701a141a5c0689059327ac80c3c849c0298817c0173c168611ac846a42002235d0b148458045706b6008ea8b264f590117809381b65097504b944b7a7ac90d0c8d0e4344232380c900c97064f03258cc04604020541965196c86450324033181a1c1eb2340d258b428ca3ff80c840fbb42ea8d5e83bb416290caa8caf4322819280d0a06650593212e50b3c25be1ffc0a7e12c58e0c870720fbb42ea83ff80eec8ad66af5051947ff0e099c174146514ae85185b44846c87ff0279c13ec0fbb45d3acbc863d817e460b41465141c0a470292ab828f5904b984ff027ec1e0c8f1b5c0d9bd6846b211a908ac08af045f01180818c1955195e8645032501a140cca1eb267590ffe433f0648050b01a6030f418590da086d2434f01a840dec0dda2f0d04320e0504320ed30acf056f81d0109f4327e119f046c428ca185954d80c4e58e88a5785dd017911bae869e0354836bc88ec2b3cf2dcd9943d34100508d88b16430b2de4111fe05000282814180e120e5603a481e501e6e08ef047b026981dbeb7a81be6a25980b64096703c4217912204051206eba1a781a7606a9020aa10586fa00f2e48d4b76a83cd2504d15f6dbda080288961af501791220414f346eba37690934069e0350834ec1ab606c406a701af020f204c25b6e03cb910dc842502120213813bc078842890415d0aac8afb056b8dbd93e5c887e032b214c808b078ba162c8896042d021981e5cb77b44b3814f009848d76435e21a780d4206a5035481ab00d880dda02f222ee80b60044a04ef81194216411b10c2c8ffe1b9f215d815dc0aef038a01cd40ea40f3607cfa1f486eba885a08862dded12ce04c2435e21a85ba741005162cb76a0261235d90d788d7b434f01a841a8e0d3b06ed0369c082a85e4429a816c454741005162c85b202da017911bae8dda434f01a841a7606d2020aa14d45474dd601eeeb759456fb4ef9b3287d9858b229f86e9c86a1035e0dd350b6405b4088102a983e5437692eac1005112c04c25b6e0dd10082a886e469da1a7835341005109c042412ea044080aac1f2a0a32a4c115c605ffc47a236db1b89214886e2c097f42612126810b437241b9523ff80ea8a80b02f222ee874fc3ff86e348e6f5405817911774399a080088d7421d021dc1c0e89a70be121325194c8c8e0cd336ef5aaeaa02c45a01792162c85b202f22a02db6a414651ffc0a575536038b81cde075403ce01eb81f3c077643de2269c10cc0401458b23ff86dde896602d902d9c12ce0f1b5750a10550a240afb020b02b5c3e5c8462032aabd410c8a088e3c5f0401430b23ff8112c04c25b6e021b9109c0f9645dd0179122040dd75b5021a780dc806f602daa18e062745220200c18590d948d97434f01a880dec0ddb2f0d0401428ca14886d5604155b610522108d88519458b218593e7405b2062721791145e0dd74e920480823623ff808ec044107cb21859112c0bba02f2244081bae86ec434f034fc0d5206f603588313918ee044802aaa504c15344a660c2c8ffe04b3813091f2c8bba02f224408235e8dd7463b961787ff0259c09848f9645dd11af9795b68388d78506026142ddc12ac16a54663219953c908645032502fd9b45c109420ac6f58783419140c940d2e034a9e5582480247c2ab4100514f6884e042b84c2858b2c0690c2c8c76212d08d75b32a11d00a00074a079383cd80f3c2a6c1aaeaba7914fc34ed05678269813ee366b458b216a0164ecd0a0c2caf2b05d38313960ea301a162d08d742c5218550ffc0ffe07ff8d93d0b2405e605e7830d81e8e0fae03f002c68185e355d574f229f8159e09a604fbb2e09ab0a29f831dad92a0b0042b60848155208d886165af4a14100a0a0506074b01e500f2a0f370477823d80c4209a66c670b16488486ca828ca1e69177405e44ab3a376d0b0cc9126bec89f7056f01e696c368bba02f22375d1bb4869e035081ab00d8806bc1a452d8800f108bf70f701f2e8200a259813bc84c2421284649b0b8d2b83b14d5f808c813c26c180efa45ef86f590caa865843228325c0d0a0d2e034b30ed82e902c59166c86e0434f035580d8406ee02fab5f8850782f7c37acb0f6032aa1959195c86450647019200c88807a294084a509cb0519458b2295d0d948d97434f01a880dc00ddb02f221748166c8bba0f35355d47ad8269813eed79217744476080088d7423621465162c8616456f0cd5515cc0576057702bbc1d4e07ac023c023dc0c4007ca42ea81dd56af40ecf48d0a2ee84bf4852502e902cd90dc086e146e3a1a781a7e0d4706a7835d80d840d9a036b01bb80d5406d806a30d6940f048a0f1acda60791a5c8698434ca19140c900c97032a8323c196e08d64235222bc08ac040a422f04758200a22586b4288162fd10401420aa1294130c85f5041b89cf8200a235d112c3583440b0105808901ad80553a60f014de35894324032d819ce0a3e428a0bd411e0432b80cf20694046b215090abc305e112c5fa214dc2a7e112c0448053d8aa78200a12c80984842509e50b770cfc068050c900ca70335019b019ce06980c0f0235d0c2a9a8b060b2305d3052851a028a0145408ea9599430f221fc13347a36169e2cda6ab60f7707bd83cb866aa8acf5d3d08d7430aad51d15cc0ae702ba015d41d4c0f3707ab83d680fa2046e02380ba7969da0acf07672269809f4cea2134c09f71a9d23a580e980ea703ac0ba79159e1e5b46572192033c8b77e6a5c852c03ca83d6c0f642e9e45678796d195c864802ea867903b8cd3996a52879403d601ec1a76c11b10c2cb4f64282014140a0c0f3f03108d471159e1e5b465721921a424d3e00bc885d26a2506e046e3a1a781a8e0d760368035190a9c1001162c856e1a4221920191e0cae046b211a908a80459022c022ec1df4840a5a4a211801a7e078846bb81b140da204f050a9a16c03036351a1baeb3ef1bb5046c430b263b469da857605770d3b867e22c3a159ed20a54d817ff0fb225f5420f28ba704bbab6a9a5f0d34869c034e10c76b4d79a5b0ecf8236218590a080505028301884314a87624567b4ae974f22b3d9394796d64de32ba33c83afa0b14879403d601ec0163e2e9e45678d3191bae869e0370017499de418590bc885d205d38cbb05e560c4e45dd87aa828ca14880a4a348e0c768d219691034b442ea867ac3bac11b10c2cae9e4283018840adc0400446bac9f811ac846a422a01160115c0459045d83be969288d3f0362817541dbe99f80d6c011d530ae08be022f01e21081484f045f716bb858b236181bbc04e4427322d382fac2b3c691487b0193f876a9a432c9fd0f2807ac54d907620767aa6c82ea8679076fc796d195c864802ea867903bac1465162c861643ff016640b3405e902f5018900c4a0e3e073f83d180fac0b2e07e323dfd67b2345c452789eed1ab6869e06f3017540c24077a43f2a27dc68bab3f84567ac0899e1076c8200a11b1682089e71a2101f9515be061146f321bd10dea869e035081a881ab606ce036f036980b108589457b815380900854842a321600dc74100111ae851942b70d0c40ed8b27e046b211a908b008ae022c81e1909f80791445f01180810c1465096c04fe04fd01e190baa077a42e70283c0adc045905ef823590caa86564657232bd0cb086450647019200c940c97032c833681a5c0cde069b0339c0d1806960c0f0a4d451f4d01d159e0adf03f2a27dc3cb68cae432406790fe0411b167d285d5132c01db167e2058842c4a2bdc67f0048042480cfa90d94b3ef1b2d0d5b46af21a780d420d76036801a810a9c36e90dbc869e0350834ec0d7806d242a733c40a33046c428ca1f954ca618f14b00a37990de8869e03508356c1b2c06de052ba16250920638a08d88519429482938135c04d603b621de943c407e5456f858050c248de6437a21a780d420d5b036f0162515ee7e2214ae8a0e4d1305d50cf5877a8294aa6c826122e9d5b5416a192142c59166c85a865d90534166d19eb0ee5087e099308d7430aa2b9c0ae80575071381f400faa046e023833a882c5219100d0a32f5164d058a59bea17b866a20b264c2b8ce350c8a0cfe67332e9e4822a1b89207086a106af27bb82c5217e80aca84610563a401916b40458025ca23590cca864a195f040042c521954198c08d6425ca11600b580b5a0257010290c8c8c8e067f8ac784e7a1a846c3c3ffc66e085ba0c2ba2ddc0d0a8645032a819d419f408d6455f21160533ccd8866a804ba46632331d0cca864506470192819f60caf055fa11a908b0940a0b14b35a4322833f80bf40ac75977a2d6982041629198c0d27025ca16b1977cc78d74f41629669a0b264342a94050c8a045826c7058a42d001278157c8cfa467da1914191c1006432b011842354162964d832ec07b783b690fc81e5b432aa1959195c8caf4322832380c90064a0322019640d0a0c9a067d8341819ce066505932cbd03d48840042c5218551ffc0fff02cf02cec12de8957198c2102908b0083642b0a10f80c5415ea080088d7430aa3ff81ffe0957020521160106c85614242011d50af4851465ed0400446ba16290c2a8ffe07ff8cbd50b3c0b3b04b7a256808148458041b215850908047542bd228980c54062c147d32f20801058a459d2471825ca12e912b47a760c12860a4c2a1857846ba16290c2a87fe07ff03ffc659c859202f302f3c16340c2f0f2da1959195c8c8e0324019d819f60d060653819f065a40abf42bd21210ca443ff81ffe08ae022c241382002162964e48a5a052d814b8100e040618fe2cb01195c86480cf2017543b84235d0a32861543ff03ff81ffe1f2e0235223590f1288bb045f822b809f81006423aa19140cb48cb743290339819ee0cfa03410349c191c0c97067f81a64303c329345ed018790bf00ac743d522ab815f60bba053b822690bc8844406ebac2502ab41465162c861547ff03ffc0c128abe45f7015e9189e062c051f214444a2a2825052ba17910d9485b2034f16d08f2da19550cb0a40a43228325c0d0a0d2e034b0615c303ca6ee0a3284fc3c491e5b46572c9300c9019e402ea8ebe846ba16290c2a8ffe07ff83c980f4408db046f818600ec287a55926011a911ac8461022c09404200c8b264c2b819140bdc0cc6067d01a081a4e060a425d215e80ac405a0157d06554657a19140c94064403428199430ae7a920d440d9714af08d7428ca18552faa11a911e8a279c09fc09fa18fa0c7f0640e322e4281028181e1e87a54f972118817eec1fa645832230f9d058a430aa17980bd0078558f52796d08b2051a48b5058a430aa796d0caa8656432c21914191c0c97066d01a141a5c0cde034b02c99303c320a45fb817e009b00ef7430f22f7c08b2050909bd058a460b22ce8304c1859177405e448800375d1bb4869e035081bd80da431f8212d040042c5229680a5cc49e15fe0a77184ca4f3c587c235d0c2a8ae702ba81f611e3487814f972116417be940e0b14861545e7017a00f20b07f3cb7087b08990b1645d38bd0862668b2f02cc016a0164e24c10bff8c52c62c031d20f75051944fd04f2841f0116020541e658e8431dd8b2c26981c4c2a6c03e483e68162c861658d1a279c63540c4e437b237b93e74069e069f8375c0ddc0de60362817910baa05b004fb810050f9ca46c030921d990bec84c244bfa13d8083809c603c621055084a13c60bb805e446ed21a840de8318c027d076698b4ac6210bb80bfe02f2237690d4206f418c90796d0caa8caf4322819280c8806850332b18e828ca148013fe09fe6017318c17ca8766828ca12d850168a3f477d04004200a14650b148616462727ce80baa24680773a1d993cb689ff032aa19590984897f4322832380934041c032201a14193404154593220f80a62040a443f0116041b4185962cc79325376305a0bb8c0de145e4b8a097284ba44ab824dc205411b10a32861652ae82ee80bc88dd746ed2376d0d3c06a103510356c0dec0db606df0313915fe10e30240228bd1af411b10a32861643868a9b00f548bba02f22375d1bb6869e03510356c1b5e06e0037b036f8189c8aff0587a438c09008a2f085eaffb8200216290c2cb11b42960296c0a5c070d03a60bcac60723125189d0f6f522c0efb83d52c0a117dc057145ff81e253e5c8462032aa6ed42b341005162c86165849a297814be0530038703c9c1eb407b60207010441e9eb0a40bec831390dec8dee437ca1a781a7e0d47035301b581bae06aa036c037581abe05e442ea817680b9c077144d3b0ec8bed0475832ca32d9196e864503240325c1a4e0d0e034c860f0e05c225810dc30cc0f2da19550cac8cae4322832380c900f564322019640cbc0d2e065d019a4307230d5448b016002b2a8444154f08d7423622258089004804553a120415f61b2408eb08d742362279c146c051c027d03b1d09848986425501268177eb0b402402120415ee0a9f443d826590cd08645032c8335831d411d6122c05800553a111009a29599466b2335d0c90064506470323c193e0652032d066142264c2647ab411b10a3285e45750a375d504a8581034f014301ab6120217760aff02f222a991bae869e1b5f08d7430aa185960e88502050301c280e942f2b181c831394d3007a5583c81e6560508bee05ff83c3d3e5c8462032aa41cc4eb4118408b00645200d04f60787a2ffc60501e6617761e6608028519458b21859606830440bec831390dec8dee5795a1a781a7e0498024c83a980eb80e9b43af21a980d8a177642ea8135013ec0b7702e701d1133f01a01432406a2c194e066a03360339c0d30181e060b22fb830528511028d01448314e0e8f43a3213f04efcc1091776c0de0ea030390ae31e570d2b1a0143241599830b236e81bae187d161f0b16488486da8bf805e4834f03598248c235d0c2a86165811215d00aea071507530bcac189cb02403e4a146515fe2ffb4517af4485f702ffd2764185960320e9b1795831390f748b1645dd844282f2414650c2caff944f38148013fc09ff060f0c02c189caf2b43ae03a1909a8be7a5ff60766426a03e680f009e5b432aa32bd0c8a064a032201a140cca1eb2025ca7ae025d42eec15feba860a32858a430aa18591ffc2fdc45e702f3c0e3c075c030c8bcac189c8f9a45dd82bfc5e88891605178ba8517fe0790423107cb90caa8645067f0341c15fc15960c2cafbd02f22375d1bb6869e03510356c0d9c0daf037001bd81b7c0c4e458b2bf188624100508d8843c043d0207820fa389a08028701020809eec14f60750457f82c3d15342a9a08028519458b21859112c2f94449781260093207010208026985f3c0e864bbea5f981aec97d94b9221a7817760c6f063b012480d5206ac06b301b10089209df02330491827d0796d0caa8caf4322819280c880685033287ac8f52418595e5617ff0627218c817760c6f063b018e8134c0e26023622c5954d82f44448b011d80ba40b36437021b851b8ea7ac434f034fc1a8e0a0e06c7036e81bcc06b9036283518161e85d50309215e00b9c051045eb8271c09c20ee757b3891ac3b34100511ae861544c3225fd084c04b5420aa13c1082c08bb17a5a14785ea008cf4457011d50cb28cb743228325c0d3406993d810400432aa56550c8a04463941157c4b12a1118acac1001191e0c9f0423840a858b2510c8624100508d8861644138105008a408a7023e0395c0e5c0736073f0207c11dc047903982ae302ffe2ef11794abcac189c8bbb1ccf0b1653458def828ca2c590c2c85e446eba37691bb6869e035081a880d520d5b0367036bc0dc006f0037b01be81b6c0d9706df02cd9189c8b371786214800ae28c1e13472ea182c52bbdc5df2aea544d3015c517fe07294f97213d80caa8caf4322819281cce99760342819945ad41c960a32ae9f14af0616444b031dc08900a7b02ab0e67858b21859164e2ed01751017911bae8dda434f01a840dec06fa06db01bd0189caed2176f218e40c2415c61ccea539116e02bfc0e4a87414bd3818f113ec072945f709028f97414650a40950a5d942ea202f221bb11a7e0dde0beb06164308018305d4405e446eba1bb10d3c0d3f037b01be81b0c0dde0627217d95d728c774a8505195750a5e9c147e07294272213d83e5c849a04d301955195e864503250399d23420685033281c953d6412ea0a32852202c32ea185dd0e6782f226228b4fcaca028ccb49c174e051956f82279c149e05200c87a1a841a9c06c003630367c0da406e206ef81bd05c708a7e17278b9cd09a82e7717410b5390e980ea603ae2e62858b216605cf22e7c438a81c79737cb98d0e6c0e7e5c93070d03972e6383850395c0e942e634ceb0725070303a185cc697f208028b16444b013505cc4859805938b991102e081e171eadc997248b92d12541005162c861656a721c041c8e041002ca889290baa19b043a2236e90d3c06f60627231bc43c42e3a0ebd0401458b2297814be151a162cadcf0c2d0401458b222580828040c040f8b4d9164e05d50727287880e82ae3a421b02d98547c146513fcb7c60802846c57170b8a5104e04140477011e44f6e2e2a20af04014209020981c4ca2995947224a5333017540ba40f9a03e48b87d0a58074c082325fc83cc814651eac2e13074d81dc90ec8a5fc44d388ffc0f8089fe5be7046c458b218595bee075012fe216c00bb805b204d3031390dec98e9434f036e80b108589448f015e05bf4076643e722ddc0f188ada3c750519427e013644f34146513fc2df303a825fc858b216c00bec18465bda870e072f2c4d96ef21c041c8e2de81347a24a830b29eed1ab68d5f434f0351c1bae06f90cda05e482ea8744858b2185957182d6c42d40b2f05b388a7e16dc8b708321e86a103690b724449485b102ee01519189c854e0e0686f6838501c340e2a071e070321c815b7463ce54d8870a038681c540e3c0e064390263d509a8878a0802846c428ca2298114e0e57039701cd81cfc040c040f81c950e8289f616d4a148965942c59112c190f435081b180da4043602b702a3d55f41e5b45b30b2f9205418595b020c4e437b21be50d3c0d470365036e81bae0d5f02f222ee81c4c0e670236214655b0818e942c42124014aea2cf050722c3828ca1248124c415e0a3285dc02f22375d0d3c0d5b037d0b5cc5ae8849204930a9b14aba415e4588405a08d885194477011e45ace905742912299858b29a2d6ac42c993d64095b09730e57039701cd81cfc072543a0a1cc113ec0ade0733a2bfc1776063c45f709028f2dc14650c2c8d5e06ed037bc321e85e4462721248124c9ade08028b16430b222585a6c86a106af01b781bb40def0c87a1791189c863a02e902c39166c854e037021a780da0054642a42213969541005162c8896036901b884f6e0b36429a09a350a90884e1651a10d9102e040c4f7704014236212d859448827020a01148114c08a7072b81cb80e6c0e7e02060207c2ffe0b1645d38b3a859da2d0b4862218590dc086e2434f01a84542287860a328b16430b21748166c86e04370a1b890d3c0d3f035081ad80d840dd7037701ae40d8a0def0c87a17910baa05f50627214880a4a0c6f0273013c0095204b512ff0519458b2293d34641465162c85a805938b36d13ce09ff04fd013f80e8287294727a15b83cb68bdf59130519565e01d0513ee2cb2451f81488321e86a106c381b181bbe05f502b70796d09cc0655432c2393d0c8a0c9705ef81a141a5c06960c0f0ac980c128bee05fb813c4394c185959680c4e437b237bd0d3c06a106eb995782ee02ff9653c185959540c4e42ee017911bae869e0362229a86f7234fc0d8a8a6a0bc89a79184f0bbb057f91a193460b16828cab14513ce0a4f04ff827e809fc187405d38643d0d4206a006a701b485902870a038a81c780e408e0f4383215b817be0459046b22fdc0caa865843228325c1a5c06960c0f06099125299980baa0f56163d81ea963941d281d4c075c083821d110ebc8e8f453f0269d5d6c18594bf885dc0e0502698189c98e9448b01f244170ac6203cb03df80f80877255d68f1683cc81f3908008ade0773a1e31141e0bdf022c86f592a4c06554acaa26fd0c8a0446049f1ca0961d8b0d90e1c0ba7162589eed334418591ab68d5f434f0351c1bae06f902f22313917763d5a0da086d2434f01a841ab627bb321f0401458b224bc0e022a9d2efb0401423622c590c2c97ff0bea8b01c174e190f4350835bc0d8c06d2037101bd05816224a52fe27028301e26660eea817700b6005d505938130912fe8c4e420e01bd931d284154254a1a78084a09b606dd01621092022cf027908ab905c42c590ba422c4166d2b9b33c90401428ca2c590c2c84920493014880a4a2a6c4c7aa1c280e1a0715038f0205c103c04c504d382e9c57182b99070fa174857bc0b36437021b850dc4869e069f81a840da00dba06eb836781bde05e4462722eec0c7419ae161d0b16430b2aea412feabbe02f2217700b600c4e437b237b91bde869e069f81a841aac06b6036101bb80d8a06c00cab812a50e4089f70cf2252810c90056e026d232b8390c13ca0c2c8dd746ed21a780d4206ac036201bd80de80c4e423205ad81c1e84f615d681c8117fc309e33c8856c0324032b8f9742c5912cc05b205b38383d0bc884f606ed21a840de80c270390267910ad81e5b43240cae844b029f810dc04c252af02c592214061642f2217483e740c4e45dd8e26858b218590d4c8d4e434f01a840dc006f606ed05fdc627428fd2f5410010b14885a15aca14b014b40a5b029701c340e5c074c0bff8a9b056e42a4b56d70acf125225f5456ce04c245d38ada810cc3d3a0a328b1654508616828ca27fc13f404fe07b7a1e251df68bdf022c82fdc08c4056042b326ed467d4100508d8851955622209c0828045204538395c0e6c0e7e020605ffc56288acf15a0a12d8568089e704ff813f80e828e4f443329988219072584c3213090800851944330217c10b60730420522b7c0c888c8f464b21d050c8a0648064b827dc1a4e0698034406078564c2b1f4507028fd37b416290b500966059321ca50bdc0bf70c130b1642ea81748174e0b36550501b810952869e036101bb88ac41465162c8616557aa1494149e0432043301c950e60898642612abe80baa05d205d382cd93e742a0a062721b810952869e036101bb854224562162c85b402d902a3d4f1e17920800851942c522c590c2a861645d38643d0d4206d20371010c810cc085f042d81c950e60840a4c0422a3d0a9086444647a32590d3c0534032281920192e06f6059b219540d3006880627216a00b6806320593213090c3c89e704ff827e809fc056a02f80a4a1532e393e0802a9b11550a279c555e8412041305ffc162c843204fb813d809f00e0643902383d0e0c84c242e907b0d12cc8382553a2aa01555aaa7d5364892910cc043215532a79474342c594bf8aa4b02d9013083b2415a954dc219952fca79408643a1a1aeca8c530e90866152f8aa590e14071555272a9243a503a980864a94e11ae858a430b25ffc54d62a6c05d3889294bf8aa4b02ea816a00bb8079607bf03dd80ec8877242e702698189c99794c74a1911191e8c96448b019140c900c970334032d80d10047545932142810fe049c132d2a4d0a3308d7428ca1855096c29d31529a14040a040a0703cb2a335149ea92e08028b16452f01c381e9e8548436821b490d3c06a106ad89eecca341465548a0e06074301d91549685250527a8aa85d38643d4bf886a1126081b490dcc146554068492049301494149e2a3c438085f98be3c11b12ffe09864261212a8546a28a9090104004200a2c590c2c871e040b863d5174e05d2042f8216c098a09a70f9d01029189c86464324a32380c940671066d8a828095289b604d78a82c0e40aa11434f01b80166c896615068383d08c413a60c2c8dd706f307c9c2f2425980a24383e0c089e0a162c86b646b721a781a7e06e003761f338200a1465162c990f4c3a01a840d400d6f036901b8853ca29ec440b8387d0ba40a8f459b216d0098484c0427f063d5098a12a60800885f042d81029192c8c97034429e18200a2c59125e04980981051942c5297f1301e05a80e05013091efc09ff027f02c990f808efe45ef2997828ca1c541d4c0f5a076723dd92ffe17d514e2a293c321ea5fc435081b48e0541465162c986551e8817480a4a27ac166d18190c0f05aed182e858a430aa2f680bdca6ca0b14861552b702f6c3d822c9a0a328acf146ca279c524084b6027f027fc13f429a004330235d52e288db046f81df153363c3e11ae846e023803c690f02885f042d8a5cc80342f7c080088d742c5218550ffc0ffe07ff8217c10b60459020521911191e86450324019b819f40682068b0349c0d30181e0304a305d0b540b7b459d816780ac289bf4316012142bd4217c10b6040a43222116408c441f20800858a430aa1ff810be085b0205219110c8c8c8f4324a1914191c06480325019540cdc0ce6068b0349c0d340671065b01a6019b6292854a921798179c0b1a058f273582ea81738303c2949149e2269c1db6876e45fb9714828d0a50c1dee89af05fb811884eb4185517be05090507818250c3c8bfa0edd0a3e430aaa4d517b40bdf030f2289c77bc235d0b14861543ff01825182e85aa031a82ded0c3c859e062d2a4913de41e491e1c8462022c8468851f2289809b009bb1def0400428ca1629519c0432076703b5c10cc270d547c22b7c1db4885f042d817e018f6040a4b5da19110c8c8649464b21914191c064a064b8349c0ce20cdb03440182517be05ee075fa26bc164c84fc05ab81d81144e13aa0800851942c529c3515be0eda442f8216c4e16840a42f701911191e86494ba3a19140c90064a02cf019b81a4e0698066d860780c128bf7026c01d8109f80ebf422c89be846ba1855516c850102810281c0e14074a079385ffc519a04320ec3098642612126809540ba71461a375d517a869e06ada7bb82f2217540bb405ce076f2269d19341465162c8dd75405a1a78147e25ea504528b404d3288b828ca1c541d4c0f5a0bff810c81d9c8ba71454214944f76a7ac4f6f0519458b21859098497d5043303dd90ba423d10f9d02cd94f1c8c4e437021b85147e069e069f81b401b740dd706b3836780bc8863a05dd8510d161e854e4e230401458b2185950cc28274497812600e0205981435010c82efa8e8646bb21af11af697d94bf3053cd0d3c06a106a382eec18ec17c746b301b380dbc0da70587a15384e2208661d37051942490161808645f1e08028b16452f0297c0e1c07b605d38a0ac0bc885ce142aa9eed1ab68866034f03d3d0da02a3a50928a0e1414214650c2c86d0436921a780d4206f606cb065dc627410010c2a861644330217c10b60f4f420522b7c151c86444647a1ee10da086d24322819200d3c06a1034d01a600dec06de0c0f031390c64063a030f22c3d17b4a08e1bb486a1036902a3934b45ffc10cca0820a32a7c40c2d057818b506e013860b36858b29d74502a871e07bf29eb008640ed74bea8174847a22cda162ca7fe070f89eb04f6e27bb1386a1309174e1802428ca18591bae8ddb434f01a880dec0d9706272295d145e0c76063b90a5856f89e704ff484321c0d0b1653d609edc4f7610c44200218550ffc05a8021903b694fb8885f042d827dc189e040a4ba3a1911191e86450324034581a4e069805bda60780c3c85ee02fc06098200214650c2c87fe076d2217c10b609f7020525d1d0c888c8f4322819201a2c0d27034c02ded303c05ee0304a2fdc0ec0a7be46eba376d0d3c06a2037b0365cbe44179117741d9a0af211d608d8851942490249824042c590c2c8d5b46afa1a781a8e0dd7037c817910ba40ba730390519430b21b810dc4869e035081b281bae0def02f222e9c189c8c76031d0295d0924510e0a328b16425b05f540984a78205d388f440ba40b3653c7212480b0c510e30ce376a0a328b16430b27ce8166c8c4e437021a780d940dd7052ba31d82f24100111ae858a430aa18590ffc18f5439022e9c0ba4085f042d827dc3e74040a4ba3a31390c888c8f4319019140c900ce6068b0349c0d340cb6034c060780c3c8bda050b01825147c85fa05bda16711eb4100508d88519458b21859141c0525051f897a84e6c8817040f011e8174e05d2059b21b810dc286e2421901a781a7e06a1070321ad81bae0d5a035c81b141bde04c244c3217910baa04640627212a518de04e03f490ba74e690b7b0c150401458b21859221605e442ea81748166c86e04370a1b890d3c0d3f0350836380da00dba06b3836781bde0c4e45dd818e8288690e30587a14410a9c27111386a1309130c979b4214010a8248c1005151c853e442b19a482190764907c89868200218550ffc085f042d827dc0814974743222323d0c8a0648068b0349c0d300b7b4c0f018790bf40bda0c130857082b04004200a11b11ffe0827020a02298114e0e57039921cd81cec0e77073f039fc0818081f0477011e42ffe09a61362a216808640866042f8216c0e4a873042052261915be06444647a12680e8286450324027dc0cd00ce6065b01a60303c0a3e446ba17540b9c18881c9d0b16430b29a5c0e60a6b602f2218c00ba40b36437121a841abc0def062722eec82bc2c59112c0dd746ed21a780d4206c4037003538166c8b37135381c9541f2086e130d058a427d0796d0caa8caf4322819280d0a0665059327ac8097284aa04ad82778394c18102b8c29f9299c21987a7c3ffc0f840f8e074f03cbc0f5299564ccc1d4215fe415e0a68151a321e86a1037110c487ff899d44cf42681133fa2adc0f840f8e4c4f05e503eb266f87ff899e00f8407c507c71bae87ad01ed9337c97f10fa207e04ccb0fff079383cbd0f3c0f46055ba5fc87ff899950f5287b207b702adc174e224a47ab266ac30b43ffc4c8a2661455ba264830b23ffc4cae8c4707c7a3dfd4c22a65342ea887883bd4995531da97f21ffe07c5375d04014c78a37990de886f5531681a780d4206a2036701b781b4c058942a71b90853f0989d156e18ed12fe298454c7a263b4c4905b8131c23e6d4c5a0ada31e30f9b5316863c513ec05fa02ea81de933d29a8b0324078ec60b437990de8869e03508356c0dbc98021ffe07c507c79ec9858b21859156e18ed12fe217a84c22a6144613a37990de8869e03508356c0dbc26001f3707e542ea898403bd489303b64666c13ec19d84f2a0192019ce0698123fa60780d0a8a3e432281450198c159944cd96a58236216250b10848945bb0b16481c10c4823622c590c2c8ffe07ff815d815dc0ea707ad83e7d1f4c0faf07c322adc161e91091b75046c458b218591ffc0fff02cb02cb8165e059802d402c9c4ba68576057703e7d1f0c8ab70587a36f90d440ddb02f222ee83e543ff81ffe22d845678958c0fb407dc0717038bc1cde073803aa01e700f5c0f9e07c3a26980b148ffe12b802e9c4b08a58e03de22ad82ffe24c111e881da109f41e5b432aa32bd0c8a064a032201a140cca0b2650f4025bd095425a6434f0375d0d0410010802846c430b23ff80d8806dc037201bd80df40c4e42ee02ff80c7885b5453b814f0160c8415448f0105809e4040a44af0f1b853f03ff83da60ffe07cb22ee80bc88dda4350836d82b843ff81f76a579453f03e591774055802f2237690d420db60ae50ffe03de22ad82ffe24c111e881da11ffc21e244370ffe0f94a56a8c1e0607817bc04f9182f17ff07ff010c810cc076843de25f551e8c3ffc4aaa8711455b82e9c1c4c861645dd017911bae869e06d781bd82116417e1ffe25154227037ec1c8c0e57039701cc90e6c0e76073f02adc2ffe09a6129582e9c4a8694d20d3c1b1214fc0e6745dd017911bae8dda434f01a840dec22dc3cb906164733a2ee80bc8a13623430730456f81d0513ee1e5b46572192033c805d51c9d0400442d010c80e4a84c24255025980e52851204330118810be085b027b01cc108148adf032321d05191c0bf7033884ec846ba18551ffe24e742ba015d40f848ab70bff82e9c4982250707bb2219928248f441d9c8432127c07c9922a0abf82309006820021a150d108645064b81954192c046a4230840a830b22ee80bc88dd7434f01bd80df40c4e457f818f12f4e0bee078d27cb908c406554dda8565858b218591ffe24d003e0a2ee80ab205e446eba376d0d3c06a206ad81b501b5e06f6037d036f8152c22e3062722bfc217218f2156e17ff10b108d74174e24c1125d212d847a224c3026122168134c8ff6162c85b247770616469da1a810d3c06a106eb837bcbc34185949528bba02f22375d1bb6869e0351036bc0dc006f6037d036f8189c8aff031e242f4587c91d549480432039202699251c10c8763410c80ec20ed7038101d0810cc0400446ba16290c2a87fe03b222b7c1db489f7042f8216c081486444647a5d1d0c8a06480673034581a4e069a065b01a6016f6981e02f701670147c8609431aa3d782c52185530ae181e05932305d182c8a3e42f6018d430f49189134c23fd43cca470859f84ba83d5039980e2405d5074f813e9234c16802a143e681dce9e5b432aa79650c8a06853d6509a611fea1ee915be079948b30bdf022c823592932137a0f54914a17be045902b02235919f68c8e0cad0400446ba16290c2aa4371212a1020113c089f073d81d0109f408cf432aa196148148645064b817e00d0a0d2e034b01879164c98570c0f017c060bc10010b14880e071d038fd09f417c243292329d0c8a06480342834b80d280b264c2b860780bdc305e080088d742c52905109280495027d025bd198c86654322819280cb20caf023522359117e8efe1f34904614ce057a157d05d5120587ce84b7a265910fc0957081521e21dcf0655432c21914192e0685069701a5830ae7956123486554322865e82ea887883b948f1047a808d742c5218551d8c0761076b81c900e04076443a102b7c1db489f70f2da19550cac8cae432c21914191c0648064b819640d0a0d2e069b0339c0d2c0b264c0f017b8147c8609460ba17e00b38061e462d215e4c4745f5447a223a10f750401458b27d9120f291a904b3816c80b68041542f2220ec1bb49867151d0a7e11df21d0947423a7e11ac88ae08eb23a743b0a8e843ccc18590bc88dd74376237690d3c0d3f03508356c0dec06fa06ef036d8189c846c428ca15c517fc061251b0863c91d188e691daea3a11f350724473322ee80bc8910006eba37690d3c06a14733239546eb0d5b037b036d845c68d7a08028b16430b22ee80bb805b002d901d9912fe84c24bea81070082a842505d3831390dec8dee434f034fc0d6c06c502ea813c80952878c44db0271c0a2404f60309052943e7417911bae86ec46ed21a781a7e06a106ad81bd81bbc0db605d381859189c846c428ca15c517fc06124b4fa17d90b02050c090122dc0ae3058a430aa18590b20059105cb8173017340c3a038c01ce4464407694bea88ccd23520f9745dd017912200110206eba1bb11bb4869e069f81a841ab606b8037201bd80df40d6e06a708b8c189c8aff0bd385a7d290c156910c1897f8200a1309130c84aa04b3825980934041543c72251c134c051207772267909908cd643228668826a010c846020f7a456f81f8513ec1e5b465721920194e067c07cba18590ffc0ffe07ff82ee814ee0aae02f2222691bae8ddb422201a780d440d5b06d781bd81b7c22e308458556858b218591f2e8bba02f22375d1bb6869e03510356c1b5e06f6037d036f845c60c4e516e02bfc0fc297a70b4fa27d816ee078e45b30155908880956025ca66c84cfc11b10a32861643188287c161e858009010616462722bfc17fc5a7e1ffe2248516788b250e340e7603e22892917743e5e1ffe0715039b01f0944948bba0f930fff1161a1c45156e0ba7114c8e26915703ffc4578874e455b82e9c45323a7e1ffe22b5115523e39156e0ba7114c8f9a87ff83cbd156e0ba7114c879982682192033643ffc0e5c07a84823224a8200a11b11ffe226a114721138114c08a706fd81cc9156e216a0c87a1d050d4206c602b4a10c830b22ee80bc88dd746eda1a780d4406f606df0313915fe16221ffe228a038801cc4f64c11b1162c8616455b88929328ca16a05d382ee80bb805b002d8816c80d4205d5062721b180da406f64c74a1a7808ec0d8e06dd014410b10858944db024780a9c04f202a320bd858b2216844b0225542d9010c9131c15703dcc3ffc449a8ab70ca325ffc0d4204c2035001b48437a08660ec904320392a84bd003c3ffc44940710039886eb90ab807b9443381d95400e849a41e10ab7080b05e487ff03ffc0fb407dc0717038bc1cde073803aa01e700f5c0f9e07c3a8780400e0ffe03b42135043d48dd746ed21a780d420d3b06ad81bd80da406f410f703eed13ec2225442d0219c437a1ef2444005d544450424082b0ffe0cf5877687ff02ddc433e0ffe110d017543bb414650b14861543ff03ff81ffe1a014cfc079500c90066a067381a380d30181e07cb228f944008c4f0286818791e0c86350c53a1821167c2e7e08d88519430aa18591ffc0c4e43190187943e0169f42c10120115ac050c060ba2f6c78342fb815ac305a0c2c86144613a3178f5fc3ff90d1426d82fb414651ffc049c049d81dd9142e3c1a13ec67ae1bde313a1ffc049a10da81da109a8043207ff086890802861647ff0375d0dd88dda434f034fc0d420d3b037001bd81adc06d2037a083a01f7689f610de21070437a07bc45bb82b7809749e4843191096855b21b9828ca12a1142e253e080285484547a14d4e00c2c591ffc09a610a8885e01f76a1a503de22ad82faa17ff10a9a46a4098486d242d91869853f03ff8433c1ed307ff0179117743e5a1bae86ec46ed21a781a7e06a1069d836bc0dc806f606b7035380d78040147ff027dc15bc0f9642ac02ee8430684aa04b381055082c09470d6d07768200a14650c2c889602612547d0838086e4427016d50c7085da1ffc1ed342e70c4e450f01434254c2c5941f2216a059b21b810dc4869e0350837bd0acc2c590c2ca162030a2309d18bc05b005ff20fb830b237990de8869e035081bd81bb405e443181785830b2375c1bcc05e44613a18c0b68c46a4411641e610b40ffe0f9482c591ffc17d50bff8130910cc07bc5045a1b410da4869e035081b801bb4600a1ffc0966078da27b80a2428fa0c2c8bba02f2244080aaa8dd7457f96178f2da32b90c9019e431eb0459137f0401423622c591ffe044e04530229c1bf60e46072b81cb80e648736073b039f81cfe0ab70bff82e9c321e86a1036301b480dc40ddf037a083e041f20b3642d4015a842180741430a2271c2fb4162913ee1e5b432aa19610c8a0c970342834b80d2c0b264c0f017b80c128bee05fb813c0394c3139311617920b4c2c5a162c885a0433013090e6085484547a2d3cd0443ffc41bc07c203e203e381f1e071003989ecc858b218590c288c27462f02d38189c8bfe166d0b364e3d8de68200a2c59112c0ab705d3882b4328c9016081c061d030f8180f02ea817480d4205e44261241e4166c8d4e06b781b18321a085a020e02ee80b60086e4254a1094136c04e00278039981d3e071203e481ea80f74879907cd01f3913ee0ade03c62144817ee04620a511e5b858b218590bca05ea05eb038ec0e7c0eb707a301ed40fac0fbf0597018884138885a104c1f7b90260269841020f7f4c0421a781a760d5b0375060380984a08b436921a840dbc0dda104305e48200a2a3d0a908857029a84158236216210b1284890cb884808236217540ef485ce1021a1a781a760d5b035c01b1040e604c2435e21a84fc64100508d884aa102d81055082c04a503c3213e040c4848902c4a1b790d4206f40c78a2b78fdcc11b10a20848046c7a34fc1b761f870b1104b203c8a13d815ae04620235219550cac86450647019100c9c06590334866144cb4100512ee041c100c83dfd134c05d503bd21739020c175440561dea080084015015a1a781a7606c4020aa277c107c0791427b02b5c08c4046a432aa19590c8a0c8e0322019a40814887e132d0de60c78a27dc15bc1e5b432aa1959195c86450647019200c8806590697032e80cd20ce70c1c9bb68236246a5086811a7069da34f90d3c0d3f0368036e81b3c058842c4a12240a9c048042a32160029f411b1162c861647ff03ffc3ef485e502f4817a817ac0e3b071f01cf81cfe0eb707a301ed40fac0fbf0597030fc1f748f8f455b87e183fba0f7f4fef246a5086a0d3b434f035580d840d8e06dd016250baa04890288222dc4e7460384c34100508d88896053f07e4d3f46097f421307f250d3c06a60361036381b74058942ea812240a2089ce441b886e8200a34ec0d5806b8036201055082c1fbf44d3817543bd43e6d3f4e07e544fb82b780baa077a4200212d509e088bb023521955195c86450324019101a5c0ce7020526078088c0a3e428a15958b00a160008c804f0096b04014236235dd0d788d3f03508355c1b0c0d8f036f016250baa0489028822739106e22de08d8898646bb21af10d3c06a106ad81b780b1085894244812010b003e6e10b40986435e235ed0d420d47036f0369c0b12854e02a4021987bfc3ff81ffe1eeb0f9201f680fb80e2e0717839bc0e70075403ce01eb81f3c0f8743bb2269c3ec807bc4f9682e9c0ba47d8a156c17d53e4d0401458b218591ffc0f9642ac05f542ffe097f44c3212a8084c0415420b07ce8189c8bbb02f22375d1bb4869e0350835fc0d8806e0037a02cd916ce0966061383c6d09b40fbb427b0144815bc1ad805fb87b5c30787936162c86f646f7a1a780d420dd70371060002f243ff817fe0f1b456b813d8975c3ff810b409864bffa2ad810cc1ef218de309e2ffe11a9130d0401423623ffc3e20843c043d01c45156e18740c87a25fd0d4206e2058b21748166c85b402d9044080aa8389a0802846c458b27bb1156e18740c87a25fd0d42180f46c381b881bbe06f402290229c11dc0ba70c01218591bae86ec46eda1a781a7e06a2037b0363c1b7c0c4e4288216210c7009ce4613817482fac3ffcf6943ffc3dc685d503e101f101f1c071003889ece87ff03ffc0baa3e1e0caa865843228325c0d0a0d2e034b060f0f2ac2eec7cb43ff81176046202780f1b82ac0f9683e101f101f1c0710039881cc80e9c0f2f03d407ae4dd7437bd0d421a822ad6102a084c12d609f47af6184e860034290bef0c3d0c5a0c3d0bfe189d050a08eb0fff0f58a2b3c3c4685590f83040042c5224e81276040a42570b268dcd858a87ff87ab43d241f2217b6305e3d381e5b432aa32bd0c8a064a032201a140cca04b9425d210010b1484ac04ab82c99093c102a0b1485b60f4b22dd80b701e90164d0fff03dca157015be718e3cf898574342a19140caa796e18ac132a3cb686584f42a325c0c7c0bda034b0c17830aa19550cb08645064b834b80d2c181e39f5064a0ccb058a4f2da1955195e8658432281928192e06850697019940d2c181e025ca3059182e85ac2d79046c428ca18590d5206d406d781bd8152c0c4e45dd817910aaa8ddb43510365cf25436d82b8c55f1117e11aa0caa9a89195f064a033284b98c0f0c1682c52349d0d2a8645032501a140cca67522e2613b2189c95360ded0a57448f911d82c521855198c86654322819280d0a0d2e034a82c99303c061e42f60c17834c181e85fb82558338084b94bb4a2f7c198e8532045b01585191c33ee0cbc246a106c8c8e19350519430b231390c740a2e0587a295d0a182bea142e295e1ffe1c7a453f0782513ce1e1b4eda813e83b2c2c591ffe1dc40dd7271991ab689f7027b013e00d3c07c8478ba3bfd1bae0de60613a68510b6017920a328fff0ee0877103b8c8a4f0e332356d1abc8d5f434f01a841a8e0d7606eb837980d4006e2037c817913baa07c8456f0775c0eca89a60200a2c591ffe1a57059b22e980b4c1de047732261912fe983c421306b61082c105608028b1642d30261912fe84aa021301055082c5da609a80b773ba91b9c162d061647ff82b783b9c0c4e45dd87c1858b23ffc189e05d402e883b99166c85a835310fff0e0b9bae828ca14a4149c6eba1ffe05b60e75876d43b701d96162c8b8602df0b36834f169f87ff873e03b4a1f220a32901844d701b810dc4869e035081b281b740d5e06f7871980b1085894c6e071a052bc14650c2c8fff025b013503b1285220e332356d0d5c8d5f434f034fc1a8e0dba06fb01be40f829d8f062722bfc1776761a0c2c8fff02ea0317c1dcc9d30161d0fff0e8b876083e0c2c590c7885a205af1c7f8236218593a468afb02c002bfc3aaa0c4e437b237b90df086f9434f034fc0d440d4706bf036e80dd006aa036c01af80daa0d5f02c4a2a5820b68488024481780162c85a20e3fa17650b500b5f02aa222580988044844cba20f8093416da4ce69bc9846ba1465162c8fff0e95874cd0d3c0d5b036a036bc0dec105b454b072080902058946dfa351c0d9812ea052ba71fd0a2205ae05af815510ba804440773267e0340284754324032fcd91c18591b740c5f0b131a014d45819200d30181e3a010519430b218c4143e0589482da36e90d3c356e162c858846dd21a780da80daf037002a5824c08b1642d702d7c553414651ffe04d602f103b99340287c1432401a60303c1bcb0d45874000b108dba434f01aa40da80daf054b01555223a844433390615430b22bfc189c8c4f056b018790bf0305a162c8fff05c3016f8166c86e0437121a780d420dba06af037bc38cc72160a328b1647ff82938149e0a470e7001f21170c05be0e6d8b3687ff8181039a80765480c21b810dc4869e0350836e81abc0def390b0b1647ff812d809a81c814593816b816be1cc402c4236e90d3c06d406d782a58154c1f0608008615430b23ffc112c07c142c002bfc15ac1c9f46278317c0ba805894773236e93402869e032401aa40da80daf065381a60152c181e030f215510bf00448422203059107c044c4693a21f8db241910205411b10c2c8c4e437b21be10df2869e03510351c1afc0dba037401af81abe058942eca416d09101c8b02620997824d0673409748cc643229bb7845d846a82c4216250f829bf30c2d0b1642d102c590b948b3646e721a78370418591ffe07b94e31a41150dc086e2434f01a841b740d5e06f7871980b1085894e348696062743ffcd3e411b131c0185a0a3284920493105b828ca3ffc389289e70dd721248124c0529082da356d1abc84fa04fb813d809f0069e035081d950f908f17477fa35d80da00de6035007028d0a4706d0a32849204930293c0a52105b46ada35791abe869e03508351c1aec06d006eb837980d4006e2037c81791134c0b1647ff87098166c85a505d3016900a908ee6430a046a40f9099eb0ecb0b16430b23ffc164e1c0a02ee064340eca8c4e43e421750da9c14651ffe1bae45270643d0d4206a006cf81b480dc406f2037a06fc537fe1f060d3c0dba0b13181e182f0401458b246a40a908a8f42da014f00980883b082b053c082b0cd609a3061645dd017911bae8ddb434f01a881ab606f606df016210b128580057f98de858b22cd90ba20401458b23ffc37621b5c02f223b990b4805a504d386ed037b607b942a4215192352084e03b2a6f5029f43ffc378e076547ff86f503e0c2b6c08b2235a0a32861647ff82eec189c9bcb03e4227ec180e184633f01a014d992192065fc14650c2c8fff04fd027fc1e2e87c8456f01f0517760c4e4231011a90caa8645032c81978d994607851f4191467f43ffc10b40548375f061647ff9a75843307b9830b23ffc357a1acb0dd32375d1bb69a8534e70fff0d7c81d9509a81b5c0773210c8370407c84dc69b998a1e190d82dc02dd8593418591ffe1b92434f01bd8189c994434b306e806f3193e82a421519109c14fa37161a0c0b130b1646dd21b790d3c06a1037001bd0166c8be60c290400446ba185533f01a0143240329c0cd80ce7034c0607836c49b5645bb86d49189e061e428a828f90a14047544470113110fc04c604c701339097489570663210290c8a1912162c990f435081b88166c85d136a50519458b21358321e86a105d318a8828ca3ffc09ac19eb1dcd0519430aa18591ffe1b22426b03b9933f01a014324032fc19ce06980c0f01f0536640c4e431902eec15fe061e42c4228581b748a3e434f014500da80daf0acca2a580888155611ae86f6437ca1a781a8e0dba06af8162115f60580082da120408ea85140447022fc48d411b1162c861647ff8643d0bc886a106c381b88166c8ba602d3016901dcc99f80d00a1920199e066a03360339c0d300d370c0f063581dfe87c145dd831390dec86f9434f0351c1b740d5f02c4216250b00105b42448243c4e7c10050a328b1647ff82258135c187c0c87a61d00d420d4e037101bd0166c8ba602d3016901dcc898644bfa1850134e085a08d4812a8084c07c843dca21b915bc04160d6c060f0bb4c10010d0a8d0e4344219140c900c97032a8325808d4840a441f81178accc14651ffe1a4c03b2a26b8321e86a104fb813d809f006f403e423c5d34283bfe0a328b1647ff816a0164e1a78462786a140ba80ee644d386aa53498076544d70643d0bc886a104fb864343e4414651ffe1a6e47ff86a700f909a5546f321bd10d3c06a106ad81b78d3f410c833d68b77056f0185533b099d303240329c0cd80ce7034c060780c3c85150c14830591a4e86954322819280d0a0665340d0fff06eba376d0d3c06a206ad836f80b10858942be0416d0b001f062b6a376a0c2c8fff0d362375d1bb6869e035101bd81b7c1a59189d076544d71a63830b269a434c4313a0dec869e0374014650bb284d60d2b85e4828ca3ffc0bb805e4426b017650dd28d3f06dd8162115fe1f061ffe0bba0f830c27430a22ff80c2c8c5b0627217650dec869e0dd10b16430b23ffc13ec09ef027a81f211dfe8f174c93868c1164e06000613a37991bce86f4434f034fc0d4206f6037481b780b129a32062f8c4e830b230f82ecc11b10a328b16430b268511bcc8de7437a21a781a7e06a106ad81b800dec0d86036f0643d166c858842c4a14900be81a0c06272160420b6890f02d309cf858b21859184e861445ff82f9c0be85fb20be82cda18be185a162c8b6602a7054682da0b3683000b3682c5212e90972849c02560b2682002323c0cc80d0e0cec2615c097484b9449b99ec820021965196c99d34ce6a19140c900b6f049b83318191e04b94257040a8cf4a1920cf2419901a1c19d84c2b812b025cc329c196c067c0ce322238194e0ce7033e01a602b32981e028a19a382c5219901a1c18570b8e8b2682c5232d9339a8648024e0343859341965196c86450324033181a1c1857097508d743ff03ff81ffe0475443f9948827a8144812ac04b946632191419b4067004d784ea86c38377c0bea1396189c8bbb0ea10cd643228cc682c4a66b00a9c053e0a8d19550c2d0bbb062721bd931d2869e02c0036e82c4410a4248c235d0ffc0ffe07ff828f90a14194f08eb09162b3307e545bb8f7f82f221750174c0bbb2fdb159609950400446ba18550ffc0fff0cc281131132c888e022302e7d18ae04754205211682434100111ae887f043f05e8c23ac1001126e096e0205211180a7217a02e150400421818e1863b0a57857f82eec223045ae207005d232e10580177f0b16430b22cd932c6869e06ad81bd8201e8c4e436f22ff80d4206f4184f06ee06f318f6835081a881bb6655e162c86ee46ef21a781a7e06e006f3990a82f221748c86c16210b128580057f82bd831d2313a155c088e113507fe07ff03ffc0ca40cf70557089b8350835780dbc40ca1b7686de469f81a840dd206f40c9486148200216290b700b76043382c990d0a868843228325c0ca40cc603340325812de89570205221f8089884cc131f0b1642d205d98236214650c2c84d60c87a1a840de806144c88a375d1bb69908434f01a880a1c0c5e06ad81bd81b7c04804627216042c441791174c64360dbc18820b130b16437101bd0166c85b0184f0519430b2375d1bb48ddb434f01a840d4406f6037a0365c1b7c0614452ba16210b128c7703170c4e82fb061483ff01c710baa1c120a6a151a162c861642f4818503f2c2c591736185a0d3c379a111c134608d886f6437ca1a781a8e0dba06af988d857b84808217040a8248031dc20b6857c189d046c430b218c409120c4e42c0905b830aa18590b9c18c302f22375d1bb6869e035101bd81b7c058942bc0317c189c8632030f22f6c0a12316a11ae85da0c5d214200a340a0f023aa261c111c1342162c8615430b23ffc147c98a7077321750174c0515030f22f6c18b4857802c4a36e90d3c06e0303b06e2166d08d7449b1888858b23a581e7e07a40bdf21b291b2c8d97436621a780d4206a206a381b800da40ddb06df817910b1285d202a702cd90b62151a0a2811d609008af70b1306f6434f0dd7851f226590a28565a1d9e8b771eef0ec745bb8f4f836f016210c2c8dda06f7986a831d05e4830b234ed0d40869e0350836e81bae0def30d9061646bb21af10d3c06a1037b01b781bb4058842c4a61a02f241a84bfa4317cc3341a84369418e862742b981e6e17ff0c0784c28200216290b3c093e05932102916ae05a9022304d184af040a82c522dbc0b742c9a080088d7430aa3ffc0d0a8d0e4322819200cea0cfa034c0607915ce0575076722af9157e8b7702dd01068533c5b3434c41914342c19c10c8a19ba0b148b6e02dc8b2682002235d0c2a8514028d014542b328475430f2111813340579043f81029131e8419090d08d7430aa28f90a140a16023aa1879111c0c6702262131826845c2c30ac1bd82fea313a1a8e0dc7166d040042c522db80b72085e021882c9908148688464b8c968c020b16835e235ed0d420d47036f0369cc0341b401b74054842a70589880b040e00bc885d202d90b36858b235d90d7897d9434f01a840dc00dda02f2217480bb82cda1bb417920bc88ba705dd8c4e86ed215c50d4236da17740c4e459b237bd0d421b8a14dc0886153f0401458b21859125e0498074b01d601d74177d4a79a18e8becc21f8111c11320c2c8d76434f01bd884b42c590c2c8d3b4350235190d3c06a106a381748174e5e2a0814843e08eb179e080310c3189d0401458b224bc1c8e17242efb0400446ba10e810ec113208d88519430b214100a0a295e08d88b16430b2510c09008d5b43572357d0d3c0d3f06a3836e81bec06f90587a2bd8189c90c4428ca28b80c0205dc0c79088e0205214e4118c211e094c2cda130c84c2425297778200a5e60094a10560c2c8d3b4bc9a1a7818be4262162c8616469da1a811a8c869e03508351c0b4c0dd706f78371c166c85e442ee0c4e82002235d113c089f0228815990a80158208028519458b212601d0c89ae12ff04b2082b05194743226b8838414650c2c8d5b46afa1a781a8e0dba037c82c3d0c82313a080088d74ba3810290a7204460bb0a2368baf416292e0a17402e1504004ba3810290a7208c602228211d0c9c8c9e464fa19410c8a0c8e0324019280ca40cef034305cf50d02089a42a1215f880ec18550c888c8f4b5da19140c9005f82e390648033c83438b5f4235d0c2a8fff03288329c19ce0698044d211310c3c8440431f02f68142c0c17451f2349d0d2a848c03228192819fc0685033d040742a1411b11aec86bc434f01a841ab606de25c5049c09750d27034c018790c7c5b4a09d889d7451b826bd17be18260c2a86704338a1914191c0d2706978305918f641ea088c07fe0667819b00d205a9211ae858a430aa1ff81ffe0b17029c017e82dce86480653832d8199e066c034701a601a6e15990226211d5130e05d002420241c133e84ce45db028dc0c3c8bda18b5061547ff019e40d00068a034a0150916b68c16430522ed80c7c0abb2d37040042c52323c0cc80d0e0205212e9093c2c9a17b4305e18de313a0d8813ca1a7e0d6709230b2643240d0e82002323c0cc40679068705b040962840a429c014c82a1416290a7204b002a1214c4593417b85934191126008645063d8349c60b41804279441cc663418591aec86bc434f01a840dec06de0b530c4e86bb21af10d3c06a10b4fa1b7815ec2c3e16ee12e62b32098702672267d0a2a2ede0c2c86f6037d156c834f0dba8563a187915fc8d2f464706848200a2168086a08370b42214650c2c910002f222c3d1bae8af6034f01b800dec06fa0627228bc866c1465162c861643ff038dc0eb207a007b303e9c0fbc07be4b2082c3d1b748dbb46dfa1a781a7e0d47035c01b800dec06fa06c30363c0d98165b059b217580b480bae0627228bc15b60a57431e259410a2084f604e72276c78fc11b10a328b16430b216d016ce0556448f8295d0c780630189d0519458b218592bfe0b3642eb01690175c0c4e4517818f12ad28a5744ed8273828842bd815b615da2c410400446ba16290c2a95950acca11a911ac86480211022b80cf20d0e034a011d5164c8cb745b70325c0a84869902af01829182e8bef20f504004205219110c8a06552af904004abe219550c8a0644032701029088c05392b6f069e037b0c4e8200216290c2a8ffe0abe211880caa86450322019c019fc0d07034281029164c853905fd82b3909d8863615fd05884adb0c2782002235d162c87fe02da025980aac8f1f44d3011100a2415ef02352235908c008ae204306554aca81914199c0cd604c384ce828ca2c590c2c8b364370a1b891a7e06a1035c837d81bde0c4e4517818f117fe12d60a328b16430b21ff8147609f7027b03f1d1e3e8966028b05714166c86e14371234fc0d420df606f78313917fe18f2080087fe054d02eb8154c855543bc229bc0888159943240323c193e040a42308847836f21a8437a410050ffc08960aba85060082a8d3b434f01a981aec0dba06eb826190b1085e4042d02b3c1c6e073c03ac81e801ecc0fa70ac6221b913ee0adf1f8f08d74653832d8ac7421fc23ac235d0caa8cae4322819200cb20ca7023aa21fc22641ff81ffc0fff044b021b914fc054502ab21110134c157c465721920194e067c0557089a82002235d11ac846a44570116008c2408608028daf436c21a781a7e0d76069f02619084c10560c78313a08c011aa19bc26fe162c8b67096b046c428ca2c590c2c87fe0a42214000a080506070b039580e58074903ca03cf80f428f47047781884220011020a6ca548913ce09fa027f027fc149e0788477d21e990b10845905ef815b82a4c152a0a9c817912a688dd74a0c01a780d5206e00a0990c482e4840610dc0869e036d057182f22375d1bb4869e0350834ec0d780db60260246a42b8c1268137e8a0f02ea8edf866f232380cac046208d115094a8b053dc080285e446eba37690d3c06a1069d81af023c4130a08028b164a0c012f00bc88dd7434f034ec0d5206e0020aa504c129c2cda080294f84a0c053fc0bc88dd7434f034ec082a85d229df040142e20406129ce0dc7420aa351c6a3453cd203086e1469f81aa88964179112fe8dda435086bc858b2539c0bc88dd7434f01aa40dc01413166d05c8080c225ec0dc0869e0352035580d8406ee02fa81538153c04e5022e041e828ca2c3d161c8a4f0567852610b6c05c902e40171020308f2e43d321b8110cc09f7034f035580d6c06c20377017541dbe94a829810539108f058a42fa813941df48a0f05ef8116411ac8655432b219610c8a0c8e064b833680d0a0cde034b01379137e860a426c224fc17ec2c9a0934149f0a5004a9823102fdc08d48655432292ee82fa92ef825283be9141e0bdf022c8434046b4433832b41005162c85e446eba37690d3c06a1069d81aa40dc006bc02e902cd9290c04154a0981309083825fe12ce11af09850401428ca2c590ffc11a103f1038dc0e38073c073d01d640f400f6607d381f500fbc12e90a02a5060287614430a268105528a01413059b2253828c489fa052782c3d1b74869e035c04b5823624ba828ae04804871a36e90dbc869e035081b380d7851461ab686ae434f034fc1aec0d9e0a0e0986823621aa525cc1aaa08d88d3b4a2006a0834f01bd8a22418591abe8d47037c81758627411b10dc086e2434f01a841b740d5e25c505a40c290401423622c590c2c8af7057b012011ab686ae46af2357d0d3c0d3f03508351c0d480d5606bb01aa81b3c0df6035001b880df21413020aa3139166c894e0a0d05051086a50660c9c211e171c0896282b0401442b810a02ab429ec944c50404c342c59112c05b425130519458b213f80a400976022e018f116ce0b36429b02a7820f4100508d8861649d5847ed279c8af7057b012011ab686ae46af2357d0d3c0d3f03508351c1aec06d0036d01ba00de20df6035001be4189c93da020aa4f8027ca04c044a385d88200a1465086a041c083a097f828ca253812fe84c044ff810d42b8c1465235e04c244fd027fc0a40063c4603229e80ae28aa6454b8a8e8200a11b10a3293c002402356d1abc869e0350835d81b7406a00587a293c8f2410050a3289260871a36e91b7686de48f621a781a7e06a1027f0291c1a760d570358835b80d7811c64200a46cc58b414650b6c12e1456784cb909020926057b8438d1b748dbb436f236fd0d3c0d3f03508351c1a7606a906bf81b100d9006e0037801bd80df406b1037481af00d98134f0975010050a328b16430b21ff8166c85a802e102d7816be05c103df248790aac8aa647e3a1444147e044409a801055107c11af0427825f9244689a60319030f8145c0f1f44f70219826b8048a422a01761098a136243228195446b41ff8199c0cd6068f0261c176e134211ae87fe043d8110808988778432924bdc0c8a046a432c822f823ac110494cc1465162c861643ff0225813ce09fa04ff81480148e132f031e0313925d40b3642e102d7c0f7c85564553221980888044843ff020f8134c0a9b05d7812290ef08454097b88d689318b16823621465162c861642402356d0d5c8d5e46afa1a781a7e06a106a3835d80db40dba035501bc41bec06e2037c84c3d13f409ff052781480161e8af606272498c31e421983df42c59260e1309059b22e380b8c15c6162c889625150b1648d7825f9168e0b3642e1017042b8c18550c888c8f4322819201a4e0698030522f6830f41955195c8645032401910194e104a443f044c845b84e6866d019c0135e275a08c411aa0b442c5a08d88daf436c21a781a7e0dba03570438c2404100508d88519458b218590ffc1288440b04a542562048046ada1ab91abc8d5f434f034fc0d420d4706bb01b081b740df6037101be4161c8588457b014880a4a0c4e431e22fb816bc0b3645c702d1c0b8c0b4603df225f91f8e8866056f020dc13ee09cf08748784828ca2c59124c0af70871a110420700dba46dda1b791b7e869e069f81a841a8e06f6037d01ac40d7806cc094ca28fc243c8b5e24c1040148df01229106e25fa0a328b16444b0293c0b10903806dd21a780d5205a2059b22d7c0890155a0802846c428ca1ff824320480449302bdc21c6903806dd236ed0dbc8dbf434f034fc0d420d47069d835fc0d8806c8037b01be80d6206bc036601055235e124d44f3827e809fc09ff078fa1e1124c43f1e16bc301a162c925f02d10b3682c521ff80b5005c203df2219815bc046205fb811a90caa865843228325c0d0a0696059322f78305410050a32858a458b21ff812fc8b47059b216a00b840b5e05af817040f7c8556455323f1d109e0866056f027dc243c8511051f8488d145c0f1f423102fdc08d48655432c21914192e0cda033801a140d2c09d645932182917bc26be0a3084f1426ca13881536122a0a328616452ba18f0143e313a08028519458b218591ab686ae46af2357d0d3c0d3f03508351c1aec0dba06fb01a800dc406f9058721621082a8af602910293c235e0c4e44bf218f1168e0b5e166d040142362478023d810e302402356d0d5c8d5e434f034fc0d420d76036c01a808f2410051b7486de434f01a841a760daf035e0130912fe91af020e04158200a11b10a328b16427f0293c148e0588481c036e91b7686de434f034fc0d420d3b06ad836bc1aae06b106b701af009008af708db22c9c238204c048d781055088241c6080291be08dd84158200a11041074122a080288160254a11081174122a08028b16459b246b0082a91af02d304c08200a1090109c155a0802894e022090728200a10d483ac356d1abc869e0350835d80d4041e60802846c428ca1859112c110008718440820be1118089e017911bae8dda434f01a840d520d5b036201b380dc006f0037b01be81a9c06bc036901bd022d60b0e42c4215d815ec0522052781201189c863c4261225fd114c08a702060207c13bc086e48b801519152e2a9a162c8b66059b23019169c18520802846c428ca2c590c2c889608a602c3d0aec0af60240231390818081f02240155922a80a7b45b3115782fa84e688a3018f10a40130a0a328adf053b81514098489fa02900301831e410050a328a4f0261225fd08380401423622258223a854902402207c0890086e42a2855685bf81720203086e14371234fc0d4206aa036281bc41bec0d5e06f782e9c2258112b161f0a9a223b04014236214650c2c85220527844750a920480462722298114e063c44ef0c068200a2258154c8555421484488200a11b1162c8616487d22bbc154c85554214816d0221611070bc908661eef0b1646eba1a780dc04312112c10184370a34fc0d5411221b5e90aa0db10dba46df21a780d4406e006ed90a68236243810b921018437021b850dc4869e069f81a841b7406aa06cf01b601abc10e308710480822c82f7c11ac860a432c2325c34b4422828cc1005103e4356080285e446eba1a780d5206ce06d781b80214a881f086482c59112c044802ab216d053dc1959137e8c8e19bd10bd0c7904ec45672289857f42c59112c044802ab229dc0ba42cda145c295e162c855545532223c16cc29ee162c85d2054d02cd916cc2a9a1b740dd70587a179115340b7f080c21b851a7e0d9e036c01555154c888f14f7069e069f8375c0dc210180bc9046c428ca356c0dc00480480c0249815ee05e44587a376d0d4436fa10dc25fa1b742c3e2118185a174e313a21162a9a0c2c86ae46afa34fc1a8e06d8037c82a99174e0aff189d0926057b8b0f8200a11b1104c043c043d02078203086e1469f836780db00a7b0aa9046843228655831f061e8200a25fd0984841c021a041584ff8571832286708260220dc24541005162c8896049781260081a0410043704c08200a2c5912fe84c245a701070166c8415453d05b58200a11b10878087a0aab046c47ff81c440e64120208d8879a07130399c2404413c1d8e0e8608228764858b217240b880e9b07a78b36820021ff80eb20f6608150bba0f550b1645c382df859b414650ffc0fff026b026b81dbc876142652263d09382e7e0dc086e2434f01a841b740d5e06f7900f82002235d1ffc075403ce01eb81f3c40860ac88566431a0afe82002235d1ffe074e079781ea008ea840a465b21920647c162914fe05310567217e859342c5916fe401e1bae8ddb434f01a881ab606f606df011b10c2c858842c4a2bd815ee0c4e42c0848082e20b3682002235d0c880659020523c981eae11d6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20705 24800 == neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| neg 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| neg 118) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20705 24800 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 4 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 10 (by decide)), (sz.holeEC 15 (by decide))⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 3 (by decide))⟩, ⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 3 (by decide))⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 19 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), (sz.scCapC 20 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| neg 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b106 : f 106 = false) (b107 : f 107 = false) (b118 : f 118 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 47, 65, 78, 85, 87, 152, 174, 212, 214, 237] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 ||| neg 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 237/2=118 by decide, show 237%2=1 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b32 b39 b42 b43 b76 b87 b106 b107 b118

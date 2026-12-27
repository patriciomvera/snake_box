import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 78582687194285503361908741) (leaf 1105927))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452418818180))) (.fork (leaf 118482109776551452888604804) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 95118293082253)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 119691183188135269071143044) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 114908697043081)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 99516339658901) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 48929945346069) (leaf 48930482233367)) (.fork (leaf 48930482233365) (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462601)))))) (.fork (.fork (.fork (.fork (leaf 119309428007063) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085293949090)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128105521160329))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 95119232770189) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131404458746027)))) (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 64324987412517)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573477) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 30239992635415) (leaf 65424633258007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 105015642742935) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 132990990575935767857922200)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 46734412128261) (.fork (leaf 136616439954784637960077444) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821735768159698950) (leaf 127008023109831))))) (.fork (.fork (.fork (leaf 118211393151111) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 44535120453701) (leaf 40136939708425)))) (.fork (.fork (leaf 57729796874309) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 1695823) (.fork (leaf 43435743043599) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 132506252353743) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353681)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 134705007206549)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426781003847) (.fork (leaf 65426780905495) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 66526426882121)))))) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601379020) (leaf 143870437670901272314216604)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 105785658228184424664186910)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123709890961617) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7718330435) (leaf 7718330403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404841)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 136905372803241)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192074449))) (.fork (leaf 132507057856721) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)))))) (.fork (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440295513)))))) (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775456441)) (.fork (leaf 136905641238745) (.fork (leaf 136904835801273) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4210951) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4358437) (.fork (leaf 4227369) (leaf 4260137))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4227377) (leaf 4210995)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4325717))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4276581) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4473225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))) (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4555249)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4522493) (leaf 4407807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13825064971)) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704)))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 11275034664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 12080078900))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 16107044931) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 15033172059))) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211)))))) (.fork (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161105cb4a4a654220a4317888310a7c531dd304364b8a62c221e1b111482bac1862169b05b8488a610020a1b1614c5dac16d60a409214c58d414e938298ff887f444791302985ba831543ba93fc984768290c62920c4293e4c78d416da3bf106b64cf262ea6172c91e4c5ffc3ffe25c912f8823fa4b9325f110e44e7263c6a161b15f88246a43931fff0fbf8bd044d9136c985a685d424d930b6b0ef58296c2eb60d070ac382b1c620216110b0d8786c12360d1b047582bac3dd615eb0b8d85a6c17760c470f3882dc45f120a4306218a1244c91314985a98764c194a1703040185a724c930801047682b2418ca1d930ffe85a741a7a093d1c24c28841481284986648274c1a2a0b530ec94be26169a2d890fd6833243b260d15059285d427b130d3904c14b626100235898520823b415920ba5063287e9465120a21046a828f47513169d04c18c9c2651308ed0b1e87fa2791308ed051e82b526913092b040e492261496094b0599826cc1a660a0b0f40834844e131f69068c4ec262ffe1fff1cf887fc45c121f7f047f89426421216109c84c221c148215eb04f548426143625711bb84b8263c6a25f10fa4823242c220a1b0b0d8246c2ed608eb0f7582b1c3ff60bbb0f038c4041ada0b6d068a8efc62ea6276095f8c23ac3dd61ffb0f0385cb41ad935f18f638c4024be31f4d14b84e7c62ffe1fff1ab88c40475e21f7f047f89bc66ee216109d78ce704151216110f0d8246c15d61eeb0b4d8781c3e9a3d709878c57ac3f360a889fb8cd5c462012f719070820026ee30a1b0f0d8edc62ed60aeb068382b6c7f613d718bb887e242ed9357197a082b1a4ae33a6118804e5c63fa60b1294b8c2dc462e338e10b4d485c614ba1f529f38c23b418861675042183174147a0d7c9938c3174108522718fb8834cc11660b33065987b2c19e61ff50fe685fc27f6330910b4c8b6043d3127b198088581a77630a1b0f0d85dac15d60b6b056d8d6c6100225b18b4c877a4148129b184c882ec2636309210f68876c27d631f6d1ca887f54124217210f40834cc11661eb30599832cc13661dab0535824ac522120b185898207414d60cb30b1549cc63eda086b053582ccc19660d2b0b15820743bfa085c9c98c2bac19d60a409898c27a414c9213184768226414421e5d051e85a72746308ed0f1a87fc42b5a1611050d8586c1236176b047587bac2cf60b7b0ac382b1c3ff60bbb0f03858d462020b6d053a879d41ada08cd049e85cb42e2617530f418db463f4a0d149368c784475a3169b05758786a65a31f6d0fe58ed443e661ebd065e828ac103928d18bff8bd443f720c790f174bd462ffe0857043c8345a76a317cb0fe582ccc3e661dab06358c8443fa61e629ca8c7db43dc60a4b0f2582ccc2d660c2b043585eac642215e3188848946197a081c9e28c5f3416252c518fb68775417aa15bd0f908348462c120518fb687b8c6e221dd50f218250c3c9633918b3185acc2f553d918f088286c2c36176b04758566c18b6164905444fa463e660baa9748c570c103936918f5a877542e962a918f998592a652308b905cc85b6279230c07179082a226923161105b68246c3dd61e069848c23b43f7a0a7d0b4e4bc4673c208ec9b88c7db43b7a1f850eea8292c3c960b330b59830ac10d617ab1488cc84462231fd30f318258c114636118561820724c231d931d08c7ff42d392a119170823b264231f6d0f718e04416261e4304a18598a702317d30b918798a60230aeb0b4d480463ffa1d929ff0c7db43e9608cb059987ccc14960a2b0eea8f786197a2de18f5e820726bc3165304ae8580a73c336e10b4e878f42e0608e30b298764a6dc308ed04ae87ff411c616d30ec948b8618fa17bd0b4e4b3867842090a9a70c35742cba0a429c70c2bac3c3616109870c2a2441c30a4105cd82bac19d5376185998242a4ec308cd0b964ed861a0e17070bb582bac180e3b2106b64d5861a421e8092b0c210c18860c5d0b014c5863d022161840e8f9863d6609b304954d9862b321f989330c9d045b413a618bb582b1a54c320411c2088904518234c114108d08463420c7917d088e8240c30ab9061c4fe862dd21e8097d0c7dc4133e1fbf0bf84ee8611da0afd0b7e8210a474336a10fa682db25b431e35050d85fec3c220c490b964c6863ee217ff05cf829fc2fe136a18fb88f2842fe217a716504ca86185a3ac09150c28b42ed93ca18fb38b2863e9a1ead0b5685db476420aeb06758dc8454412f218bb58566a6e43080105508290276430b9b0f638d1026643162d0ec948c862eda0a4306218d4861aa609d30ec94e4861496164b059987ccc3e96174b0eda87cd474431e0319604a8863e9a2c209910c5aa410b12221857582b6a78430b330b854b0867f82176c9a10c7dc43e1e178f0bf84a0863ee2161f0faf85fc27f8339c11de04bf063b861f6e9be0c7d2c4f830b3305254ef063d5a16ad0544858b418921d930f088a204158d39c197a08566a53830d530ec94c70617361ec71d604fb063d0209b30f594db062b360ac71d60c2a2455831dad0ec94cb0613fa08429160c311c2bd60d1b0b084d3063ee215d7059b85fc251831f71044b8565c2fe13f4186838bd062ed63741850d858424e83176b05638764a56831f710fb6895042fe217bf0f3f820724a831f6d0f4f87e7c10393141847682b7414aa169d043a831743c0608429520c7d34155a0b6c9120c7dc4199a089f0bf84d1063b26162d05444e1063ee2085f04bf85fc240831f7105628327c2fe137818fb885c7c3e7e17f095c0c7dc4143e0b5f0bf84f60616ea17d496c0c200416d60d070520823b42fd216110b4e8346c16ba15eb06238290a550308010476877a417d20a410b4e8920613d615eb04434a2062ed60a1a9840c2eec41031eeb048d858425e031f710bff82e7c2bbe0a7f1980c7a042fe208b31680c32cc19e535018fb887ffc153e1dbf0bf84c4062ffe1fff1e0087dfc11fe0aff0b4f82efc10660a330ec94f0062ffe0c330b19824cc17fe179f0b3f87bfc3b25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d58b2f8a904408939d59e8a85f1418be0b1f152087c7c16ea30d4936ac20943d720ca9058c85fcc3fe60b330f998582c1a1628d58acc8216261ab08ed0f1a82844482a0d610b708ff942d3a0969056e87b6413fa2155068c85ae418de08830f9c485563eda17f30ff982ccc3e660c2b0ba5820742b2a1eb49e2acae543fa61ec304b1876ac2f560b330b59834cc3c963795861a8b9643b2a1e8095cac7db43dc63b590f918328c1626086b053582ccc19660a4b0b158ba56186a36958aca820724d2b0aa314b24ea5610021fff060b8785c112e0c97054b8565c172e1797062b8309c1a2e1f170f4b876f458520c0705b688c947a2b1ead05444b4562ffe1fff133285f142d3e1d9f0bcf8297c19260a93064b87d347bca1611050d85dac16d63415861888f92482b0b690bb4834e418dd301584ae8297414853fe584768200c14861e5d0f6c4ef962ed62be585b588f9267cb239905b548f96148208009ef2c20043c6a1611050d8586c3c36091b068d85dac11d60aeb0f75857ac16d61deb0bad87f6c2bf60d070ac38791c3ff6169b0f038311c12e2176d152085cb4101a0a411ddc834e43e720883061082e8c2b1929658ee1826547e3216630ffa8294443d126658bff8f1943dfe1f971132c8b0477413c658bff87ffc7f4a0bff047f8215c3e9a3a251b5c4fe963ffe35a5057f88e9414ad3ba590408781a574b0ae90fee4ce965a02162a91d2c7d34744a39c11d5c4d6963ffe2625060b8785c112e0a970acb82e5c2f2e0c5706138345c3e2e1e970ede89292594b08c905444d29653820a429252cec943e9a28a5919282a243d5a0b6d06038dc962ed60a5b05644ec9610e21fd1054488c962b36176b060385db454820bcd04cb82dd4132a0a4d0ee18ad14758926259a128aa12744b3a85171c4a8963eda1eb3121c826cc194634889a12c20043fa20c3118704a0963eda1ee30525834ac5cb21dd50f408295411661eb3121c832cc13661f230535824ac1626081d0f618314c1352085c9b62c7f44151126c58af58311a758b3f450f40859545cb2205105258592c498b0b330f998332c139620c5857a857d27e8b0a510f9087fd4186a2a9104e54ad163dc60d330459890e416660cb30f91876ac14d6314594f482c4a428b1eb906548786416320ce90f9087a047b0a0d330efe82174688b0b330695491162caa3fe1043a4a116179609b30ac5481163eda17150f8a8225412be0a4d05ba8e4843ba9238586aa820727b0b1f6d067482ba462c125858f4087ecc530b0b3306994c6162fe61ff3059987ccc2c160d0b1b304ea16119234909542c7ffc6372178d1b5c85dfc19fe08e70f9b8213c153e0cdf0edf830bc3bde21390fff858fc10021f710fff8e70415121e491ba085dac16d61deb052d85d6c3fb60d070ac382b1c2c220ac90f0d87cb445821fad0bd682bac3b260cbf0b4d82dd412e21e91052087d0477721dd91fdc8f3e43bc20a730b3982ccc3e6615b30b99823cc3d0217f10f54876543e420b610ba04f3e676f21e810eca87c8478f20b690510822e410aa1e031ec08df0410e93b798fb887db41a661733045987acc16661f330659826cc151608cb0679824ac628217f1040e830942b8609a9067c4f1e63ee21ea91b1c87c8416c209190bf8881e674d217f29fdcc23b418860a4304418e842777308ed1adc8310c13060d3d049e828826b7308ed19448288419aa3a8898dcc7ffc5d7236b904274bae6767236b98fa68cae475730a890f568a6626573159b0fcd85dac2bd60b1b064d8301c2b8e097105b685db42d5a175106168764a76731fff0bbf833fc11ce1f37054f8337c3b7e0c2f0ef78f8e442731dbd0b1f4f8e678722e399ce082a226c731ea90eca87c84123225990ba0488e63e661db29e1cc7ffc3c9228390b1f490e61a6630191aac4a0e65e822fd8981cc23b479122299056a4bf6614b60ac7056487db43dc61fff0fd685eb43b260cbf05c982dd476b20ca30f9182c4c10d60a6b0b3582ccc196609b305458292c1166162b05798b9643d02081d1a8087aa42b860c250428833e276b32659172c8d56446b31e811eacc76543e420c349aacc7b8c1a6608b30599832cc3b560a6b1a2c4b9661a4236598b2a820d24cb31ee305258792c166616b3043585eac68b30b13122cc5f4c3cc5385985ba8315460522269041a4fe6615d6170697ccc310c6f330a4313ccc300c10062b998ec985c0c2d3923998bb58301a7b3330290be74b6662e820b1912ccc8ca43b6539998ad68a6662c220ac9050d85dac14b52e998fb985fc26d333a990ee18f26275330cef14b487bba65331f610bf848a66127a0c429e4cc7dc45fd23f19104c85fc41a221f1105fa482663f9a23189f8cc7b2c13960b330f99821ac175623e8998cc5f4c72e123198ee1831443fe92d198ee282f1414be0c9704e785d1442330d151f0cc26ec76e21dba9b0cc7e1c444216989d0cc2b943cc52a1998488b6a26433159b05cd85dac15d608db067585c1c503330911ad84c06616661fd30ed58798a5fd31f73057982ccc13661dab0b3588fa653d232109ef4c76ac12c52de984dd85fec180e27c9068a4a7a63fa616c304b1487a63b5617ab059985acc1a661e4b12744aba62fe60a0b0599826cc1a66094b1274cfaa43d0138e98ba28ec2251d31f6d068c878641a421f2104d487a0449121eb30eea826cc14aa348896b4c7ffc3e9a084e92b4c7d3472d31fff0b1f4a5a672a2302898b4cb144103a0a4b1734c2ccc185536698659899a619e617f09d34c2ccc3ee52a698505826cc129522698eca8d58278d31fff04d7825bc104a1eb9065485a942ed21e190bf987fcc16661f330b858342c14723a210f2c4b6a611da0a43062187c0c1906261098d4c7964435333290ff94faa61a4209550fea4daa61a6608b30599832cc3b560a6b19084f2a63e9a25289654c2ccc3b5534a984768c24414860c430f8185a743ffa0b5d0ec987a64158e2b298bb58236a66531f33068548ca63e661ff29e94cc2442d3235b11898494a63ffe) (ReplayFast.packedGroup 6 0x1d9f05048a90c434609a11dea8273a43472d19050c89a8c61020d149351c5914118a2d149551cdbf45a462a431fe1826846e420b6b067585dac15d60c0705c382e6c16da176d1dd08310c684609d30ff88ec825a473f3d0ede828da4a47083105204e48e7f8609a11b9082dac19d6176b05758301c170e0b9b05b685db477423a431a11c2a2441060cc90bf285914118a284c9fe1ce3a4525a27c29be1c3124610527c39041827942c8a266499e1c7db417f22f430b8a87c54112a1fd70f0f85d7c3dbe2a43187e858846e42165f05b585dac180e0b8705b685db454821f2d05e68257c16ea39211ec04bd0e4bfa26031521857bc2fde08ef187e826846e420b6b067585dac15d60c0705cd87b1c16da176d143e8e90e3fe2302c9521c78d41a8a364d05b685db43b9a258305048324c73fa09bb0add876ec2ed608eb057582dac3ff6169b1b9085cb43ca2177092c1c820c6c9a0d2505b685db41892162d18418dc8416d60ceb0bb582bac13760b870f638345477421dd30ec94c20e4da23d709041cd93416da176d15818dc84760739c118fe4ac0e16d60ceb0bb582bac13760b8705cd87b1c77420a890ed6833243b261753068a4980e10020891064882a44161217090f5b85b5c1a8a0d71064d82a6c2d36176b047582bac158e0d3b0b0382db42eda32ed16fec5d4c3ca609f892fec25e47df939fd8ee282f141a2931fd9c748e0a415113efd8bd18ebf46dfb15cd0b9b8b47275fb1f6d183e828a42c520b570b878763c149e0b4f1bbe8c3f671d2292d1b268a47416d9377d8f7185884134237210ffb85a3c16d60ceb048c85dac15d617f306058301c17361ec7059985acc16da176d043585eac50fa1ff11d908234c149a3144943ecca847c39307d999e8fcf4777a1d9f04e789ef613422d189ddeceaf46c9a176d05e68a4b41342092f0fab87f3c179e1dc3052682654579a395115208f662757b364d05b685db4617a09a11b908f8742c5e0ceb06168e0f2617b38e90b178a4727e7b080104488235c2e8a09a118b885dc2667b0a19100e8a0f4146e363c9a9ec326c2d36176b057582b1c2c0e1f87171ec8c8416d9363d858f8d93416da176d049f8cc74185a251d1b90833ac707b0aeb18e04a0f657ba1dc505e28775c509a0d1513eec26ec749a0bba95eecc17455ba364d05b685db4185a251d1b9082dac19d6176b057582e1c17361ec71dd08eb0255bb08010476822442d221eb71d2e830b46aba176b05638764c2d5a0b6d05038781c11d61eeb043d827ec2c8e084710ae4d57611da1fbb0f7d82e1c148e215d972e8aeb43c192e5d8476878d469c21f949d2ec23b43c6a176d0503823ac10f609fb0b06828342eba1f94982ec2004663a09110448832442c4e0b370f5b85edc3b860a4d04ca88bb4179a17cd0bb68301c140e16070f0385dac11d60aeb0f758341c158e1fc705e385a6c108e0d7104f285f94563a2145066b8e1d43b2616ad1a564ac766d5a1ee2998ecf4746c9a0b6c9e8ecd4745a3b364d0bb64d4767c3a251d91608ee84523b2e3904648332455093e1d8f1a858841542372105b5833ac2ed60aeb0bfd82e6c2e5a0a890ba9823241992380c900ec7fc410120a091b2682db42eda0a490b16828b46c5a31ed1e7688b043ba63ba113304c7b66e420b6b067585dac15d60b870f638ee8465db16ad0ec948bb63b862b6c9e76ca4b4182e0a970acb87e5c18ae0c27163685ab466da0bcd13b6c770c149a2b6d84ca8e4b266db1ee30bb68301c140e1e070bb5823ac3dd60d07056382f1c108e1d9305c98e1d4162e1dc30526826545d592c6d85b68301c140e1e070bb5823ac3dd60d07056387f1c178e084719d64aeb6602a1e2299d6c7b8c3b860a4d04ca8e4b4179a17cd1a568764c70ea0b171756c85146d5b17f3060582ccc2d66086b0bd58f2b616262cad8be98258a695b1f6d047687b8c11a60b130435829ac16660cb30ed5858ac2cc60d23065182f4c103a17030f4e85a72725b269515e64a4b66c9a0b6d0bb6858b4145a202c9b16c7a5c6c9a0b6d0bb6858b4145a173f10168dc84127e0ceb05758c0b62d5a3b209016c8b045b423ba10bb58566c77813bcd861882902579b1ee317668a7a412c617d30589821ac14d60b33065987b2c159620c49766c76ac498a0baa9366c5ffc3bfe15e704db8253c173e15df053f8215c1a7e2e4d0f90834843d020d33045982ccc19660d2b0535829343dc62a25121c8570c13521595042e87c8c2bfa0b129726cb1346c9b0c070f038e9362ed61eeb05b58246c789b37210b084b1362ffe0a4d1520886343d7d284d8bff87ffc5a2a16210b3887ec418e23e8d0bcf823fc10ae372105b5833ac2ed60aeb060382e6c61e9218d85ba8f1527d1b08ed0fff878d4761a17430461828743e260aff052b8dc8416d6176b0fdd87bec2ff60c070fca85db43c1a172c9d86c7ffc701a0aa1060b8785c112e0c97054b8565c172e1797062b8309c1a2e1f170f4b876f451492a0d85b68301c2ed6159b052d82b241511240d97908301a701b1fff1d4a8dc8416d61f6b0675827ac2ed608eb0575857ac10360a1b06ad8776c2ff60c0705c38771c2cb6083b05cd8276c3d8e08871dd08d3d4185e09cf187a4b3d6117a0a429a7ac7ffc41ea1def04778c3d67a2a0b6c907ac7ffc3c6a2c350bbf833fc11ce1f37042782a7c2d3e0cdf0edf858fc15121dbd0f2482844159216e11d3a82f3468e93a758f1a828441ac216e10bcc89ed468eb38750fd68764a70eb08ed060187d4c10860a43052e820f42d3927b58fb6823b43dc617ff0fff878d4165a0b9306a98210c14861e03041e85a743d3a3fe505cc85a0c197e0b75131a82ccc2de617f305a585aac3b5617fd0f5a876547b0a0d19048c8239419ca1e6505b2894d43e460ca31058494d618c60b7906bc87624140a350105c587ccc11e526358fb6830ac1156081d06518295457492c3585b685db43e5a0bcd15ea822f418860a4304e98354c3b263bd58ede82c7a57ab35d51eea8567c7a293dd59cea85c3c7a29))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbf0b5c87da413c215a5051c4fbee3ffe20bb0bf987fcc16661f330fb98582c2e160c2b04558342c5b7609af041287ae41952297b0b838221c15d615eb05cd87b1c13d60a8918808dc844776382894bdc7dc43eda08ed0fff8daec103a1e9d0efe85a7410b21e590f81856643ec20cbf0fb482784147215a50bf84feee5e8227ba97ddc2ff43b4a0b1293ddc566c158e31fd188088eee13ca16451e324b6ee3eda08ed0bcc8d16c133222bb0b4e87a74103a36bb8b7487ffc2c7e0d55065187f7245771fff044187c0c12de0cbf0b5c87da413c20838905dc7db43ffe353b1a2d8caac103a0c2b05998292c7eb62d3b8b5c89c226a771fff181585ba412de0a830b41832fc2c7e0b55151582ccc1156086b0fee8200414821ee3067582bac3d8e1d9305c98ff6e16460b1297edc7db43ffe3d6b142d830942b221ec905d8825cc1ae60b73059987ccc2d660d330615876cc2d160c0b0f258916c135e255b1f2d8ed6c3d021f411a2d8caac103a302b1fadc25bc2d060cbf1e79858fa76b71f6d0f548d9ac16c20cf9040e82e742e81255b8fff835d411ea0cbf1bca858fa7cb71f6d152d8b86c3d02366b040e4a96e3eda1f411a2d8a66c4b36081c9a2dce4241001245b8f5c832a41631285b840087db43ffe3ff319658e9ac135e21eb100d8f26c3e82259b040e8e4245335259b84d4833a41231299b8400823b415ba169d04018b0a410020b8704218c40472621ec69e4dc7db411da2e1b040e82b746cd61e810459832cc19e635010f2482a242b360b9b0fcd85dac15d615eb05c385c1c2b8e169d18808200c10852e1b84d482c6419ca0b650ae18258c3b560bab059987ccc1a66168b0f4082e4419f1201b840087db43ffe20eb1b758207413520b190b5c825bc2d060cbf0b1f8290416ea1f411c85487ae3ee2162b11d58d1aa6dd71f710fb6833ac13d60aeb0af582e6c110e0a89195587924103a33a50bf8483ae3ffe302b04b785a0c197e336b1555858fa66d71fff1395858fa7ad71fff0b44877247fe609af06708cb2c5196274b1ad5858fa6cd71ea905748246274d717f306058c6cc166616b305c88f1ca68d70c2b0b15824ac16660cb304d9825cc19e61eb31a8087a042d920b9105d848eae4b160cb30b64899a26b571fff185583004636632ab1505834642d72096f0b41832fc55570b7512a54caae11da1fff0f4e826a42d3a0b19044185ae412dd30ab84768bb2c4e56169d0f4e8ff2a4e571fff151582ccc1a661f730f408d40417222e730b6482dd417620cbf05b985a0c2d66096f06058c0aa54571fff0bf98292c6056096f0b41832fc16ea282b852a820d2605716b90474834627f971f6d0fff8e42c103a0b750615824ac197e0b3304d985a0c2fe61eb304b787a042d721ea9058c4bb2e3ffe0add0f818e42c16ea0cbe9965c7ffc1aea08f5065f858fc4a962e7319a54a32e7e9631011da582b1a7e97274b18a58d92c1885274b86838ed2e2ed62b4b850d828426697390b0f40829541a6627c1041a4952e5cb20a4b19f98792a62971fff0b1f8a92c1086364b8623857ac1a360a109525c7db411da09fd062e85a7415ba0a3d1785830046366268b0472833944b16081d0ae1826a42b2a09631ec5c217417561f3305954962e1856162b0599832cc12e60cf30ed8823446a01268b8fb68b3cc1a3209a90f60820741856162b0599832cc12e60cf30ed885b246a012f0b8fff8e42c16ea0cbf0f1a828441436176b0b3d82dec2c6a16749c85c7db45ce61e81069987acc166609b30525824ac5d292a0b8fb687ffc2dd21f69040e825bc185616830599832fc14963cf29ff9c7ae419523373058c85fcc181633f3859985acc3ee60b7311594d7ce14820b6b0bb585fac3b4131f3841288bca43e71fff06b083384135e08250f5c832a463520b189179c32a43cb13cf385ba8b96259e70b190fb685fcc3fe60b330f99830ac1656081d0ae18565410b93b738fa08290256e717250aec4cdce3d720ca917d94f5ce11da0a43054c82d741ad13973849085c843d0131739fdc82a0c3b253e738fa2894225ce70b910eca830d414961e4b059985acc78e71f7305b98d40448e716c905d84e1ce1a662a2505998565414960c3497d9c2c642fe60c0b059985acc1a661f7305b987a046a020b910b648a6ce19a21eb098d9c5fcc18160b330b59834cc3ee60b7319594aace447217409959c7a04456735011e59c2344596716c90ed84d2ce3d461d929259c20042d420a409459c2dac19d609eb0bb582bac2bd60b470f638221c5251333391e982f343f120c4916198784414361e1b0bb582bac16d6169b1a0a825c24c6708ed06218210c17a60c5d0ad185a7258671fff0b1082684185e163f04ca829343b862bcd1ca88fc6452ca1fd50586857d247a71fff102985dac16d60d0705638dc8471d20c2f116087ffc2c7e2e29040087b8c2fca2d530469829043e820a4d0ee188bb4568a17cd0f4082c4c563a1ea90f90821ac16320b3306728f7a25aa71d9305c98f14c3ffe0b890f0882654149a1dc30b0d8ac7411d6214505e38e1d4135d3c538400829042c221e1b057585a6c186209709029c286c10b60d5b0eed826ec3d0e0b870ee3858443ee21ee30fff85884134237210617858fc19d609eb0575857ac13b61ec704438cf8c69c60d151a0982a943b260b931c3a826bc104a1eb9065482c642fe6080b060582ccc196616b30fb98762c1856086b0fc585eac6a020b130be985b9412921f6d0f918241418c60ae917484d04e11da1e350b898574c10ca0c43042182e6418ba09690b01833842db133e38f7187ffc114a17250ec9826bc11a61eb9065482c642fe60c0b059985acc10d617ab058987f4c3d860a4d04b14d38e3ee21ee30fff85f9418e21dbd1bd1859241ac20ce104d7820943d720ca9058c85fcc3fe63185059987ccc3bb216a50bb487dcc3b16086b06858f1a46a021e5906a482ff4120a1f2305894e18e4f4633c30b5b8567c10fe2a431c914de8e18920a1093d1c22f455460c890ee282f143bae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f870fc182b6410212bef9e17823642ed60b870fc14b7be13761dbb12f7c5dac545d39ef8fb88f35c7e1e2e730f40859542da208350ed88292c2d9222ef85998ba6279df1ee304b985dcc166609b30615821ac3f56240e9fb7c5acc16e52f6f99b785dac14360cbb04dd89cba66df08010fb6823b43ffe0b6b0acd8296c765e0b5d05208d2bc3f0609d31ed7834543b760bbb057587bac2d360adb048d85a6410420ac9040885a14197a0a89040e85a2417123e2f0f3887bda7b5f232f040087db43ffe1699041082b242d0a0a890b4485e24109208110f0d82bac2d361e71109787bda695f178704238311c11d61eeb0af582aec17760d1b1397ca4bc1a293b2f9ca787a641a2a232f866d82b6c11d60aeb055d8786c525f0ca5042482042425f22511f17c24ac43d609b30f598e5ca745f08eb0fad4a8be15d60adb196785a62785f08d90fc18cb3c6c31242f9c6789f3c49661e990b4c8df3c2ed632ce9be7c356c1ad127cf8476878d4549d2bcf860d8786c6a9d23cf8f71830ac2c560b330659857cc12160cf30f05829ac3f523501058987d8417fa298e9967c200411da0b6b0683829042fd2169c9c67c23b43c6a08db066d82b6c2ed608eb05758341c130e1f871c2748d3e124a0c691ca7834526a9f1e3512a7c5b841021394f84dd876ec2ed60aeb05b582b6c49661e989327c88843b753a4f847287962549f0b6b04f585dac2bd61e8705c38221c709f16030b4e85c0c3f05204f8615858ac12560b330659826cc12160a4b0f0587acc17aa16550f4085d84531f1e590b2c82ae42b313e8f8410829025d1f1eb90b5482c624d1f0c2b158782ccc12e5328f8fff877bc3b0a360e9647c7c846ac1348f98b487db2491f1f7104508fc3c2fe2208f86688b2ca7e1f1ec90ed882ec42da209910f404ac3e43d61ec90ac882ec27a1f0d33045987acc16660cb304d9876ac14d6092b12074b83e13321fd89b07c7ffc4fae1dee9d07c292c3c960b330b59830ac10d617ab1207c9fdc1625380f8fff8bf6c3bdd300f8f5c82c641a3216a905548f6124fef1f6d0fe98798c12c60ca31b084f7de11da1e350b3d82dec1a0e1635063a87d542d393ef79b90835143c2238291ce08786c15120aeb0b2885a6c2ee134f7847085ad249ef16b90bb485a941a3217f3059987dcc2c16170b1a80826642bc217d891bbcf35c3d013d77857582e6a5aef0c650ee982a24481a0b6c94bbc35145099317785ba85d5242ef1fd105644f9de2b361fc7161b82a224cef0a6b0659822ca54ef17ff069987d2c13561e8105818595410e9387784008338415120a410fd6858c4159137b7856489ede10023bb78b1882902576f1fd11beb4cede684a0b7091dbc2bac173636c496dbcf2dc100135b78eed82f6c2ed608eb05b582a6c596d3eb798788571a5d6f0b710fa4830c4756f2f7105444aade15d61ec70ec948ade2ea217709e5bc2f4414812cb79b9085dc2696f16b90bb483462716f1f6d041287ae41952245b136a8c614141617610b9a826cc5c6e094b040e829547b0125379de682dc2726f1ea90eca85d02626f0a89109bc7f4416e13e3794c287a025c6f0c2b049582ccc13660a4b0f598f6042caa1e80961bc7eb417a534378ecd87e6c11d615eb041d8571c3e722fd784328764a6faf1fad056449f5e3ffe2fdb0f7b85f2466ae08f51a834b75e6da20a889aebc200416d6159b0544829043c921f411a8087a043d521d95042885d0265af1fd30f618258a79af1f6d069987acc166609b30525824ac41af0c35041a8565414aa081c93abc2004171225230f384cd5e638e37a70b448855c62021ec70575833ac6e42357090abccccc562e35171a2b82e1c188e176b0af582dac1a362c579b908f2a268af08ed0fff8939c1886084304fe831742c7e169d056e858f44c4e09af0b928300c452e37210b3882dac19d6176b05758356c3bb609bb0f438276c3d8e2a87068a48a5e3c220a1b0b0d85dac11d61edb0fed82b1c16b60bdb04c38764c12d2341319484ac5e1a0e345b0bb582a8414363ca89a8bcdd9c458208ed0fff8939c3c220a1b0b0d85dac11d60ac705ed82f1c402e09af1bcc8d05e11da083d0ac185a743cba2b72900bc23b43dc61fff041287ae41952245b0bf987fcc16661f330699821ac1a161e810bb08796413fa0bfd052182c4c107a08d30b1f85a743b2633e31833885c249cf1fff10f983384135e245b05fe8770c563937678fff8dc842ce20a7105b5833ac2c7e176b05758216c13760b870ee387b1c67c60d150ae98764c172630670b248e1d443e609af04fe8916c3ea60cc3158e4c19e179a1dc304ca83434579937a78fff878d47c4e3fbb1b9082dac19d609eb0b1f85dac15d615eb040d8286c3bb60cbb05c38276c3d8e088718808d29c794f16e105084b29e3b2a0c349a53c2844614e0a431453c5d644a4d30a7847687ffc107a15830b4e87974431a0cbf064185a0c3b260b990f9287b624a4f08ed1fe48290c7fca0c0315cc4f89e544e3fba9713c571c2bd61f9a9313c7ae419522cf29513c7ffc3c6a372105b587dac19d609eb0b1f85dac11d60aeb0af582a1c170e177b04bd87b1c110e163518808310c54221fff1f3888634197d31c78fa0830045e0e2c471fdd8dc84490208ed0fff878d46e420b6b0fb5833ac2c7e176b047582bac10360a1b054382e1c1076177b04bd87b1c2c6a310106218210c54220c5d0b4e858f4142216e11f3885d64197e17391e79825bc2d7224889623c7ffc2d12163f19438dc8416d60ceb0bb582bac10b60d5b0eed826ec3d0e0b8704ed87b1c620233330421859c414e209fd10f98cf8c2c920d1506a98aa1e68261d929943cef9410020a1b05c38784443e60a4104fe833ac10860aeb1af84bc1e3ffe1e031f7d85a2468b62907169d825bc2d063507865f87ffc431a163e9483c7dc43eda08ed0fff85fcc14160b3304d987dcc2e160c2b04a585fc447f6169d0f4e820742dd233fb065f85a0c12de16b90ad287b84147133fb9e798e5a247f71fff044187c0c12de) (ReplayFast.packedGroup 6 0x7ea104998341c47326410af08c23b494225560a708ce5cc106976118fff87d2c105608ab043a87f7411460caca508c23b42c7a5211844c8e38415b542119cb49e044127e3f413a085304615860962ba08c5ffc61220d3eb208c57343b9a0d6cbc08c5ffc19ea0d3eb408c23b41152171928b082bf4adc20b832ff0cfd0461216fe18485876ac3cb21f650f3159f861a660c2b0f4082e54bdc16be18fb887b8c159a09cd049b82bdc156a0b4b28f085d2a9bc31f710f7185b142b8a1ed70b97835dc2cb2090b06859478616661f3306998592c527d5ee18fb682074c34209c31ec555b86100208ed0bff87ffc3c6a1dff0af3826dc129e0b9f0aef829fc2cfe16ff047f834fcf2c2176b05b5877ac2cf60b7b0683858d42d3a0add041e828f49d421ebf05ba82904cac267618fa09de8414417b618615878ac166616b30f6585b2ceac16361869587cac166616b306658772ceac30af505fa555867e82169cb2b0c5ffc149a0d3ebcb0c78d414361e87040883364140551618400823b42ffe1e35235085dac16d61deb0b3d82dec1a0e0ac718809fa848b420a410fa0936843bfe15e704db8253c173e15df053f85bfc3dfe169d0b1a82b74107a0a3d069f93a8414421ebf05ba9de84129a67a0bbd0c5ffc8f4267a18618877da8f431f6d042299a04c302081d0aca89fdcc74334ff228087c8c2e42263f061a5368611da3091067a85bf4cd4145a18bff87ffc3efe3091047f526862f4a162328d0c79e413f161a18fb69c60410397ea18bff831fc6122167ea750c7dd42ce976a18659829aaad431ead05b659a8645820842a350c5ffc3ffe081b050d82c6c19360d5b046d824ec13760c07054382e1c148e1dc7245087bfc3efe0933067a8ee82914308010bff87ffc828209090684879243fe27c212e1085dfc11fe0cff047387cdc109e0a9f066f876fc3bde30910b1f82c1c2e0e088705c2823ac15d615eb05f587b1c13d631012110831943e921d930b0882e4c1aea0a410fa08288410aa6a210f7b82534e4416a2185b88db243ce172219a7f884fc3e46263ea110dc5041a297c2186348d53ab84317ff316085e34c7821fc528a0878441aea0cf50af3826dc129e0b9f0aef829fc3fde0d3f0bff82e143e9a1df704ca87e443b862271067c8e5cc2d162a91061a58f0611da6ec134e087b1c15d617070b4e828f4b3820d150f3685842b3831f4935a05a70662020d1506328764c2c22166d0fa98353412456ec18476878cc10fa0b63068a85a7418ca17070b0882bac2cda1ec7362058b062ffe71412ea0834543e920cc905b88584412da0cf50fba82f343bfe15e704db8253c173e15df053f85bfc3fde1df7069f82614129a09950ee18da6457996b41840085b1c3d8e08eb057582fac19d63848aea0c2004620216c70f63823ac15d60beb067585c1c148227b710985c506102251418f1a87d642dc141418bff87ffc88021dff0af3826dc129e0b9f0bcf8577c14fe167f0b7f823fcd1021689069f8293498815c418b2885dc2d8831f530ec95310611da17a304be82b74107a0a3d0ac292102d0830a310f38521062ffe7f810efb87d3480832bdf0bb85fe06df020d750b085be06100217ff0f1a936043e827c81052087afc3ed60ceb0fba823ac15d6177b04bd858d4155a0c74a6c0c7db4cd026181040e85654102217ff0670876bce30329e904e19da02c3030c2b049582ccc13660a4b0f598a4faed031ee313988f2b2cd031dab0bd582ccc2d660d330f258a4fae50308eb0b6354a063b1a0b8d06a685bd2f90316550490820d414961e4b059985acc3ee60b731e598c682d1030801047685ffc15121d9b05cd87e6c11d60aeb0af582fac10761ebb067585c1c2b8e169d1880820f4147a0d3f3600908043bee0845308082902ea03213f131f994063e462658a280c7b8c3d0234ff0459924063e460cb32880c29ac162561018fa0878d42c2208110510835d42dc21f5904ac834542e7209310f718299411a6263f1e878a4fa840308010520830c414416c01840085ffc2f1a094d129b877da88031fff0f3e87ef461220b070b8387c1c110e08eb057587bac2bd60beb041d85cec3d76094705cd8276c3d8e1e3b04f58c40473fa2aff0544857343b9a0bbf067a835b255ff16091e7f88bfe19c208109e7fc766471fe08109a7fc90e44cb2293e9c7fc20043ffe084905c48312414820d69068a87d0450fe0843183f835d419ea0d230f6985dfc19fe0a9f0edf858fc3b260ba3049882e4c4eae0a210f7b82154108a094d04ca899643ba9287f8ec18584260ff1fff0421835d419ea177f067f8239c3e6e084f054f8337c3b7e163f04d785ce45d7e178d04a685dc43ded2ebf915f8764c14ca1f53057c824c4110922bf8fff8234c2e2617a50f3c8561413f20cc30b11898fc767e1ef705a685dc2767f213f149f834cc70e62a25059987b543bfa0d2b042e4a4fe3d0239731653484fe106a1dd51cb9856545449263f9d0787b8a747f0ce104ec4a8fe659e176b050d8326c77bd2c3f97ef856543d7a15c31e778937c73dd203f85c3897bc3f0d2fdf8fb68f8bc44a2291e9defc79c457bf0b8904084cf7e12f230df18488341c160e1707044385dac11d60aeb0af58286c197609bb0b2d82e6c13d60d1512598a4bc70ee0810926fce5cc10ba344506994c37e170a08010fff878d4463e1ef704d089a7c485e385f068a826ec2b761dbb05dd85dac11d60aeb0f7582dac1836169b056d8246c148216990410820443ce20b890b704e17e11da232f0f4c85a6416ba3b9f0bb58286c723d3b9f840082dac2b360a5b05208d2bc10421f8304e982b24151208490bc48204475a21e70934fccc7c14d208030f4c8e53c11b60adb068a85dac15d6172505b58566c14b61f87054487e0c5b6e09d305644cc7e6c3e08ec918fcd47c2c423cef1cf74d47e7c3e1e9d148f4e47e1976292e948fcf3bc544a39731cf74f87e11da242f1b0fcb7bc1a2a281f0b8185a741a0e176b050d8236c3d321f5904084a07e57de1e99056d82bac3c36)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010476876b4199236c1068a82d4c3f060d3d33c88260acc530d070b8385dac15d609bb0f638345412a61d92b114c23b43d3216990b9e87d742d394c2984008f2dc16e1542984c28fc3ac8531ec90ed882ec4132215910ac487a243d021ec12be4500a63eda2d3b181585ae4bd121e80bbe4c7b443d0157c98fb68346412321eb90434856543b3a1eb4b9e4c286c3c360d1b0bb582bac2bd60d07056387d1c188e2928b2e4c7dc43dc67b49056685b34139a1597067a831e4de920af7042293d241496164b0f258252c16661f330b59826cc1a661f4b0ba582dcc141639730b08884243f9e70c90f4087654116a0d4104a082c64919308e505d85c3262caa0bb53064c2b0419820d192fa4c23943b616f499d848e0a29e937b0935848f35c114226f10fe75ed262b0a678921a48585ce6937d493d849fe24d6114349bca49f52614961e4b059985acc185617ab32a4c98fc4fee6500bca4c200411da504914688345c3d5a1fd124488326c3d36176b0f7582dac11f615fb06838561c2db630910b4c87a64e892169d05ae82904d6e209e906109a5c2e89308ed0f9e85cf4a501444985998332af0931ead0fa687f4416e227b105b6541265cb23d592024c7a04ff130d330f5982ccc13661dab049591c22cf130cf5063c89bc470526c893d449b624a7132e591eac9c9c4ee121e80aec4c270c12c56d898fb68292c12960b3304d9834cc18560a0b0f568b23c9d121e770b5c8c0ac49125e89858c856a410394e898f1a87e942c22161b22388246af51308a11e6b9cc2495130a4b0f2582ccc2d6642898fb982dcc491d5c898f5c821a2d9131f71053b97c2414961e4b059985acc1a661f7305b98e5cca11317f10f648764417617f09849283452be137b0939389ac24ee130d330599876ac8e1327f73b045ec263b2a1721061a5ac2672e636590f405cc265cb2293ea984c33d45c1226f1053b5f4265e822be4ae84c326c3d36176b0f7582dac1a0e16db140c5e42611da0cf50b088286c1a36176b0af58561c188e0a430421820f4130576098f71822cc92022438a304cf35c186a1d952d385a8261296248904d987c8414160d18a104ced643dc61f2315ca82c4c4cee2c8eaa04c7db43dc615fd0fc987f4c12c61dab0bd582ccc2d660d3306158792c591e282b040e5dfc63eda1ee30bff937c41496164b0f2582ccc3e6616b3043587aac2f560b132f7885ff29be365f10b2a82484106965f18fb687b8ccd02293f04598f35c196617210535983c416265ef18ace8b2b2dde30c9b0f4d85dac3dd60d070b6d8c2443d3216992578c29a4659d72f1ae7894bc6ea0278f10b2a85654c7415cf18f718278c2bfa263f1512884fc2caa293ebc78d1dc43ed958f1852582ccc1856086b2878cff6c103960f18fb687b8c3d0261811a7f822cc103a0cb30591944028ee375013db8c29542caa5bb0b5b8c326c2d36176b05758341c3f0e30910fc1575c618aa395104ca87752eae30ba32940555c611d6083ab2b8db9c410014571847685b4c3c7a0982b4b8c23b480e209830f1e94a02c2e30801052083064745e1f6ab738c7ab4776e0ac8bb38cb0a4170d5671860082aa4527e2a69058c569c649122e590f40529c63d5a0d6cb938c30ac12560b3304d98292c3d661e81172c859549c220a76b238c8b0414854471847587bac3ff60bbb0f039c1c61a2a0d6d258882db280e316d329405fec62ffe1fff0eff8579c136e094f05cf8577c14fe45b0add8d860410396bb18fb685ffc3ffe60d1051494ac43bfe15e704db82e7c2bbe0a7f0b7f916c63dfe08ff2f08835d4f02217a3047691ac42ed60b6b0ef58341c2d3a0add051e858f4f62146b184768236c150e08990b1e825f2e5631f251aa754ac6ae6268b12158decc4bfc17cb18f718258c3b560bab059987ccc10d6096b052982c4ab1631fd31ef45a2c63ffe0d75067a823d43efe08e70f9b8337c2c7e0cbf2be890cc2ae631fff05df833d492217b31847687ffc15fa1f7f067a824cc7e824da0a198c20043ffe3091068382c1c2e0e1f07044385dac11d60aeb0f75857ac143608db0eed824ec13761ebb05cd8276c3d8e1e3b04f582264620239fd05448fd0419ea0b830bbf833fc153e1dbf040891b4410920b8904d78345414822a812128820843cf20a65151f85be42b0a08d30f7b877bc1752291eabe8c7ffc12120d090ff890b442efe1f7f067f87cdc153e0cdf0edf916841a0e1707044385dac15d615eb040d8286c11b61ddb04ed87b1c13d60899188098b44f5a20cbea768c78d416a61602ab68c2e0c9f2166d18fd287ce28da34ad104005eb461002161105c19be4295a36b910520827a4173162d1847a8584285a30cf5049988994bfc16cd19b4887ad42caa3e3705a5593463eda081d0fd4830ac166615f2a468c7ffc11ce16e73ba8583462ffe1fff33a88239c2dce15e73ba8cc24419ea3f40b3a8c23b42ffe1fff21089ac441aea6691068382c1c2e0e1f07044385dac11d60aeb0f75857ac10360a1b064d8236c3bb6093b04dd82a1c3d760b9b04ed87b1c3c7609eb044c8c4042c7a39fd2e2882efc19ea167eb928c345415921f25156050946cf220800be28c5cb412d95c518fff85e8c12fa0cf5047a82e0c2efe1f7f067f87cdc109e0a9f066f876fc197e6d910ff893e42df235791040853e46102208012bc8d1e44cf2309e9052051e463c6a0b990b709ae463ffe1ed9049287c943dca1def0ec98234c67bd6d91840087ffc15121689040882e2410920a41154083454104209e90f3c879c414ca16f90ac287bdc11a62c3f0ef759a4611da17ff22d0833d43bfe09b704a782e7c2bbe0a7f0b7f87bfc2d3a0add051e858f4113208db0bb582dac3bd67b10a448c7d3416e170918fb68242c16160b330659834cc1856172b0f40820743b2a471184e182172f623080133b082902d6234d11398852c462ea66910b988cfd048b415311859987ccc1a66164b2e88ce5cc6cb2293ea688c23b42ffe3f412f0882bf43dfe093326d05a4461a9a172ca488c5ffc2cfe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1597042b8345c2e8a09450b0b87c5c860a0d6d05e6944e43ee252b905518274472e64b052a14876c42fe20ae52d82c7dccd60b2ca90f3152c162ee63cef04d987eac702143058603913e43c0d5d058bff99b64e3721597042b8265c126615ad0bba94414f09208450b0b54416e80a28d10edc908142e2d5e058fb6834cc3d660b3304d985fcc1256302b174782072d40b1f330625528163eda0d33061588e143d014205bc24997642c2d5c058bc885d8415522d98ba02d6014f0921616b202cb23c3d021d950fea5601610021e35377c87e9418ca0ba50b8b997641a2e6df90bb585d6c2cf60b7b0683858d43cea30911a54829d43e061f87057582b6ce3321698b6fcc20043c6a0b871a5482c1c2e0e0887047582bac2bd6177b04bd827ac83f316353f7cc29d411aa0a40b77cd8de499f20d170450956e42ed609bb0f4382e1c1a2a0925217c85a0cd37142f984768310c10860c5d2768533e6e1f20d1504dd82eec89f3176b0f758341c158e0847150c5c3e6164a092523bc85dac3d0e0b87283c8320c18860843053e93b428ef31e350b3d82dec158e16350ec98320c3ce96379b1dc8345cccf2176b068382b1c61222da90bc387e1c108e08eb057587bac15760adb05dd8781c2d321e99068a835b42ea64af10652599e6100208db065d826ec180e0b87068a835b42ea60ca523dc941e419060c4304219fee4612208d905838226411d60c210bbd825d2a0f31d931a54901e67f321ec6bfdcc310c10861fbd053e8236411322a8130b851ee62d060c4304218c24416b20b072ab899b42c7731e350450956e42ed66db984dd85fec180e7070aadcc78d42cf60b7b0b1a926e4d37345d90b8b526e62d061e74b8dcd476482720933067a831e4de921ead359c833dc3e7e7ab9137885f3af57308a12c5c9b2e43f4a45d90b3754ae61a6636a9215cc2ccc3fa61ec31ef45b2e6a972176b06039e2e2a9730a5b056483534750978b986a682db2b1734e89379c5a2e610021e35052082dac2ed6081b04dd9fc242dc16f398b088246c73921eeb0b898781cf2120d5306b65ace610023f410b0891f6414360d1b108487d242ed615eb05b5877ac14b6175b0ac382b1c188e358916d45c4e645da1faea89cc2654c2731dc315e6504e62ffe0a7f0f5f87dd42b5a66390f0a8fdc2cc7308ed0f1a910e451a2161123ec8286c3f4a0c650bb5859ec16f61587261cc58d43cea0a75049e87a0a887317ff0f1a977648fb20bb90adc82dbc9fb240398bb58206c143616e1060853f662ffe0a5b10bb997643bed47d98f1a8584473320a1b1d4285dac2cf60b7b21ecc58d4191a0a74aeecc5ffc2bca1fa5376c9576616de65d9845091766696e79d98bf98302c166616b3069990a22a3b31f8504228a344ddb2093329845bb662ffe1ebf0efb87dd4746166d98bff826d416ea54a9053f8215ca9b20be5188085b1c3d8e08eb05758596c19d66570aa6cc5ffca6b24b590bff87d343bee48d984ca95d62e1b31e990b4c859a4550140d9856387b1c2ed60aeb046d833ac6b6157598f718ad1472e66a19061a9ad6613c6263ea5acc2114e6b31f4d0efb54d66e1321ead36ac50d6611da0a5d062e87d4adab317ff264c946643dca1fa50fa483194174a0b6f382c878bcd1521e850b5c85da43bee6a0905b89182419360a9b0b4d8b23c2ed608eb0575834cc14760ac7069d8581c16661e790ec9825b42fe61e530f0c822a4132a1ef9147487fbae0b340590b3e85614ff314059b4089fec2ff334f990ec982e4c9a314f998bff82b1c2d8e1ec70bb5823ac15d60c9b046d87d6c3bf60947057d82dc43bee72f12acc9a044d76155998400823b4183a1e5d05d182264a5027199861083062a33317ff3c4c877dcd1521e2f042295a642ed679e8ab4cc7b8c10360a1b04dd820441a2a51410bd191ac43d3a2a253e4cda86413c6263f2e88532662ffe15e514689a2a43bee7899a44c85dac19362136a44cc296c42ed70998bff9dba48e3215e514689a2a43bee2137064d87ab4ce331fd11b9251c663d5a17ff210c85c4c17264d19299482bac2d3621370efb82114a5e14d19847685ffc3e920ba50ac29d824d4321df705b88326c2d36176b0575823ec2bf61e470b03825b4185a16f50f4682634167a0ba2b50cdd4042caa293f30c099a04ca914219847685ffc97d21f4906328764c158e16c70f6385dac11d60aeb040d8286c193608db0efd82bec2e0e21370efb9a2a43c5e1e990b4c9d1246a9e0a690b4e52fa62ffe79e90bb58206c14360c9b046d826ec1a2a21370efb9a2a482d21e2ebcf4c2dac14b637b6b4f4c7db418aa39511b888e1642b2a7ee98f59890e4136608a31a445dba62ffe1e3522d4877dcd15228d10f17961a4ead20c6525b48764cbed20b470ba387d1c118e176b047582bac3dd60c1b0f0d85b6c10221e990b4c8cb3c14d216e0afb4c2b8c2dc61e5304b68301c2c0e176b05758341c15b66228a5b4c2b1c3d8e176b05758236c168e17070571988a42dc57569bf3485d1c3e8e08c7047582bac3dd60c1b0f0d876ec2db67868a0b4dc5043d317e698476878d415c616e33cd49d1a42ed60d070563988a43b260cdb056d85a8c11d60aeb0b4e87fec2c0e1fc33e285d1a610360a1b046d826ecf0d342210f4c561a63b5a08c9066493ea415c616e32ed4998a46d822b29311453ea63c6a0b470ba387d1c2ed608eb05758296c158e0c1b0f0d876ec102272510b70576a615c616e333148254cc452264f068a516a63d5a61a8bcd4c794c12a6096d068a8241c2bd617bab0d4d92a415c616e339548794c2f860bc304b68281c2c0e08eb057585c6c2d3622b6b954d0aa42ed60ac71a5950aa63c6a0c9b0bfd8301c2ee258a904b6552a6126665c8b254c331c2bd6099b109b562a6181a172cb454c7dc4114217851e6b9cc241496164b0f258252c16661f330b59826cc3ee61df30ba582dcc141664290bf854ca63b761607068a85d4c12d95d298f758211ada53080104768307416ba0a410fc1827a410420983063282b22e253) (ReplayFast.packedGroup 6 0x165b0f6382324142216e139288ee843dfd76b58bff857dc3bee1617067b82dd43d5a5cb50fd2831943cee79353b0a829dab96b1ee30f569e2d42ed60b6b1259958d414ed78b58f1a9b6e2b16b0a85040a8285413ca17e5231a82dd49e6a15f7239a8585a9e6b16450462835142e8a284ca39ac5ffca66a1df704d085914118a2976a99ad14d4da6a164506a2859c475796d35853b85a8449660b6b0bb5993528a6b0a19249a5e4d62d721769350491822926b17a334f487ab49c6a16450622825dc3c624244a71ac7b8c52ee5635a9c49ad64572946358bff833dc132e1ebf04d0835143f6216711d86508d62ffe0b3129d291954a4aa0a85040a82794e6aa16bf04cb87afc3d5a5034b81ac7ccc1ae55035840097e94a9aa1f410b5085f0417821fc1383285f3c1592176b0b2d8796c12b60a1b05c3823ac15d61eeb0508858ec19f60b070b6387cec17f60d47061d835849daa45d90b37822e462e60883054185d8ceae14ed58fb8831143dde167906428348c48721e8105c88e4dc2b661db3059987ccc3ee60d730bf887b24176154d5b02a9935610021e350bf58206c14361ddb065d82e1c142216e105208768419d609eb0f8c8251415d615eb06218290c3d8e088714535cd562ffe15ad3eaa904543dfd7d55b6aa94554bf496d558400878d417821fc105648596c12b608eb0f75879ec3ef62428a8aac20043c6a0a410fb5833ac11d60aeb0b2d85dec12f67a64a32ac5ffc620209330f7f87afc2b5a4ce4a92add5943d5a54551468831e43b72178532ec85c5aa8ab6715208a9a15288ab16790b825e156146a16b4ac2adfba43ed96855b4ca8265c108a4055302ac5dace0c940558400878d42fd6081b050d826ec180e0b870508834541ada16e1056c85d4c1ab2084305219b5942f9e45d90ed0859bc2f820a83069c8764ce502083ab4cad5254bd2a0d170bc2956e42ed617eb05d057a56bf4a669506b68301cad2b176b33f259a563c6a76650f1a8206c143609bb05c3828441a2a16e1056c85d4c99ca084306418764aa92b430505b6962541ad9789584438b6a2b12b1e3533f285dac137617fb258883452812b1e3504dd85fec170e0d150b9682d4c148567158f7287e9418ca4115308a8265c2e2e098532ec8345c860a0d6d33f285dac2fd60b870400933942b421d930fe08354c802a3091052158456108a7e14a08adef942d7d7e15b10a859bccbb217cf3b0ac92ccdaca0b6b067585dac15d60c0705c387b1c694a0d6cb10ac200499ca1d9333f285dac2fd60c0705c382d1c1ada0d5305219b5943b421fc1200a8a4a487c940158f1a82c1c2e0e08eb057585dec12f62428b3f2c20043c6a4de4bdf2c23b42dfa1efd1dd0879d4170e176b05bd50f9610021e3532f285dac9bcb0b6b0b3d82decc1c965e58476878d410360a1b058d824ec2ff60c07054382e1c14220d6d0b7082f3499ca1d9306168794c18060d512fb28290c10860a19041e835f43cba1df932ec9c4e299cb08010f1a85b1c3d8e09c7047582bac3dd6177b0675835ecc1cb0a410b1a87f0414e95f658476878d42e5a0d5106868794c18060a430421820f4daca0d7d04ca87974579a7d658efc8770c2d9d6d6592598920461217565847685ffc3c6a1eff042b87afc2b5a08453132979943f4a0c65363282dbabccb1e352fd296994eccb176b052d859ec16f67a65a1ec82b22b4cb0a1b0603828441ada0d4d33d2589962ffe28d10adc95762b8cb0c2b040e5b196cbb21e2f125987dac19d608eb057585dec3b0e097b261c5c19610020b6b052d8290417820ac8afd2c200416da2a0d060382f04585167a58f1a8206c137617fb0b7083454e74b1f250b9654e9616ea3cd72e8882114ab495da585b585dac170e3ba11459556963ee20a4b0f2582ccc2d661f7305b994222e34b1ee333529dfc43fa61f9304b157a962f5666810b59830043c966b08b352c7db43dc61dfd05fe937c4b1e22658b952ca12416da0d6d06a99a442f94b17ff225287bfc3f2e0933067a831e444c944a5ae8282a14102a0a1504f2960941aea642539129cb142ffe4725261285d143bee0cf50b0b51c963dc617ff3492833d43bee0d450ff78f1543e422c8f06909d8245e0209e30fe987b0ca8120a2504169f2c2d24b1ee30b0b835143e2e3c550f908b23c1a667609151282ccc13c61fd30f6195024144a159514129f2c2e44b17ff3e128215c2eea0996be12c5ffc19ea1f750f5f530962ffe0d17067a878bac84b17ff053f833d42b2d58258f5687dc43dc617ff2ca295b142d9a09cd053f87f8c2b2e1f3f05ba9ed14e78947c584ca87e443b860bf4b5e2c7b2ca62209cab9e2c7f3c878a5245057b50f162ffe08a11e6b9cc2414961e4b04a582ccc2d6609b3053987d2c185609ab05b98282c805270c90ef082ed43f6a0a55058155b16b18a6cc50bff9f314e58a09973da287afae58b0b7539a454b1616660ac32c5850b16f9321ee2be62c5f3cb98b0b75246c5b3161002794504cb8584453320a1b0b188b0a2b18b4f45050c9491419ee0b750f7194e244c7e09e30f918ed629e8b17ff2aa285d143bee16173da2dcd14de720d4d1d428a832e68b1611050d8346c2ed615eb068382b1c188e309122a255516a48a0a76b2a2d50a42fe1454598b98310af28b0b753454565162ffe09b523ec8565c10ae4c85050c9c914114276453122539163c6a6844bb22db614154609d10ed8890e415ca5b0512475291659521f72b922c585ca48b0d4513515891611424444a122c2b2414b6176b060393116132a74458ee1835b4179a2bcca222d97642e2e168328225a1162cf60b7b0b1a926e2a08b17a324c2835b4179a099515a28af3413866d85124787dcc19e60b33065985fcc3d960acb180782bd4f30a5d858bc8877d2db0b17731e77826cc2fa61f230fd58798af30b1e811ec285b448d0949858f1a8301c2c0e1e070bb582bac3dd6167b05bd85a1c108e16351f3851a16579a22ed04e19f214166617b30539928142fc21dc0be42c57cc2fe60869048c532162ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f30599834cc3ee6451d0f4059676953a0b33069987dcc3d02419d38cec2dcc2d661e4b35a6506763ee23cb30bf887d842c4a1ec9052c876c41a161ec10f9987fcc1a314a9d85259ad32e53b1f710fb687b8c2b8a0cfd3556572763ee21f6d0f7185f742b825e4d0f40820744a820d330b99822cc2efa0cfd059987ccc1966097304858312c19e6175522fa85fc43ec24b4cb58ec7db43dc61fed0f218250c823a4d1d0599876ac2cc54d1d869987a04bc3a0ce9068c514763ee209c10ae083464181616b305b98f2ccffd9411d855482c64bc3b339106055b8763eda1ee33bf685fb43fda1e4304a18284c2c261db704df82dd4d83a3d592b388a61414956c1d8fb89bfb4106a0a4b0f258252c166616b304d9834cc3ee60b73050593d343d017fed8bf887b243b616fed8b2a93fb6cd021662bbf6d6db4dbda53ed0505826cc129673ed05ba983b2e7db098f33b654fb63eda0d19058c858a415525cecb6f6c7dc43eda17150f8a82254143e0b5f04af87f5416ea0a4b0b258792c16661f330b5987dcc3e96174b05b99cbb42fe21f610f64822d42b120bb0b976c7dc42d921db106a485d2417695ced8fb687b8cceda0b75298687df411fa40ed0ae087a041a660b330525983b6132a0c34a076c20d414960b33069987d2c3d020ac10bda59db62e3e0abf0f9f94632b6db1f710fb68320415020d110588832dc2c6e15b105ba825cc16e60b330b59830ac18161e4b068c8ba3c106a17dd040e585b63ee217ff355687e8418c21df1061385c9c18ce15e7048096ab4114249ad0fb6956b4ff5a0c2b0515858ac16661f33065985fcc14961dab0625829ac1a32672d05ee941b6132a1fd518bb830d2ff5b1f6d040e90eb4e75a0a4b04a582ccc1366086b050599cb417ba0d18b9d6c7db4f35a1ddd35a650eb63eda17ab0b598302c3c966fcd068c556b63eda395120d69ed32f35b672d043582ccca05949ad8efe85aa45d1e21a9062c506b61856162b0599832cc12161dab05358c8443c4a0bfd052c56ab69f9a0926b556c7db4d49a68cd3d969b4b418021d950f9082aa43faa0b190bf98302c166616b30425821ac2f565c052f9693cb43e9a0af6bf96c2b4c16255f2d8fb690cb49e5b734d3b96c5d54ae5b1ddd3396c7b8c66321e62bd96c30acbc9a0b33069085fcc1a3215c135a650cb62ffe178f0faf98132da5b17ff35e685e3c3ebe0a7f0acb93f3415ee08a13b16524b6155a0b6d06038781c2ed61eeb068382b1c108e4cccbb16d40b416660d3306458762c3d025c2d0bd585acc132a0c0b0fea8ba3c94095c2d84ca87f54940a0d550ae0827043bfa09c313138258c14f20d650602540b63eda17f3174783464103a6fcd8bee9ad329f9b1f4d1c315df36b0aa32110efe8789415861fd305295af36b39a2c8f39e6c34cc11660b330659876ac14d66dcd8fb687b8c487229e905898334c1646538cace6dd3342fe60c0b059985acc2f56099514f487f54563a09c325025db363e9a1e56ab66cf2cca11166cda11a9f2928d9b0a89211a85842b59b0917055682db4140e1e07047587bac1836091b3666c78d4794d4ccd95088b6a2e99b1f6d174783464103a16e9234687a02d19b1f6d05258252c166609b30699830ac14162c8f228653d361a321ec10ed899d362d921ec90bf85ed36103a1e5535a6c26543fa94b4d8b1282962e69b1f6d0f9085d8415521fd5058c879542fe61ff3040e82ccc3e661dfd06a5876cc2e960b2b042e828d42e8209f50b5a579361856092b0599826cc2fe61eb3164787a0415520b18b526c2dd4a61a08a11647834cc3d660b3304d98292c3b56092b3c2687d3415ee478cbc26d2134e09a178f2384521363ebe4708b826c5ffc8f1a604d853f8565c67860af6afc6c2db42d5a0b6d0bb6830b4961a3bc0a3c6c7db4132a1dd5052a820742d5261a0a9c6d76241039638d8bff87ffca91a518d06578283c3d4e09af058b876bc2f5e16af0414831e412666e0ca8c6c5ffc3ffe1eb92986832fc132e1ebf0414831e41266408ca346c7db41a661eb3121c82ccc136617f304958ba3c1a325c8d85ee82072d91b176105548c6141631548d8fff9a2343d72530d3912832fad11b17ff0fff826bc162e0cf50ed7502362ffe1fff3bfa832bc141e1ea7288655c3616da176d0b56828b4185a400d2586cb89c3b25730dbcec8c03aa61b1f6d05ba8f35ce21a0a4b04a582ccc13660c2b0505914365d1e0d19058c8207415523fa0b886cf3cc46b1510d84d782c5c3b5e17af0b579b83616ea3cd739069e514e612460d8b648792c2d660b7325fa5283610a60962b906d80342ced520d936a877f4716d420d8f2487fc4f9495c0d8f40876542ec20aa9058c87fcc3e661db30ba082644afe9480da2fa85fc4a01b1ec914d8580363e9a33c2a006c22fc3e3e0a88affacee84dfeb08ed0f1a89582efeb70f5180755fd63ee259f52f02977d4b7eb17f10b6492fd63b620bb1046898fd62f221e80a1fac210c107a0a42aefac7dcc19e60b33065985fcc2c564028a2fac5b2415a21db0acfac25cc16e60b330b59834cc18560c0b20145fbd63ffa435905215bbd63c6a0a1b0f4382e1c1422084306708580ab5eb08ed0f1a8d78295eb17ff23ba87e5c10ae1585243a856b4c9ea569516f45d3d6e1ea34b6aa7ad4ed4100164f58fd285c5ce1ea34b7068b90c14548170f58f7185fcc18160b330b59830ac10d617ab13fb95dd616261f23122c51dd62ffe1e351b9082684876a0b6b067585bac3dca1fa5066482e942ed60aeb0f758206c14360d5b0eed824ec2ff60c0705c38276c3c760a1105b6835b43cf216e1053882334179a172d04498354c5bfa0b990f6c825a47fca1e2f0ff78561445d94c758bff8c40412661ec7042b877dc15d60ceb1b90521d6ed6a73b50fd283324bf6a5bb51b9057ed6100209970b8b82dd4f26a0d170f5082904b76b1f4d05b588e6416d973b58f5698ed2a76b1ea1052058ed6ce322de8a1dac5ffc3c6a372105b587dac19d6176b047582bac10360a1b04dd82e1c5bd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81d0eff833d4eac55363beb1936f43e7e60f0beb1c7db43dc61e4304a193fb2eac70a4305c38311c2ed615eb05b58346c92c724b30b085c58e3b2a5662a8b1c2e1c3f0e41638bb582bac16d60d07056d892cc7f6156638fb887db43dc6546324d182b34139a08b505a585d2c16661f3306158592c103a0cbd3d845518e3eda1ee30bff87ffc2c861e4304a182d0c3fce17b70fa787f7c2bfe1dff067f8315c9fda0933067a822f414860b870fc385dac15d60b6b068382b6c49663fb104a28207c104a0b910fbc85d04131616b305d95268e3eda1ee33bde82ccc1856086b040e82c4c197a0b231a7f55a8e2ffe0a27067a8779af54708010476834a416520c98b951c7db42ffe1fff0bd38575c3e1e161f054f8267c173e1f9f042f8225c2e3e0cf5049982dd49b7a1e810eca9d48c117a0cbd052182074170e1f87061585dac15d60b3305b58341c15b615b3125985d047f620b9104a287dbaea470c3529618592aca471f710fb687b8cd48646230b62857143d3e1f9f0b8f8596416ea090b26f082ccc3d7a0cbd2e325188e3eda1ee33aa19e08c19fa1e1332118242c1a160b330f99834cc3ee60d73281e87a02c847165905b283162f0471f710fb687b8cd1861d95276195f0c159a09cd0f3f9fcf42d6a1ebd370155f0edf7a49c304df82dd4cb867fdd04b9835cc2ee60b330f99826cc2c160d0b0fd58a63c3eca7d42b2e1c5b2415ca08e53ea18fa44c57949c38fb68b784cfc20b3304b98242cffba17651d2753b0e3ee20cbd3f9e9330c16661f730bf885b24ffba0d732961c7ccc3b6640bca161c2e6c73820aeb0675892ca99871f6d0525876ac3faa1ddd37f09630e19ca1e62b461c7db43d020d33045987acc16660cb304d98242c1a561dab0f05829ac1256298f0fb282654fa8660bd040e832f4fe7a6dccbea1c7db43dc61e4304a18298aea871f6d0f71858949c861e590b2c82ae419fa15990b058782c16660cb304b9822ccb4854e4384858342c16661f330699835ccb487500d0f405a90e3ee21f6d0f7194a0c11e20cf10f649560cc08608fd057682afcf5060b750599834cc3d021d9528069540c196960438fb687b8c97061e4306a185bb4f5060b33069987a043b2a0b41320194032970757bd0f40834cc3d660b3304d9876acf506092b0f5e91c22ab071f6d04f6857b419da0cbd3d4182ccc1a66086b0f4087654a01a0b730bb985acc13661e4b0fd595cb43fa97a8384b9857cca01a0bb10ac887ea2a5077dfd0fb887b8cfe0616c50ae287a7c3f3e171f05ba936f43d020b410bd48950418560b3304b98242cb6f97f038fb687b8cca0608fd0f0982afc16ea4b03059982d2c132a0cb4a581c7dc41a661f730f4085fc43b2a0b410b64832d417625503b81a85d2aca071f710fb687b8cec060acd04e6879fc3e7e7f3d05ba87af4156a6e03840e8b9a4169576038fb887db43dc66ffd0f218250c1a8616ed2c0182ccc1a661f730f4085fc43b2a0b410b6482ec4c8070d730f998272c17e9580384b9857cc3d961dab053182b9417620b4123e287ea2dffb1f6d2bde87a041a6608b30f5982ccc196609b30ed5829ac1256081d0f5e9b732fbfb1f6d04f6857b4f1fa171f0f9f9adf4197a4afd0f408765416821fd50eee9ebf416661f7304358de04ce5a16c90fd582ec413661772bd7ec25cc3b563a1905d852bf61a6608b30f5982ccc196609b30ed5829ac12566dccba7ec7db4527e08350eee890e2f1fb1f710f7182dd4aafa16c50ae2832f49b7a293f0f408592c3c960b410f9985acc1a160b732dbed232414b16b7d8fb88292c3c960b330b59834cc3ee60b730f4085fc416822472aabec7dc4197a4dbd3f9e8a4fc3d020a4b0f2582d04166616b30fb982dccbb796e7d8f7185f3c3f9e0ccf0f6787d5c145e092f05ba936f43d0217610eca941f4197a0a552f528a4fccd4a3691052582ccc10d6672d059182c4c2f264a0ca83ec7db4af7a6f3d0efe97ef6103a6fbd861582cccef7b15b3205e55ef63ee21f6d05a085ea4b77b081d0615858ac16660cb304b9833cca01a5dbd85d885b242fe14dbd8fb687acc79ae09b3065e87af4691159bd8ede9a6f63d7245dca4dec595c3ee20d77067b879dc2c2e0af704ca82dd42bc20a110bf8835843ee60b33052582d2c17aa15b5065a58af63ee21ee30b99823cc1a16174b0f40831643b2a15c50f5a82b342fe168bd85fb833dc132a0b751222582f63d7a4710a05ec5e442e817f3d8f9f82dd4d7c16f3d8fb690cf43d7a081d0615824ac409e0b3304d985d9412e61eb3319ed8fd41761433db0c097b82fa7b43f50476574f62c5a08a53f7a534f615c21648ba9ec2ab43e063df6b29ec23b42c7a0d3d0621564f616da176d0b568cc82e27b08ed06ad824ec2df209f90fae879a2dc7b081b050d8f29aec7b1f6d0fb9833cc16660cb30bf9822cc2c560d19174799772c47b08eb069d508f63ee2443d2fee85fcc16660d330fb995b343d01443d855482c642fe60b330fb99c0f6a01a503d8fb885fc42d927fdd8bc882ec2bfbb1f710fb6834645d1e468d0f4085ba43d823cb3040e876c42c561ec91b3458f763eda097305b982ccc2d660d3306158302c8a1965dd9fd0820728bbb1f710fb69b874136a4cdd064082a041a220b110f78827c4196e1db70ad8825cc16e61773059985acc13660c2b06058792c3f560d1917478207417ba79aca66ec7db49eba17150f8a8287c16be1fd505258792c166616b30fb982dcc3ee2208f28445bd7619a21db0a7aec7dc43eda6b1d2b2e828a43c520b0f0ec782c043bda0b190bf987fcc18160a0b059987ccc2d6609b30fb98212c1a160b7304a5939742fe245f50baa820d43faa0935069a831629cbb1f610b1287e62acbb1f710fb687b8ce53a545d3c2e85d8415520b190ff987ccc1a160c590fcc85df42d8a6aacaa2ec7b8c1a2617bf35565e1763ee21ee32dce85b143d3e68cd35a69be741a322e8f2e4e5be762fe61ff3059987ccc940a0d0b0efe8c882b73b1f6d0f719aab42efa0aed32ce972741a32) (ReplayFast.packedGroup 6 0xae504ce8298c2dba0bbcb8e5c7db42ffe097306b982dcc2ee60b330f9985acc13661d8b0b4582aac3f561dc3067c82674177a16dd04828359414c55ccba6498f98472e54ccb84b98242c136208e50fcc5132e4b0a0ca0bc65c770c11f158cb8fe687622d1971f710f1a87dcc2fe216890b705032e3ec27f4b8f6487644d6956f4b84768286c1a36176b0af59952a8e971f710bb087d8466016b4b8fe682ec43b120d730f9987bca869708ed050d8346c4212176b0af58333cca970d0705638311c5f31594b855c8818459c20a58b8a5c274c4cc1514b84a28bf02c2970c2b0b1582ccc1966097306799bfcc3b61564b85fe8294acc971f6d0f7185ffc3ffe1fed0b218790c12860d4305a18284c2c260be70ff385edc3e9e0c5f0fef835fc2bfe16ed0af685f8c3bfe0cff062b824cc10520c79067a9562c167d578b8fb887b4415a217f10fb9833cc16660cb304b9822ccc679438b86b987ccc13955d8b85b68ef042ed94d8b8590878843d01558bb4c582fdcb3161dbd04975662e134238e8b4c5c2cc4108a6df305ba8575413aa09bf36459ea2c3b7a092f04a28207cbb666fb2bd45c76f4125e51631378892cc19d609eb0575857acb9171ec73c4a5b22e9416708b0600876f4a766092f040f9458ceac67ef306215c22e2ffe460b040f9742c3ee608f3059987ccc3b5615ab0681876f480e67d430497876c41aca0ce528b19842c90e60c42ae85dbfcc17621f710ede824bca2c675630621827f4a2e6490b8f408f2cc3b2217f0b085c23cc19e61f33065987c2c11661e810f60833041471460b8fc882fd417625ff30f655282e88160cf30659822cc3b7a40730497876c4128a081f0b6894ecc3d01440b8ede824bc128a081f2405c7dc4dfe60bb10ed885644ffe70cd10bf857fce74d26ff3b3a687dc29fe7179105fa8272c3e660d73280687dc42f220bb105fa85b2445de1ecaa1f9c7d14bb4a24b31f395b7ce3b7a092f2039931cc103e094528b19d58c188609fd0f019abcc180217213f79dbbcc496626f0b779c33ac13d60aeb0af587b1c110e427316d49d8cad5e76c733879825cc16e60b330b59834cc3c9626f11259833ac13d60aeb0af587b1c110e2da92559826fae1e708010ed887d44a2e61e810fa08270419820a410fb5833ac2dd609eb047582bac3dd615eb053d877ec3b0e1ec70b7d8221c5b52317304df8c0e48ae252810f96821d43e9627c12559545ce3ee208b30659833cc4de224b30675827ac15d615eb0f638221c5b52427305d79d8cccd663cb3194c509ce469e0c030ae98764ad8e716211378531cea7666fb334398e5cc1a660b330f6591f12d0e71f9105d8521ce2d06176eb839c34cc3ee66eb30f40501ce3ee216c90f64906cadf6709730bb982ccc13660d330ec587eac3d020a630b68835942c0953b38b90976cac767516306218320c69515db385c8926cc1ae617730f99826cc2d161fab047c87d9414c549b38fb882ec4a01a16c920d9c2b942fe24a453ea15bace3ee23cb305d8856442fe166b3869990acc16661f650ed59f50a95671e811cb985954132a0bd4a159c34cc11660b330659857cc12161e0b0fd48a63a896768b3285987f3ce16568b38fff876fce1674c9336e6542ce99266f3336e687d9ce6661596b799c5ffc14fe6dccbb99c58441436091b0bb587bac158e1e07188097e32e6670933067a9f4cc12fe6dccbe99db4cc166e6dccb699d44ccf2666dcd0bc787d7c9e921f3ebc99c23b43e3a089d057e90ac4eac5513384a29f8cc13de4708bf19c7dc43dc647090f6691f12ec671f6d0f7185ffc3ffe4e9331e987df411fa1e13048987b9c2dfe09ff0bbf85e5c157e15af0499833d418f20b75381997e4cb37a0a2eb819c7dc43ec217610f40834cc2e6608b3059987ccc196609730465833cc2fe216c90ed885d241a921fb4b1e9c7dc43dc617ff25698284c2c261dff062b826fc175e0c7905ba9f58c3b7a6e7d358987d842ec21e810699822cc16660cb304b9876ac19e67d430bf882b94deb94ad38bff87ffcf2a60d7505ba82d9c2b7e0cbf0b8f87cfc2d5e09970f5f831e412666d53306997e4cd37a6e7cb069c7db4166a0d350bb087a041a6617330459890e416661f3306598292c3b561e6b0625829ac3faa77cd0eee85d52daa71dbd26499b9f4d626092b0bb08fb02f2a71f713129876f4992628d1373e830ac2c56092b3a4982ccc196609b332c9825cc19e61eb30f4082d842ec209410b97976f2c4a717ff0fff98604df2617a7054f82e7c10be08970b9785c7c19ea0933063c936f43d0217612fc99a6f43d9d5f93850c9d24adf271f7134c98286451a2749332c99364c14961e4b059985acc1a661f7305b987a04a01a09412ede5364e3eda0c353a7e8da52cb271f3f0f57936f42ec21e80b4c9c7dc43dc66e7d31c685b34139a16f10ff190f143e7d4e938fb887db41a220b11065b876dc2c6e15b105ba825cc16e60b330b59830ac3c9620d72649cf7843ed97493b58982ebc2e5e15af0f5785abc16ea4dbd0f40876549e2675230fb687af4197a5fbca789c7dc43eda0b413ff19ec243d7a0cbd2dde5ac4e3eda1ee3329185df413fa0bfd0efe9878c2ffe1fff370987f9c2f6e1f4f0fef877fc19fe0c5704df824cc19ea0b753eb1822f4eac56e138bff87ffce3c658130bd38575c3e1e161f054f8267c173e085f044b85c7c19ea093326de87a043b521f6f04a29d58cdaca26f0ac09d678c3b2a7fe33d84832f4e7c615972bde5ff8e3ee21ee30b258792c3e6616b30ba582dcca01a6b7d056682734116973e38bff87ffc117a0cbd2bde87d9c166e178f0faf876fc14fe642504999d58ab3c71f6d0f409638c42c171e38bff87ffcddc561e38bff87ffce5467ce33771c35d416ea0b670adf832fc3c6e16bf04cb8563c1abe1ebf04999d58c85c76d652ff05f38ee2c61e810f59826cc12564f630fb69a38c103a58e3865e94d8ad1c717ff0fff87f9c2f6e1f4f0fef877fc19fe09332bb153d8e18ae4dbd04cb55d8e3eda17ff29b1822f4197a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb304d9825cc19e61eb337f982ec42f22490ab983c2004e88a2bcd0f8b8330cfc0e0b870fc385dac15d60b6b068382b6cc20e1669064c87a642f820a40b083c23b4ea7a169cbf03c23b43c6a0a4332dd98fec1aa6176b049d85fec3d0e172d0b01829243f120b5d0efc5081e11da1e352e3d8290c188665bb04fe8780c2d060c8339bd90fecc7f6176b049d85fec180e1e8705b6835b4b5ea0d4d05e68354c2e5a160304ca8af3414921f8905ae9f592c7f70d0722bd50feed37a0b2f0b5c967d4bef669fb3a7d99becbbea6ff331bd82ec2d3f70c2b0515824ac16661f3304d985fcc14960c4b0f598c0ac2eaa6404b37ddd3ec80525df50f4085fcc3fe66ff30eca82ccc3e660bb106a585d2c12827854ba7dc7db41a6608b30599832cc2fe61dab05358c0ac1632652b040e85e7412c55f7b969d87da42fe60b330fb98582c2e166ff304cc876c419820838b9bdde1ec3b7a797ab1bdc7dc4179a158906b685fc4180e1e490bb58ed848af70ac716d45e5ee199e0acf055c9324c18560a2b0b15824acc2960b330f99832cc136609730f85833cc3d666ff305d898fd4e4b61ec106609916c2cca0a38ae3dc78d4170e176b05b5859ec16f61635343d5e1ee3b7a0d16ac3dda6f4162d687bbf7c8200290f708010fb887b8c3c6a0acd0b668273419e216f10ef187f8c2b2e41db04da82ab4b3b645db0fe79acec2f3241bb32dd82e1c2ed60b6b0b3d82dec83f165bb84768290c18860c0304018320c3e061d93203c85a72837748bb259d968ec18021e6f2cfa8b4ec2d721f690bf987fcc16661f330b0585c2c18e6174b04cc82384f1761e030fec820e412ca0cc10ed85e2ee108609fd04ca85ad291771e3505c387e1c188e176b0575857ac2cf60b7b0ff58346c2c221635053a823543b416b3bb4de87aba96771799201d968ec3cde16b9289d8780cd2760b3305398582c2e160be104cc85da41071693b843985fcc1696443aa89dc23b43c6a0843062e8300c7bee176b0bfd8301c16da0d6d06a6990eab47708ed0f1a85a0c10864985062e8300c16da0d6d1efb835342ed617fb321ddbbd42e59443b8fb68c0ac2d72081d058c87e743b3a15a91a7b500ee3eda17ff0615828ac12566181059987ccc136617f3052582d2c2d560c4b0f59990143d0217550b6a833b42fba17fd048c835042d6945dba8b190b8ca3b559db845e876f43f9e516328eddd58cecb60c42a0edc7cfc16ea4dbd27ad92b4c3d0217990eca9736c117a1dbd264987f3c185675630599827f416961f34ae6dc7db42ffe5ea52e888592c3c961f330b5985d2c3d560b73045a87cd4128217fd05d88567415ca0962a7adc7db42caa695b2f5297444878a0a4b0f2587f3c166616b328b187d2c18560b731c90876d4176a15950660820743b6209dd1d0c5a56e117a1dbd264987f3c145651630f998310c11961e030eda5d96edb560aad21828320c49660d6d06758354c556d725b8615858ac16660cb304b9833ccdfe66eb2a62dc7ffc3b7e268f26495916e3ffe6b6b20f585884b7d6789b0b50892cceac6516305b587dac19d609eb062185dac11d60aeb0af58780c143609bb0bfd8301c3d760b9b0f638221c5b523173294d85dfc11ce1f370edf877bc12de4c93042287af4129a4273051598f4cc29609af0f998300411a21ec1066082ae4479e1f0b0ed2828e2a5371e352e4d87fc4e5497c9b842293a4ab9370a89050882124b2560d1504e99126e17f20a64bc4dc7dc43eae0a2f0fe78329c2d9e4e1b0bcc82114129a4c930615858ac12560b330659826cc12e60cf30f599bfcc17627e1b3a8d82a242d1217f11e5998fd2ea37159b05cd87e6c2ed60aeb0af582e1c2e0e15c716d492b4c3e822f70bf0dc7dc43c9240cb0bf85386e199e6f4b330d5586e14f20c04b30dc2114129a4c930615858ac1256614b0599832cc13660973044585e2c19e60a6b0f599bfccca560a110fb883384a0363f0f0bf85406e3ee217ff0f2482d241a920a890b728566c1372176b317582e1ca2555beb85429cfac3f9e5aeab9f5c7dc4128a0bef04f782b5c2b4e094d26499852c1856162b04958334416660cb304d9825cc19e61eb332a2507ae3ee25cab29b594bac150a5aeb04a282fbc15ae15a7273556bae3ee21f5705178329c9cd552eba1a585842c5d71f7104228253499260c2b0515858ac12560b330f99832cc136609730f85833cc3c161eb337f98266472e61db133b587a04a01a7ff2b3b5c7d043d8268b90552858e2d6d708ed057e9d58c2c5d536b8fb89c5ac3f420c61065382b9c1402756304fe87af4197a4c933268830ac6ec21658b8b5df9acd8d61f57373582b5afcd70a2f05f79b9ae128a26f0a735d324c129a0c2b0b15824ac16660cb304d9825cc19e61eb337f98e5cc3b6254293ff95b1ae3ee25ccb042287af4197a4c9304a6830ac2c56092b0599832cc136609730af98242c19e61e0b0f5994eace756298f0fb085d842fe23cb30f405ceaeaf7a1fa8a9d5c27f4c8e163ab8f59826cc12564c92aed5c21149b556dab9fa098eca9b571f710f5e832f49926094d0615858ac1256614b0599832cc136609730485833cc3c161eb337f982ec4c5560c010468993442fe275630fb0827f4531d62ab8fb887a0413227ff2ae55c7dc43dc60acd04e685efc3f7e1fcf04f782514eac637712649827f43c220c2b06b082ccc169616b504ea82ad2ae571ee326498770c1856162b0599832cc3b561e6b0535994ac14c61723058985f34ac95752b8ae79662c2eed652b998c87b8a8a571fcf2cc582bdab257080106248290467ca0d6ca895c780c1885612b8fb687b8c2fda0c1333255b8ae89961e410b208770ccc570cf9054587a2c2b160b330659826cc3ee60ccb04f982f2ce8560bf5056882bd2e8571f710bf891d2cb195442ba3e28a114f195582b8fb685ffcb7961dc33ee582ccc3ee66ff304d8835cc3e66168b067c82674e3961edd05de56f2e19560aab059985acc3ee60b7337f9826c2fb971f6d0bff825cc15160cab0ed5826c419f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac70f038764c2c5a0d6cab5bc2864128a4c850f8b85b243f226d8505d85cadefa7a16830b4e82e647fc97cb78bb582e1ab96f0a1b0bb598fea996f08010fe099f9499ca40150bb582e1c5b5168b78f1a834349a6e174d21f9924b42f9e638d2a539129c16da176d211b85ab42ed63b21050d85fec170e0aeb0b838a84414860c03305385cb29a6f70e72f1b82654bbae776720539491c2f9e17cd04a29169c3dde0b330fc89949abc6f0aad231b835b4179a6636ab1bccb5caee9663784ca91d1a8c6f0c070f0385dac3dd60d0705638211ce68e2da8a11bc566c158e593d05445b0de2e9a492ca61bc79243fe266ccaa1bc7ae4c2d964378bff832e451a27fd7042b82ee42b7209950ed799f5c16dd7fd7863c876e42f720b170b8b82654cfaf763d346351f5e2ffe1fff047f831e4172d4bd78bff8353c18f20916b1ebc5ffc144e0c790ef35775e3ee20995246387f342f9a568704e193e9c16661f7304359f29c2fe151d786038ee9483af176b05b5892cabdaf1f6d29ab835541382614b040e8565499ae09730bb982ccc1366086b0fd5994acbb117cd78bff8775ca0ae179ea66bc76c4dfe61f7305998270c9f4d78d78fb89bfcc6342545705d85c35e12e60b730bb982ccc2d6609b30615821ac3c961fab329587f5412c61e630aca82fcc14165096a9abdc674daae6ff30fb982ccc95396d579e599c55a9aaf17f33e4287ae41a31655784e0857043b6208e537f9881e41a3171578fb882ec43b6209c104ca87f5414960b330fb99d15aacaf1f712649830ac2c56092b0599832cc13660973067987accdfe60bb1319e8f2cce8af17f12a2bc7a2413127f4aa22bc7bec13f6176b047582b1c140e51e6a82bc7db43dc651970f218250c142615ed203991e5c117a664aa3cbc598c3b5617ab0fd582ccc2d6609b3069987dcc10961e4b0bb9876c48b2e5597ba8b8c6c43d014597b8cb9f58c3d020b750eca9689ae32f09c135a65465ec02e1dc50be287e9c193e0a0904848325c73fa09bb0add82eec2ed608eb0f7582dac2b360d0705ed8211c912e09cf0ede9625c7fca610720069a89cdd4d5897b4de87cbad12f7f17278b5225e49663e18b84bdbc5c163150978fb687b8cb78e081cbf8bc2554132a3eb0b78bc2744be914f178fb69585c3d021d951f5887954aa2e0b330fb9830ac10d6081d32959d45c2ee609b30fd59d85aea2f480d0fb85545e3ee21f6d04b9876aca01a45f50bf8833cc15e60cb304d9858ac2cd6081d32959d85e98223210ab0bc34ccb0aa52c51b545e85e3eda09730525876ac3faa54171247823cc15e61f3304d98312c2cd6772caa0bc7db42e6624390f998777418961754a40bc7a04824e15953c135805e10020d0d387385984144e1f6704c0828441436091b068d85dac3dd615eb063d823ec2bf60d070ac382b1c3c0e0c47237382654bdce776737539491c16ce0bcd38f3c2ab41ad951e786a685db416da0c2d197657b9e132a48c705e6835b4155a72c505b351b9e117a4c9331fd9bd2c18860a2b30a582d9c607276330f018c5cc3e661f5105ba82704198245710465821d43e5a5280b873d21ecb84e796731b393d9afecf1f6d0b5e856f410394f67a6499dd9e1856162b049582ccc196609b304b9833cc3d666ff3319e58d9e3ee24c930615858acc2960b3306598234412e60cf328445e59ed74e0c010fb887db4d0ce0b751e6b97a94e34a16552e888292c3c960b330b5987dcc1856086b05b99bfccce5a0bb11e59876c42fe21ec1066087a242b126cd10aca82074164609dd3b085a19e132a5066a433c301c82c61606a833d231c3f9a17cd2b438270ce54e4fa784b98292c3b561fd504b182704b74f0ae50ed85ae9edd4e099530a39491c2f9a45a70599876acca4e17910f409569e116676a136e65169e3eda1ee3069987dcc1996086b0f409bfcc15ea0b130bc898c9add4f0b751e6b974443d020a4b0f2582ccc2d661f7305b99c0f2e54f0b330fb9821ac6f027ca7b2958f2cc12c6177304d987eaaa94f0d4d2b869129e180e1e070bb587bac2b36091b2853c2a24c14f0ce105085029e3eda1ee330a39491c2f9a41270bc89949c16661f730665821acdfe60af5058998c9e17624ff30bb98270c1366081d0fd582c8cce5965278fb6825cc14961dab3d7e82ec43faa0ae50eee94e32824f1f6d0f40834cc2e667827059987ccc19da0a4b06259689e2eaa1fd4b513c2dd479ae0b7539849e5143c963f6f1e595709e136a0aad2a43822f4fe8e5c7b2213c2654878d78278fb687b8c1a6608b30f59890e416660cb304d9857cc2fe61dab0535824acca56081d04b196f1e16460bdd05898346412321ec32e4450f1ebb8e7c8730a35771eb58e75c739a39971aeb8f587b3ce39971e1ada0bcd29235e71e11da0c07050385dac11d61edb068382b1c17b66107062e8210c2d060c8305cc8764c3e4a3fe4ad63c23b4180244c73a6385c5c2d060843062e8f7dc2ed60c072a635d31ee68e54c786b682f34918d44c78b5c9a31ce9f65df4b463c5ae4c18d48c795e68270c2d865686b063d147449121fd4bfa3d3e1cb8f60d1704ca9cd1c1ada0bcd23a3caf34138616c32b439851ca48d734784768301c140e1e070bb5823ac3dd6159b068382b1cc20e0bc7048d8317410860c830ec9974f4d08d61478fb6830ac1456162b059987ccc19660a4b0ed58312c14d6772d0fea5a91e16da0c072b4a8ee92a48f78470599834cc3ee60ccb0f409bfcc15ea179105d890e2c3be9784785259c11c3fa968478544879248d9970478fb68af341386081d0eee890e4c7ea7afca7c3c78d4860a45db184882db41ada0d070b8383534179a176b0575824ec2ff61e8705c387b1c132a2bcd3a228330c3e2e5e870b898320c2e5a5ff5052487e2418d21df8af43c764c76c2162d0f2499b32ad0f1f6d0f719f21c103a0d550fea8292c4cb20b33059190a1e10d60b12be43c30acc2960b3304e08292c3fa954878fb89081c860a45db05b6835b41a9a0bcd04ca9cc1c99260c2b0b15824ac1666) (ReplayFast.packedGroup 6 0xcb3067987dc4d6ee518f3bb35067e2ffe1fff0bbf87dfc11fe0cff04738339c3e6e08b7042782a7c19be1dbf05cb90c7c182a17c904e4877243dee0a890acd82e6c3f366caf0bb582bac2bd609af046d82e1c19d617070ae38211414860c4316d48c5cc12de0ab9318f830bc2c7e731f8ede82534b45d631f92599c13a863f1fff203785a24f23e551f042287bdaaa3f1fff2cc587e14185d791f8fff97bbc3dee598b06179807cdf9e163f0fff969dc983e2c8f0699822cc3d660b330659826cc3b560a6b04959fd9cd83e5c1f3e0fccccc3bdd5c1f86a28b8a2d83f178d36e65307ef03e0d45171485e343b7a408cbc0fc7ffc3bde501f0bc6876f46665501f8ede8d83ac03f1fff0b1082a846e42345b05b5833ac2dd6163f0bb582bac3dd60a1b06ad824ec3d0e0b870f63878ec1486472f04fe826bcb5ea5e770f5c828441ac2084905c4918bc3bde31f310f99f9dc12155eef8fff82cc4c8de396933b7830bc129a70ef125982dac19d609eb264785dac15d615eb065f82e1c3d8e088705ba91cbcf2a65ed7262d9324caede645ab877c7ffcdf9e09af2d3b92b4cbdae4c5b2649976acaedf176512c559dbe14324b6f37e7969dc129a7d6ea5b7c253484de0d252eb7931bcfadf1dbd31c6575be100208ed0f1a9b03c94de0b870bc385dac11d6167b05bd8341c158e0bc70b1a9d0bc3f820a110b3a8312419061f030ec985a743ffa08230fa9529be3ffe65bb04d7876f4efe9426f8fff877bc701e21eb3fb3531bede9660a6ba37c341c158e472eb237ce5a472e60d330f5982ccc13661dab049582534875d406f8fff9fabc185e598b0f7b8211472d2094d3ed78e5ccb75f0d330f5982ccc13661dab049590ebe99264708bed7d56bcdf9e5a7731e987d04fa1155af925982dac19d609eb0bb582bac2bd60b870f638221c8e5e5b2ebf57c7ffc1432792f359782a843f0a1ef70b1f9aabca55e0a88b557c566cd95e72af8bb596cbaa55f1fff0f24972bc915e0cbeae57c5eb4996d6caf8acd82e6c3f36176b0575857ac170e17070ae391cba915f094d3ca2942befece0c2b0b15824ac16660cb304d9825cc19e61eb3124751cbe1486484f062156cbe3c6a6e3cb597c7ffce39e1e492d3b832fc3f0a552f0fff858fc16ea094d2617554be3ffe1ef725179bd22f25f080127179d9c41885492f8435829ac16660cb30bf9822cc2c567f672014538be100276710521948bcfa11462f8afc9ff3c3bf15a2f84509dfb2d45f15c716d4528be13ca17e5279a548be3ffe1e35361787bdca85e3720b617c2cc4e85d4c2f8ede9a2a2e85f35f30400550be16d60ceb04f585dac15d615eb040d8286c3d8e088724278f29aff9f0c450f3c57f3eb5ea67ceb7e7dbd2c2c214fcf8fb685aa415523160b3e7c2d6c1a765e770efc56f3e12a215f8b5e7dea3c18854bcf8fc88770cdb9e7c4f2065960ac118244cab6e7c2094f89e582b066885b44c29e78cf059987fe4151678cab8e7c78d41512159b05cd87e6c2ed60aeb0af58206c14360b870b838571c3c220a4306219213c2dc152cfa2b882632c59f0b470fa38231c2ed60aeb0f758341c3f0e16db2267dc13c148578cf8fb896d3c2fe26f4f057982ccc13661dab0b35994ac14c56f4f8fb8834cc3ee61e810bf882e543f9a1ff4ada7c7dc43d9615cb0599832cc1a661f7304f987a042fe26ff305b09632aaa9f17310f9887644af15794f8fb687b8c1856086b040e82b0c1625614f869987dcc3d026ff305ca876a4cc55764f8bb682db41aa6714aa327c7dc43f420861063085a9c2b4e09a7041285a94b2957c4fb6c29e13c176209b10b689132c2c821e4133155e13e15ca6ff325228258a909f279904765c13e11da16990f4c994f416ba169cafc7d585c5fd26ff323c7876c4ea2e77c8a3c7c25cc2ee60b3304d9821ac3f5623e8a9c7c30ac2c56092b30a582ccc196609b30f68825cc19e61eb33a8b87a02b31f1e973c3d981da931f430f344790a3aa31f08d10bf85863efd1e6b3b0fe75fa3e3eda1ee3253b8790c12860b430609909da8d1f59bd0f675ea3e77ca0b86ad47c5a3c3fee59bd06075ca3e2b9e165f2cde822ba851f0801052085844155a4cb6a647c2dac19d609eb0bb582bac2bd60b872e455a23e12220b570aeb87f5c166e16b70bdb8202419ae750f046b87ae4d6ee7a77227b858acc296776706598234419e634c0a187d96ecb01e08470f758781ce3cd750fa1829143cb01e71e6a287dc79c3c6a0bcd3887903dceded710f8f1a9bddc170e17870bb5823ac1a0e087b0ffd8321c2e5a0d530f29828dc2f2a099506869841c19ba16692b2b984e42dad6c0f850d8346c2ed615eb062398fea881f757726499a25ab01f1e3537a5996ec170e17870fc38211c2ed608eb057587bac16d6159b0f6d85aec2cf60b7b068382b1c17b61ffb0ff582eec3c0e50f70b1a94bdc92c608090f049bbdc2fca51e70f1a85cb418060aad3083926e414d20b990f6c5bbdeedee54f73d7b5dbde185a0d4d0ec9826b416d97af78f1a85cb496ee1713224d83452a5ef5cf70ec98320c135a1e74ae7bc20042c5a68f70ac0993daa9ef0aad24dc593de3b421610a27bc7db4157a09bd040e5a3de151222c10ad699f92a1ef08010b308284281ef0ac70bb58206c794d6f778f1a98fec1486176b06a985fec2e597b778f4b905dcd5596b778b129032a96ef1e350f7285d4c812a172d0bb587fecc7f608eb0bc35d5de1856162b0495939dc16660cb304d987b2412e60cf30f599565a82ef612b3fb35f9de5cd27f66af3bc23b416ba1e68a73bc7dc42c56614b065982b444cd17a77b1ee908f2b4ef22c12e5b8584294ef60770ad7828bc3d724cdca13bd415c80e616630ed587eac166609b3069987dcc2ee65077040f82514491e092ea83bd4ecce0e560778f1a930dcd16e0997068682ab4d86e519704f295adc1a2e587b38db82e1c108e176b0f758566c2cf60b7b056387f1c3c0e0a890b1a964f4a36e0c8305e98223418e971b7a213996eaa36f0b87042385dac3dd6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92b227b61d07fa821fc90ae482f242c2e0a890acd82e6c3f36176b0575857ac170e17070ae38b6a4e63e1e96fea0fb505ea821e973c3dbb903da83f5410f4b9eddc7cc22c8efaa0c29343d2db54184a687a5baa830ca90412bc50489ee0b193bcf85fcc101615a50599832cc10d61f8b329585b93e2830c2b0b1582ccc196617f3048585e2c14d61619042c994ac17b216e4f720c7a5cc2da518d0ae482f241512159b05cd87e6c2ed60aeb0af582e1c2e0e6a2eed20c20a59102a70104888575c166e16b74c4085e14e8bec9816a20b090689ee0c2b0b15824ac16660cb304d9825cc19e61eb37a20dbfcc3c9abb80ea20c7935d702e441cdc0a9107af0290410599825cc3b561db1442087b043d0277672ad3621069aae0d1904e18339412c59041869987dcc1856086b3295aee041ae617730f99826cc3be61fab33968258c13865096ebc0c5fcc18160b330b59834cc3ee60b735dc0c2ec43b22715ecdc0db614ffb9eb818fb682b9411ca6ff33c2787dcc19e60b33065985fcc3b56162b058c834643cc6179d2e467b6063eda0d330615997731b031f6d0f71825cc2ee60b3304d9830ac10d61fab32958cb5cce5a0963058982c8c5d21c9818fb8aca0489ee09bd0615828ac2c56092b059987ccc196609b304b982a2c17160cf30f599202c10c61fa35d409177c172215911ec285fc43d4a0904dd40c7dc419a216d1045885fc43d020c250f54833e365031f9161408793417621dc33c2770a063c9a6d84c140c7ae448b60ca904128c6133903763d2fcf7b2062ffe0b4b0b5585ff43d69f48184caa12042d7a15bd3fb38d23c2caa7766c240cf35cd152460d061a76206a71e7ebecc40c795ced9aa881d2808980b910350f7050d8246c1a366c0f37a585dac3dd615eb0f5382b1c3c0e0c470f5c8290c1886970104b3b5c043e9a0d26eb80c5e14e63d97018bb68d48416d9a701e28085e35b602178504a69a3fbb6031f71458087bc42caecb018fc28e18b1603b3010fc2b240366031f7128bf8a90c3f0a2aa31c318ff0c11e20af10b9787dbc2c423721122d82dac2fe6176b05998301c3ee62a60d280c761470c5c5018f71a840562021f856480aa40412264fccd480d83fce6fdc90186bb827dc15ee6bbed880c7dc43de216570fc293f3342031f710fb682cc42f0a68ff04509457db4020d110588832dc2c6e15b105ba825cc16e60b330b59830ac3c967f67106b768063eda1ee36a0085df411fa1e13048982afc16ea1dbd7100c2654186a0a4b0b258792c16661f330b59834cc3ee6174b05b99c57c3f9a1f34ea00c7dc43dc6737f05f8823c415e20be3040985c7c16ea58ff0bcc9bd2c80fe567f0ede9af1479ae710d05258592c3c96094b059987ccc2d6609b3053987d2c19960c2b04d5831cc3d560b730505900a4a3fe0af504ca957fc179a6cff06b6557fe2ffe1df50afa85e44138608e1250285ff46d2151ff862a820043eda17ff04ca9f3fc179a0d6d0f96829043e821e810ef085e4410ea0bb10581823942bba0d18be7fd33fc14215cff85b69b3fe3d5a695ea67fc7db42ffe0d611b4885ff43b3a7096ac7fd1a3c2e5d68ff868f830dc187e1e3f35df583fe1aee517f0b9787ae4d6fe171f068f87d3455462a432986858847f856b7fa6478dc84b4ed737f8fb887b8cd77e0acd0b668273419e216f10ef187f8cfcfe0af71c3185e34187e1dbd20bf945fedf9e407f1b90505fed47e1eaebf3fc2cc4d4fe094d061f539fe16da1ead316f559fe180e1e070bb587bac108e746eb53fc5ffcbf7e179937e785884187e515f0f9f82dd4878a7f670ade830ac1666087305a585aac2ffa1f35055a8765411c1407f85b59f2dcc07d5fbf8f5787ae4187e1dbd2a2e55efe3c0e1eeb04238290cc3be0c42b5dfd18fc170e0847062385dac3dd615eb05b58566c158e1e07068d9f4fc166251bf11609c4fc2c42178d28af546febd7e5e3eb0dfc78d43fe23ca6bf5fd13dcbf1d5ebf8bc69c2fc2c4242bf28539b57c3d5a52bf227b9c1943f4a74f5053754afe10023b733bb350afe3ee2759f36af98e34fece0a890b159852c2d120cb3067985fc411a24ad2b85fdbf3c10020a410fa09bcfc11424ad2b79fc2abc3d72433f26c599cfe1a6608b30f5982ccc196609b30ed5829ac1256405ea19fddd9c8b3d7d3f9160858846e4208f73f1f9c4fc2f1a593f0ff89a3dab27f50a70b3b87ae4c7bd713f8bb682db42b5a09ad1a205f8fe9c7e5e3f85b687ab4846d4e3f8bc69df7ca14e1ff1381f518fe14860c4327e6928fad47f1eb93556528fe87be5bdf0ff891f7cf07e6fcf0b3b87ae4a87e178d33ef550fe774a443eb21fc76f4c2d9443fafc69d93af07f16212f6f85e3411ee703f8ede962d4ed69603f8675827ac15d615eb0f638221c8e5d77df8b3b87ae4cfbf63df047b51f7ec7f665bb395756f7e11ee695f0b3b87ae4149a63df8ede9aab287bf5c5f0b109b77abbbf1ff12d975b77e3c9a40dea6efc5fcc1666160b0b858b83a8bbf0c2b0b1582ccc1966097306799bfcc3d6161df86039737c2ed6746eaf6fc78d43d5a0b6d06038281c3c0e176b047587bace8de0c1b048d8f29aa5bf0b89048658b7e2eda51e705168fadab9bf0c0705038581c2ed608eb05758341c2b0e0ac704c387d1c62e65af522b887d8a81bf6e5f36af9457c3ee2695f31c69fd9c1856162b049582ccc196609b304b9833cc3d66415f0bf88f2ccec656d5fa857930da9abf1e350bb682db41aa6172d1b6085dac2ff5695fb7a59b2bca14d715fadfa87dc2a2bf6c0f26479263a82bf168928069f17c756d6e5faacf82abcde966caf3a378300c2ed617fb06039429c3fe21e350f7a85cb494e17c5f8fa087a02b8bf6fcf2d3b9fe7ce8bf4d8b0699822cc3d660b330659826cc3b560a6b04958793480bf44f736e65fe7e3c9a4d9eafcfc7dc4dfe629b30bf85de7e3ee20ca904128916c4daa17f30ff997814bbea0b330f9985fc42c160d0b0fb08a63a9b3f7d6f3acfc2abcab3f1eb93ccf9167e89ee7a76bccfc58acc296) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ff304a6876c413a2506cf348c7db5154288910b8a87c5417ae0a1f05af85b7c3dbe0bdf0bef878043ddaf921045e825343faa0a4b0b258792c12960b330f9985acc13661f730435877cc16e617ab05059bfcc17621db1394785e64ca56672d04b1b2244100a0918e448c2de410d188918fb687b8d1e2216430f218250c16860c1305098584c3b6e15ff7d90822f4129acc11213b63c463eda1ee3408882df42efa08fd0f098244c196e09ff04f6bec84117a0d0d6608825355a228d1135a68f3cccaae0abf30c782dcc155a48bb0b59968ec18162d3b06b76b4478a226b4d4688c292c3c960b330b59834cc3ee60b736488714471222b91105bab880372231755062587ccc2e6608f36488dbfcd7701891184b982dcc166616b306998212c3c963177149f604463ee28c11068882c443de209f1055b82edc2c020d017d90822f56422084d0ad8825cc2ee60b3304d9821ac3f563811386b994ac3caa794f04b16c8463eda094d3e4d856c4136a09730bb99c35c166609b30425821ac3f56772ce608c5d35cd418c118ede87dc43dc6c46105f887b14138a15c504cf8217c11e20af10409bec84129ae9e16ef0b1f843b2a9010e808c7ae4d1999011fff082ccc3b1609d1055185813ffc309730bf98292c3b561fd56bf082c6416827afd0b86856c3afc308e50672876c42e1a1e62e3f0c7a041a6608b30f5982ccc196609b304b98292c3b560cf30495826543faa1e5515a08270c2cc609630b8696e9bbbc30c0104ca87db47d5221e915748292c3c960b330b5982dcc63620ae504728258c1a320b190bcebb603d3c31fff70b085d34132a8f61537082dd49b7a73090f4097a9414961e4b04a585954166616b304d98ff842e16082b05b98282dc9c20cad563069b862e3e0aad7870ae3841666170b0ec58332c15eae4e1043785a0c930a0d6d05e6833a529c21fd50b258252c3e6609b30ef98272c141647c56f6083464123209c32e446538613820c04f270c5ae449121f690fea85b042fb1b8e18bf98292c3b564fa70fea8770c2b828840f870c7db43d020d330b9982ccc3e6617f30525876ad8ec20c4b0fea87e442eaa17dd442063d861802179172b085c7c155ac7610599b2d838ec31f6d05259ebf4ca4e1fd50eee828acd40a1754e5b0c29cc2e160ccb05f082bd5dac20d732cfa87ccc10de09cb0b41877d4930a8820f6b0c2ec411ca5c050b97922ecb476086f0bb485f63cac30b7526de9cc24cd021e4b04a585acc13660b73050582ec42b620ae504728798c100a0d18f0b0c20043ffea7210b8f82dd49b7a730935e297a9414961e4b04a582ccc2d6609b30fa58332c10560c2b05b98282c15ea0cad2014821bd58c20c010eca9894d38c20c070bb582dac14b60a41225387ab42c621fa50564671862eda0bcd2ec26b1863d021655306487db454ee08750b7482774b1860d18e230c7dc43dc6afa1056685b34139a1fbf04bf833c42de21de30ff1bec84129a6b3b0bccb7e843e7e6c370686a7e83bf430b7521e267e863e7e0aad20dd6be878f42178d6c5063e862e4a3a3efbd0ffa84c0ee1d9505ba830d479ae4a88e3d0c200411dab9a16ad087ab416da0c0705038781c2ed608eb0f7582dac11f615fb068382b1c178e091b0520858c42c221fc10ec687a343e8616f57e50bec83ab43a72142d0856fd4b430b7504a6bd2030b43094d39629a2db73433ba105c38211c188e176b0f75857ac2b361e07068d85db416da0a1106248f453034315ad35237fa87ad426076df50c7fc43d5a0b6d060385dac2bf6098d1d4287d24bf49d6a185ba9a89c46ede6a1fd908a8441a0e17077d50c5dac15d60c0705cd87b1c16da593d1e8a62a862ffe1dff04db82e7c2bbe0a7f0b7f87bfdf142e0a0fe50c200411da1ff10f56858c4ee665fa50fe087b945aee52810ec9830f4185a43590b4e6128616ea3cd6fc50c5e3571431dbd6c50d7b5d7e421d9522079cb14c28e52473d0b85f3521430b3322d378286129a1dbd0bffa9c84e58a1ebedf90c7a041a6608b30599832cc12e60cf337f9876c41762554f39629205b4e430aad352371c862ef217f90f587ec863edaf9217110828a42c520b270f938255c16ae1e17041485a3c3f0afd210bc6825354a41fd21f2908b5a410ee08a128af8263c16ea1dbd048c8282c1366094b3076794878a42a521d980821db8a4308a17c1096a3bf2431f6d0b8a87c54112a0867053382f5c143e0b5f054b820a42cbe1f850edeaf8852442094d77106f8862f1aee210fa685ddbdc431f71059882284a2be1fd504af8292c2c961e4b05ba82ccc3e6616b30fb987d2c2e960b7337f99cbb4176217f10f4485624116992219c3185ddbc4431f7149e085c042f421fa10530857c43be20c270b1382b9c17ce08290f33b60843f0ab82104a6876f51782f821ab3f973fb704338630493760862f1a1f8579e08249c1142f020c410c2f341ad9f0218fb685ffc3b7a8bc10bcc9bd2cd95e9bc106b382dd4132a9fc1861a8292c2c961e4b059987ccc2d66086b0ba587aac2f56652b065a8a7a412c6159d0bfe66f06cb760b870bb59829cd1ed8bc1aa1b85a9be783517f0b5387ae4c87d93c18fb687b8ddd821e4304a18350c16860c1305098584c3fce1db70bdb8315c10520b3f74e085e34c2561f855ce087d3417edb9c18598822842e9a4276f4e0e7b0416621785045082534c256515f213b95efc137e176d05ba82f34d78adec184ca857d33d83b30105fb7bb07b4820c17050b8225c2b2e1797051387e1551820b173657901fcacfeeac10ae482f241511eac1e96085e343d2eb2c10598af30365831f4d0b0b74b066a7a176d05e6bb3042c2eb5410f4baf3061142598f05babd203d9830b317aa087a5c1002787b4c60ae3042c42f8c10fc4835c417820a40fc60d2bd41511b8c1a1068f5c4151198c186a289db43e2da8c18bcc87ae50e8188c1b7f985ac419620ab10fb99177c166644f70bf982c641552763cefa0dbfcc19e60cb30459858ac9b1644f775c06dd07b1024d8b0f599585c1366) (ReplayFast.packedGroup 6 0xd7f7ff882284147dfff1e5f8828fb7fe3e7f1058a85f5c191e161f0faf8277c3fbe97f165f88797b2fe308a10f2f79fc717e20ac504eb85c3c3c3e0c9f0acf8317c163e08a165f8c593571418bf18400823b42ffea5d10614834a4165217290f948355c2eae1f0f054785e3c2c9e1e4f06a787d3c119e1d810f0e82c74122e4bd70499833d4e8beb1f10bc6b97443d1e099555b8876f55da1b1f1f4d8a49c514e20a0f0f5ca2dc5a5e2cef10bb5978fd2de21e072e9490be39de30c0705c385db410860d5337fa65bc63fb65e3f05038781c11d61eeb069d8211c18860843045e827f4b5ea63dd5a68bbcc3a5e31e350f01acdc413fa4ed12d7a8580c2e260d530bb68301c140e1e070bb5823ac3dd61f1b047d857ec2b0e1e47060d85c6c18b60d3b048d85bd4d99a1ff165b88776413060aad7db88343c16a208250fc8832a42c920d6118f98242c1a160b0b059987ccc19661f7306b987fcc3d166ff3639085863f6e31ef9062282d141a620ba304c66adc616ea9f50e5b8c793517a18b718f43a89c4130db371fab8aa5c43dcadd710bb58301c2eda0a490ba9bd1c3bae31fdb0ac382b1c3b2608a52d668f623eae316ad05418320c16da1e0f05038781c11d61eeb060d8246c108e2cf572986a5c722e21d93056385dac2fd61da11ba0645c7f4e2176b058d824ec180e0b870bb68290c2c5a1e53045e835442bf263dd0687ad344104a82810fc89b2343ec29c80fd38d78fc2c0e1e07057587bac3fd6091b327b629c73f621e034838bf1c43db192718eed82f6d44e3176b04758281cbc7dfc718bf287b943e4a17257a3885dac158ee4710ec97d1c63c6a17fb060385cb42ed9e4718b568320c2da60b6d3c5a8781c2ed61eeb063d823ec2bf608470b7a8290c7912168cc838c300dfb6285b10bb582b1c3b260a836fd8ea0c43c1d9fb1edd88300d87621e0f53d8a16c42ed61fdb05638bf5c1671a7b18f7285c9416724d5f11cc87f6bb7631e35042185e1c108e08eb0f7582f6c3ff61e070f6ca3e84e74a176ce1d8c300d5b62fdb18b929357c3c0e1eeb048db52c35b6385b10bb582b1c3b2616ad4cd882db4117a1e072e948310b0b631ddb060385b6419c24d5eccd8c7934e9e9e9b1a73f9115c180e0a070b038781c120e176b047582bac3dd615eb0fed8561c158e0c1b05ed834ec10f6098705e387fac1176091b042385eed0c6208bd445885e6509621e0f0b5ca52c410860c030ec9b52c42db20ce116bb834547cee0d2306b18768c198a34b704bc85fcc16660c8b0ec5829e5e5a1d4b1856c8284329631e030b5285da49bbe34b6c258fa2c42b060a836c58c7b643e4a1d92f458c210c16720c0317eb622c6141e1eb9559897fd4108642f905c9830b413fa5af55d988563d6e62ef318f0789b5416720d0f04f287be36e631ee31807a94c42fe60903059990a1b0e6309a30f228338b76635acd0ed08b974a5be1e10d598c780c2b06c9312f02977d4dfe6e531064196b343b260a2d045287d4c18460d0f122d85fcc10160b330659821ac3f16652b6968794c62b1ea531980785a942ed217f3059985c2c147215e134658284392631ee30f0782a0c3b260b93180785fcc10160c0b0599832cc2d661f73043587e2c2f566ff30589826943e46652b063185b9419861fc57168618c614860c4304fe8780dc06294310f0782a0c3b260b530b298300c141e1eb95a188343c104a0ca9136a913dc1856162b0599832cc12161e0b146a6d0c63df209e5069c650c63c6a1dd90b5caa0c49da25af50b018283c2e2688c14de86a0c7dfa244f71a5b85fcc1666160b0b85b3743c063df416be88300c3b260a830f079d3d489eeefd18515858ac3e660cb30f858782d9ba1d7d18f1a93b44b5ea1603050785c4c3d728bd10eeca6f47aa820983068796f3cb5998bd1bbfa913dc157a0c2b0b159852c16660cb30b688334412161e0b27e791d2c2b320c58e6e8c5e64180609990ec982a0d55a21e0ef2e8c31356e81a5d18bffb3b4412220b570aeb87f5c166e16b70f5b856dc2f6e1fb7050b824cc19ea0c797d90822f4e8be1e4d6fa0bbb451f2216d6f768c25e5c881aed1aeeb9029b9da317ff42688305c3c2e0897054b8565c2f2e1f97042b8315c14ae09333a2fb090545a1aad18b5c85a942ed21fd8f968c5a942ed20a04e968c7b8c104a94d0f168c30b43ea5a2d18f4ba9684129aa4d1065c876e42f721717058b97814b81a0c01321b6d346bc0a5df57a2065347aa822fbb0b7269346e44a094d7bd0613462ffe8f513c0899094e44a0cf50450877fc136e094f05cf8577c2dfea5a0f068c23b418ba1e5d21ac857642f8e1eeb0bed67d462c9af480f7a8c23ac14760d3b28d063d462ffedd510f0a8c40412660ac70ae3877fc17fe09b704a782e7c2bbe0a7f0b7f85dac2bd60a1b0fcd85ffc1a7e08a10ede82534986e50a73986876bbbaa3cb910b4787935caa1ad518476830f42d3a4359062e8764c2da60842f2a8e8544186e0d1f061f8597c9b160d33045987acc16660cb304d9876ac14d6092b0f1f82cfc80bda1518bffb5144117a965105dc831e43b5e1dff04db82e7c2bbe0a7f0b7f9e67c89ed96518bffb3144c256aa5105cf8577c14fe16ff69286694616d6faa106756a94758a2085f0bef825fc13fed251a27bb7d041856162b049582ccc196609b304b9833cc3d66bb80d628c24fdf641cc518bff82adc136e0bb77d9075146186e165f059fafe441a3e0c3f0f1f90125d7021f71387aade44db0a1db105d89403419a2080505a085fc416321f7306729ac137f230c01061f8347c3c7eeb815220a3e471b026872fbc8c5ffc1a7db7918fb69c3d4db0a0d19048c82ec419ca0b410f40834cc544a0b330bce8f7a3972317ff0450a964419720bb90adc831e43bfe09b704a782e7c2bbe0a7f0b7f876bc16de094d0ede967d4bc0a5df53c6b8f2ccb819a5918fb685ffdcd2216810514858a412ae0b0f0ec78293c129e174f0580877b5f64208bd048c85fcc18160a0b059985acc13661f73042582dcc1296)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x420d171c7a5a62f1a420d7d3482a1413caa269171c833855f521e110bb58586c12360d1b068382b1c3f8e08eb0f75857ade0d20bdb0f038311c1ada34170b16898cc3b25fa69971c87e1544d20ce10f088286ce792176b051d8341c158e0d4d7834b09a344d36a3f0b3b709a611da0ce10b92878442c36091b068d823ac3dd615eb05ed834ec2c8e0bbb0f038311c682e0d1506b6bdea41086162d0fc4825dc18ba49a10ec97c1a618da08ed0b568764cefbe1f2506708300dc1a21e110b4e8346c4d8a7d3cd7d4c286c3c220ce13bef7dea61a1a4c44dbd4c7f2410521616cbd4c23dc3d2e17ff3c08aeea41a7dfba99be185db37753093312b48347c2e7ecb00d5d4c5ffc3ffe177f047f833fc15fe08e7067387cdc116e084f054f85a7c19be0adf0edf82efc172e1ef70be4bfaa4142a3101056387b1c2b8e176b0575857ac14360c9b067587e6c6e4262d1065f858fc3b7aa1a905baa58a34353177105b88af7c6d89fea98fffa1b241aea08f50b1f832fdb4521dbd0fffa58a5cd520a854fe479aa71e521ee55a54bcaa41512159b05cd85dac15d60c9b0675a2aa6682a0b70f954eb2a43fa20b71064d82a6c2d36176b047582bac158e0c1b0f0d9cac43b25aca9fa5485dac14b62bb6fa54c326c676db4a98b108dc843ed60ceb047582bac2cb60b9b0f6382a243c921f8515db87b8c3ffe1d9305c987c94164a09af0ef78916cef3e520d0bf9877f4925e0b3305898240c4c698f298fff87e150e5216211b90b98a412de0a4d3a7a61ca75c520d150552aaca42ed60c9b175b6aca63ffe0b6b0acd87b6c158e0a890f24831943e921fa50ec982dc412de0b99054d85a6c2d721769047582bac18360bdb0f0d820441ac208011aa78290418061f410f6c822a43c3217f30ff99c3d416661f330fc6834cc3ce61f7306458762c3b661dd116478d75cac35ae2984dd876ec2ed60aeb0acd85a6c626d96298fc2b00a3cc530b6b067585dac15d609bb05cd8b75bb4531ff10b4487e15c05216211b9087f8416d60ceb0b7585dac15d61eeb064d8216c127609bb0f63878ede8521dbd05268ca3be8530d450692859441a2a16490ede87ffd31920d715814879e549922dfd0bcc8764c49ee086504b76c0a62f4a0d0516fe8764bc053ffc90edeb00a7dd922c8f4c647ff263b7a1fff53e4a7f261a8a1def05268ca3c591e0d33215c9d823af93276d052685f348411a7c98fffaa724b8820d250b288326c1536169b1adb85dac11d60aeb0f6d828ec11f615fb040382b1c16b60d3b04c382f1c3c361dbb068a8f8a5339216f504ca88bfc135ed01105269c4343baa2439042a8348c2d1999c9d8e488bfcbf9da9c9cf64ad5239393176b44e4c286c19364040d8e4f1b243b2608650bd282e643cf28fa104fc85be414461e68cf64cb23ddd930d33045987acc16660cb304d9876ac14d6092b05269017b8d930c23620461b26833e08bd0fc2a8b242c42e2c90b44bcb24b83ed948f964c7ffc2f1a163f339f8b23bc5934a2f1d8168b263ffe163f0fffb5524197e0b754c64b63242d12d94906a2859441a4a84c9526485dad3711a4c9864db9524b88184c986708fbdd71933b4b05b576326945eef48cc64c7db43dc6178d42509c435e1930a4b0f2582ccc2d660c2b043585eacca56672d04b18a7a4138650f0f7a4c78d476063721055082dac3ed60ceb0b75827ac2ed608eb057587bac2bd6081b050d8326c2ff60b870ee3829ec3bf60b9b0f6385bec110e3039054487f441ae261bf5aa487944124a0d2d0b7aab5442b19b54985268d83baa9327dd0526a6523ca930d711b90828c42dd6713d0f75a1023b2931fff3e0f66526651e0d454c2482d35c8920925068ab69257c920a1b0bb582dac2b36372118fe6f927dc92176b05b58f133dc931e350bfd82e1c3b8e0d2d5224894a415120aa10bd68319468b64ce51c3a8764bb4931e350b288ac5c19c282490b088dc8416d6176b042d8776c2ff60b877a24609263c6a161b068d823ac2bd60c5b05ed87fec188ef4498b248d05c125a0d530421791263ffee048d224c566c1736176b05758286c19d62c56cc24c7ffd3712176b050d8326c2ff60b870ee3a8125c09377f504d7681263c6a0925068aa1e241ae20b710b28879446e420aa10696833ac68b63875057582e6c3d8e9a09054461e263ffe1fd173049d3d412dd9b8985b58dc845c51ab89847685ffc3ffe0b310bc2ae224122a1de50ff28585589128a890bbf87dfc11fe0cff057f8239c3e6e08b704278313c153e169f066f82b7c3b7e0bbf05cb827243b920a890acd8766c1736179b0fcd85dac11d60aeb0f75857ac3bb60b87041385c1c2bb615c765449067c117a163f0450825354b420cbf7544b6a243b260c03395b8210bb5130c8305d6898cbd5131fff3986826bb95131fff6a0462a262ffe0829060b8785c122e0897064b82a5c2d2e15970ecb85e5c3f2e0857062b8295c184e94893912a90243d2d9489fd90822f52e121e96e244c7ffc144e082906736e226100217ff0fffb9c243f0208410bd087c2411121e270f9385e9c14ce1f67067387b9c13ce1de70ff38205cad4663d70499bec84117a09674b84c22855011e7098fb885ffc3ffebc090b8087c0411021fa10530857c43be20c270b1385c9c174e0c670bb38239c15ce16e70af382f9c2fce0901063c824cc19eae221045ea542411421e66ca84fa8242f1a850945e08799b0a131799660887db42ffe0d0d0f3382655c4121f6d0bff826d4155a48bb30a3968ecf38e09a706b682f34579a16c304e18207460561ff30f9985d2c3d5617fd0b5a798262d06084305088300c2eb20ce11a1b82a2334130c650ec97a8263cce094d45e085e643eda17ff04cab0825c4130d6705baa7f0384130aad245d9e71c16d9bc098fffb20242efe0cff0f9b8213c153e0cdf0edfbe023a81308f50b1f832fd481308a152d0710263c5a1f52c204c78ec3cf1f8098fffa60241142163ecc04c7ffd97e2163ed404c2535b141c809dff8833341a6e0b8f044f85d7c10fe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac70b8d8781c188e24b318489479c8e5e0a4304febe2e598724c93719c7e2e63eda1ee3047e82afd6e720b7504ca832d43e6a0d6105e6835b43d5a0b511ec8702e63eda1ee35d9c85df411fa0abf05baabce6132ab739065a835841421b73985a585d2c16661f33069987dcc1ae639737a206ece736726d650b0866ce6132acc392649a75a526721621303b82dd418699339b7e7b8ce786725dd731e970ce6568a3972c19cc21fc117e85d90af7774e7da7251d732087b4e685c6ad39b6079323c92c58d398bff877fc2bce1de704db856dc129e0d4f05cf85e7c2bbe0a7f0b3f85bfc10aeef992cc5877dd2bb2178d5d1c82a14128a1fef7bc8bd7643d7e0aad7b1c85dac16d624b31dd2ad8e3ec730c075b1cc35b4179a0d0d04cab30e43b864c9315e67e8e614920d14dd1cc21142ffe0d0d06a6834fc132acc392649bb0e42c4224b32f6b9491c16d66ea705e685dac3d7e0c0738f37b0e7efb239c15c1c730e61856162b049582ccc196609b304b9833cc3d666ff31cb9aee03707317ff210682a25607288392e6287afb10730aad1dd2835b3607317ff05e6831243f12162d05248af343c222da106618770c2c363bb10bb5bbd443fddf7d9847685ffc117a40592106a75a43d3a1e5d052eab7643d7e0aad1dd2835b4179a2bcd0ee187fbc6e82176b05b58566c14760a8924b187e241492161b311e918bb5bb31f6d05ba9edc43ba9f5d98bff825150bb21feecaece69444966a5d99ce08ee94bb1585d984a69cb1499260c2b0b15824ac16660cb304d9825cc19e61eb31cb99202bc3b308ed676c83274153a1f430461afa8414ad9ed98697bbb675712d319607473b662ffe17a36a6c8305c3c2e0917044b82a5c2d2e1797042b8315c184ef4d92b50aab66180e16070f0385dac15d61eeb05b58341c15b6084718488290ce09e16212a7a8585c3d2e084504a69805be9b30d1755c4a3e63a9b31ead05b68301c140e16070f0385dac11d60aeb0f7582dac14b6167b05bd857ec2b0e0ac7060d82f6c15b61687048d8211d22b2995979ac82cc5ef32ab8904228203c194e092f051787d5c3d9e1ff70ae7a06842f9e0bcf04a69415c2c42397331d599b63e6b308ed0bffb6564185217270f8782a3c2c9e0d4f0fa787874163a080f063b87e152f32162106be8310c14861e030fe8ae564d99a4e456fd86e56720b20ac8ecaccd935a0b199598400823b4152a1e950ee7aae243eee1fd10f4664566100208ed6bccac964162a0a950b4a87a5418ce17d706478587c3ebe09df0fef87ddd4132084506afbe964750a1e8cfd2cc58843cbe094d05ba936f43d1a1f5130a59324c8589b2598400823b42ffe1e350b1a9258c18520d29059485ca42e4e0d570f8782a3c2f1e164f06a787d3c18ee7aa3044c82114117a16210f4782534bdae6ea70ac79b3343cea0c830ac1b62c3a0b3c0e9053b641663c6a2d770fd28764c142209830b708300c10859f998f1a8cf23df3317ff0f17bde651f338c1960747de662ffeab890f1775e66134297999d428a5c3cf33176d05b682f343e5ab8990ede878d454820d5f05ba87e143d5a0a890acd8766c3f36176b0475857ac14360b1b064d8776c137617fb054382e1c168e1f5b041d8761c2b8e2e3d06be834349cfe16ad26af85cb5c9320995042182e4c3ca61753040c8780c13060ce3068a8348c151a0aa50f1c8a5c41ae25b2f0508858843d2217510bcca12c41ac209790454b8a6416660d3306458762d89320a79067285814140a0b190f6087fcc55661e80f14cc7db42b6617f3052582d2c3d96ec810ba0824647b021eb50ae0856743d0217f5798c82acbc933f4710f29a1cc389331ee30435835acfe59b89985428351598320aeef44cc301c2ed6159b05bd82a2541320d5f0f2f876f58e31a0998ad6829d381331ff1738c602679e320c9b0b4d85dac15d60ac70b03964f39e333d710bb88781c17121eeb048d87843ce331e5f0fc2a1c638e330b756be461c67d6321dbd05269129cd47e0caef58cc5db418922b4b0bb5978fbe6330af50b5985b2ba63308ed0bffa30642c8617430fa185a4c3d2617e7040b82edc3f6e174f042f85f7c12fe09ff050e824743e260bff052ba5ea412661f4d7d0cb24646c9a22a0e48ccd93416da1f852517b18646e420b6b067585dac15d6081b050d826ec150e0b8705a382e6c19c60a8906be986fc19920a436a58834538c3339c116528a5c3f4331e35710c8d935e8e2176d0bb585cb416d61ffb1b90823ac2c361610f10ccd9342eda0bcd062487e15d83230835c648dc83d8330d45060fb30663b7a276cc60cc20042ffed1e90bc085e842cc21e6104b087c2411120a270f1387c9c2f4e0a670fb387b9c3bce1fe70604943dc1266eec1050d8586c3c36091b068d822f42ed608eb057587bac2bd60a3b05bd8341c158e171b05ed834ec3ff6169b05dd8781c188e09670fc287d343c6a176d05e69479c2e5af5e904ca829353ad20d530ba98588413b21fd52046821555ad1f5e98476878d42e5a0d530ba98794cfa7a169d0f2eba7a41a8a276d0ed37a7a61a2a177105b885d443df20d050f3c747a62ffebee91880824cc2b6e0857263a8d5c37dd317ff7374a1ba4158a1dd70bcf8325c3e9a2a431c318761411dde6e98b9b8765c6c9a6410c374c5ffdc9d20c170f0b8225c152e15970bcb8215c18ae0c274bd4bec84117ac2e8d174c78d49a79c2e98526ad3a43f0a9d6966748265c16eaace9a57e9c43399d32a410f03974a4f38db4e9858b87ae43f0a6aacf274c5ffc3e9ab8e90aebaa2042b6db8e98bffa5ea534a23721707485bfc5c520a8506a287fbc3b7a26ccf074ca90c3f0a3fc2e074c5ffc10ee1df70b7b82ddc3eee17f70bbb82fdc1aee165704fb82bdc1a4e1e570b0b8249c126697a9067abec84117acd690b108293598221f855134826553ad20c3505ba833dc155a48bb2d1d9d3d43ced9d698fb6bc3243dc5ad698556829d39ad3e9690fc2b65a4149aa2690670878454ad30a1b048d85dac3dd61e072f1f765a6149a) (ReplayFast.packedGroup 6 0x89f0fcfac714b316d1c504a6835db638beed90f6774716b3160d770422a0314128a1f6f06869452c3f22442b047c82bd488920a8ac762c7db5fe8a17150f8a8325410ce0bd70feb82a3c3c3e0b5f0baf85b7c17bec0c5050c9d4ac108a094d769c8257c16ea80c504a2833bd918a08bd737c822bc104a94c5066885b248f8a1f9149a28272b298b47c50fc887b2c2b960b33065987dcc13e62b8137f987d84b195c8c58f718775414961e4b059985acc10d617ab2b1b70317ddb215cec062d0b8d95f1ff458fb8b0d1419020911068882c442e221f1106ab8275c1a6ea3452cc58595c129a0845769c93a4c2c42ab452ff0b2be3568b0945056b91f14885609cb0bb2a4d163e660d7304d868d17ddb21f56e1a2c200411dae2450614834a4165217270bab8223c2f1e1f8f0b2787d3c3c3a0b1d0526bc914101eab89063bba9142c42f144f4a2c78d41aa61602e4a2c79243fe2e1d8f8a2c5e8c3f0a1dbd7f228563c16ea84a14eb49c433fc8bba4515208301c2c0e176b057582b1c2d0e0d7d05218310c190616830ec98783c180616b955226e916108e1eeb0f038a903d48b1f4d52ec6a916d55a0a0ee522d6ebc591e74f4f922e49142e8a09a1290864917b70a0c76f122efe142c4e0ba70bb3bfe15408a094554229b5944966e6f905b5833ac13d6176b0575857ac170e1ec704438290c188609fd0f018c5cc8c9da845aff09bf3c45820a430621827f43c067345232768117008a48d1657c60116dacacaf8ffc2fbb64194dbf85cdc2bbb64145e1ff70fe7820bc139e08d75dc2b9e14150a4fccf3c2e1e143e9a80991d8161e166e421f4d4d286ee17a0b2db858422be9e3370b1f6d050ca7214145216290f14824a416ae170f0ec782e3c169e598b043b82534108a42e3737c8303de30acaf904a28243c104aa685125982dac19d609eb0bb582bac2bd60b870f638221c1486ae8506217c61614360d1b6ebc85dac2bd60945068382b1c188e090f05218310c104aae8584fe8780c62e6160f055c85a9410b22ce10fec69a163c220d61657c82514121e082551428770c3ef20a8b0ac582ccc13660ccb05e582bd48f89a2858551827443c0a1d8b059987e4499959c858526b5215d10a1dd7064f89ef5160a0b76ea42c33342e6e087f32089219c2f460a850ba282515a4f216f6f442c7dc43dc6eb050b6682734166e17bf0f3f914acb3160845769c87cfc16ea42e3737cadc1495a6d7050fa08780cd79db7058b10adae3ae0b4dbd2569859543b6a1f4b046582ccc3e660a4b0515bc3e3d60b80052cc590b8de6098b058422bbde3e60be6f9657c82a14128a0a45687c82fdc13ee167704bb96ebc104aad39067b82dd41002f605050d8586c3c360d1b52b485dac11d60aeb0af58353416d608fb0afd8341c2b0e0ac705ad82b6c188e24b30b7a8310c62e6457105208f5cc1042653d06108260c13a60b8cfb02f9814170e176b05b59258bcc0b0a430621827f43c06ba04fd02d5cacbae1ba0584ca858442c4224b30b5082dac3ed60ceb0b75827ac2ed608eb057587bac2bd6089b053d877ec3b0e0b9b0f6385bec110e5ddf181c82a2462e60d310b44879dc8ae249bd055c82844a5020d610f968274cd17a09830f4082b743b521e5910279324ce1218005840082244192216b77dfc8795c2e8a09a11160879c419361e9b0bb587bac1a0e16db18489133bf7f30b310422ab5e3b7f3ebf94c7c824fbd7f31fff59fca0fe4116ee4f9051b6cfe62ffe1fff05138339c3bced0f904b360fe62ffe1fff56fc82b7c3bbe84f90f2f6b7e62ffe1fff62fc8313c1a9e0917067a820a5def21e8ee2fcc7ffdd3f2e4f90bbfa46e3b3f30a891ebb85c1bd3f31fff78fcbde441266163ef8fcc5ffc72d20b1f40fc8215c10527811469c607e6147e1e9704149e0443c7e42e3657c825142ddee6f9055787e443b86c6f8f37cdbf3c80fe24b2e37cc2094db9e4bcf3e2787b2481960c013715960ab95f342c36ebc9458c18861611125985a8416d61f6b0675827ac80fe176b047582bac2bd609bb0f5d87b1c110e5ddf18b99726bc9f317ff427c85bfd237184f9e87c85e5d2371b8f9d5c48345bb1f3ab892612663e62ffe1fff0f7f87dfda1f21f96f87cd324cba21b0f98fffa05e3a1f30829067abbde3c1f31fff0bbf9324b81f308a51976603e6128a85d90f8b6fde63ffe177f067a85e5bdef31f6d0f7185ffc3ffead7905f682df42efa08fd0f7385adc2c9e159f04ef821fc2dfe09ff0bbf85e5c18f2093376bc82535da720abf05baaf5e42fca0945555c6f5e75e72dd79850d9075c4211ed79d5c4828bb5af317ff0fffb39e43c2a3101056387b1c2ed60aeb050d833ad12f20adf04998777b32f317ff0fff82ffc12660afec4bcc7ffdfcf209330673822dc189e0b9724b1a05e757120c2eff3cc5ffc3bce15b706a78215c92c6f798e73cc5ffc3ffefa7905ff8777c3dfe08ff042bbde643f728d38fd3cfa9e55712092f04a6a46e3d4f308790bd18253590f209457bdcb49e63eda1ee30fffaa1e5237216430f218250c16861fe70bdb87d3c1afe15ff067f8315c103e53b337d9bb4e4137e0b75743c82484fac608bd30957a1e694164276d43cc317d2371c8798fffabee419121dc505e287e9c3bae088f048f85a7c3b3e0a5f064b9f35c2c422118d7dce3ee418ae91b8c7dcedee5ef731fdf48dc6dee73772dbb974dcb66e5a37242e31dd09e4cc83ae0b86eddcc7f9d23719bb9840087ffdeb7217810fc08222419ce09e7040b943dca0ae0a1b0f0d8346c2c42176b0575857ac1a0e0adb06239133beb731fff7cdc85cdc3f1e0bbf063f82dfc90ce6410fcdcf46e53372d9b98bdba46e33373a9b974dcc7d3d2371a9b984769067ceac60afd36399415ba373164348dcc265598724c93475c9cf3472e65dd70f409491c2f2217cd48509949b1d73440f2b0b8e5cb6d7339730699822cc3d660b330659826cc14961ecb0ed5829ac125644b2d55cc3435ba728339605c8286c2c36091b068d85dac11d61eeb0af582dac1a0e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd53296787e0b80ab9f9905928ab0412d9bf958bd8a7a541aea72250f4b82934132ac09514688345ca9ea0b6b0fb5833ac2dd6176b047582bac3dd609bb0bfd8301c3b8e1dfb05cd87b1c2df616f56eca82a243e9208c95ff283453bb2b1ff10ac2a36555b2b4c934eb4830d31b2b0c2b0b1582ccc19660a4b0ed5829ac17aa652b042aa265412da168d05248ec843da60d14c4cac7b8c14da16ad0ec982e4c114a0b13440a87c8c18060a63066187d4b3d2bc5e51468876e43f0a17170f4b829343b7aca44cb4ac5ffd602a1dff0af3826dc129e0b9f0aef829fc2cfe16ff0f7aa8855512a28d105dc87e15712a82954d288dc83052bec950f1a9e124151240390acd7b257292a169b05758786c2c0e176d062483043292b17711eb882e243c0e1eeb048d83043712b0d7539129e044149a8094d44ac5ffd2fca0d7539129e044149a09957f8aa82563c5ec0958fc2a02563b7aafe4ff8ac26855a2a1ff1578ab272416d5af158400a2aa41936169b0f4d85dac15d61eeb0b5d8786c3b7616070b6dbac55a62a1698f58ac200411da08bd202c879741132d3158520877a413d208110424831241a2a096d0ee9829933a2b0801428a823b35a2b08010476a1855922a0a890acd85dac193608db05b8a1457d22a08bd202c879747d1e0898f48ac20047d1e1698e48ac5ffc3c9266d9045e9324c1856162b0599832cc3d960cf318d0882643fde4c29054d85a6c3d3608eb057587bac18361e1b0b6d9f0843d31861585b5833ac2ed60aeb050d8326c180e0b9b05b882a2411921f49040899e9412d9a2158bff877ddef3208450f26828643f7283f8f60ac5ffc2b6eb015050b630562c2eb8f904228286410f2b5416dfc6905781f21648e20ac78d415c18415847682a24e2526d2904b685a75d28ac815869e87e0b102b081b042da8ba3602b0c79067aa5f93202b63d72b51a5f93402b1fff2b518339b002b0a3b059d911537fcb9f9904b677f9618aa08ad0ae887c335fcb9d69567473f962ffe1fff0f7f87dfc19ea1f96cbf2c23b42ffe1fff62f285c743e3a089d05be8264c2b2616e704f382adc3d6e0a4f04cf87b7c3f7e1eff0fbf87e5c126608291dd082e1c2ed60b6b4af2858bd571215f71b9088b032bcb598b0afbb4a94127dc5e58fffb1b94122ac48940f282bfc116e0c4f0b4f82b7c177e0b977bb29067c8b4209c90ee4b67e303cb17ff041487f256f520c170f0b8225c152e1597042b8315c184e1e9704a68211509f1c6e5c992bcd95eeca9b6543b2a5d9412669ce569728223c123eeed904e774b9785cafce5041bb33942d2dc2e58babb3394122dfce5f76cbd36411aecce4ce72c7e3c11beeed90417733961002ef656a728310596c9d4e58400823b596ca0b15054a85a5418ce17d706478587c3ebe09df0fef82e042c3a0d1d0ee78797dfeca1f4d604c8f245cf31ff658ff887d35928afbc573cc7bd976ecad05955c48773d96c9f765d87cbed936ecb080f55c4831db2ecb08010fc082105ddb20aa6c3b2c5ffdb6c9fb658fff8313d5849db6586a7ae09336cb08ed064e82a753db1cb65fae287a3d7b89f3658bff87ffc14328565058a8319c2cce17d7041b8323c2c3e091f0faf8237c15be1ddf0fef820fc2d2e093362b282685d489c565e99287ddb0acb08010bff87ffdd4ca1f810bd08289c3c4e1f270bd38299c3ece0ce70f738779c102e50f704998286c3c360d1b0bb582bac2bd60d07056d8311c61220a4304b3ae994150a17457d3c8349b74cb704f6952826841a4dea658bffa8295494a8ea5060b8285c3c2e0917044b8325c152e15970ecb85e5c10ae0c57052b8309c3d2eeea54f52a2694a9ea8865045e879f461220d070b83aab642ed60aeb064d82e6c3e9ab8c0c432d8b3def4a203f05218310ddf4a176b046d8301ce09e1707057587b1dbd49efa5868382b1c5e22aad96f527de9611da0c1d6cd285dac1a0e15870563b6e945252aad961d276e9610021f87062382bac2bd6169b056d8346c2d320a4104108f2a416e1c3a58f1a8290c188663fb171e9c13c3ffa317304c18233419b60adb04e98574c11d60aeb06b687fec3b76fa390b967669611da08db05c387a6416ba0a42c4d2c2dac19d609eb0bb582bac2bd60c0705c387b1c110e30916f52c7d345c799ea5e9528585bdd4b0a850ba2be9e42c2d8ea5847685ffd854a0a9d0b4987a4c2fce0bb70fdb85d3c10be17df04bf827fc17fe92a50b9fb4a943e9a17f6e952c2cc5b70992a5e31285fddb70a173ee152e34e5eb8a0c3f0f3385a3c1a3e0c37059f8597c146e0a3f058f87a3cb316d325047b692963ffe0cff057f8239c3e6e08b704278313c153e169f066f876fc177e0b972cc5b4c943deda0a58fff8c40532f20ac70f6385dac15d60a1b0675b5c94116e0c4f24b182e5bae4b17ff0499877fc2bce09b70adb8253c1a9e0b9f0bcf8577c14fe167f042b9662c3beed3258422a0fe3264b08010bff85e35784aaa25469283104114e0d4f04678245c1266ea24c692c5ffd324a0bff0ef3856dc2f3e1ddf0b3f8215cb3161df704a6bde43324b09336492829343cbdc925c71287c2411120a27040b943dc1436091b068d85dac3dd615eb068382b1c3c0e0c4718488b8f31c4bf541751285a4c3d261fb76312879342fedc6258ba282685af32364d1ce0beea41511ea25fae2b7713544b1fff057f8339c116e0c4f0b4f82b7c177e0b972cc587bdc129a3968de12c7ffd978acc25587cab09757520c2ee612ee0941266c4250b33820dc123e08df741285a5b884beed9068b82a9d3789b8258bff82ffc3bbeef98f412c200411da9bc5058a82a542d2a0c670beb8323c2c3e1f5f04ef87f7c107e0b810b0e834743b9eab890fbbb02643cbee799060385dac2b360a8964a2bef16150a0d45744c82bbb378beed90697bd7157b89cbc5840085ffc3ffe0c4104538313c1a9e08cf048b824cdeb8a1e8edee2fbb64179dddc5858f828fc146e1e8f2cc58793411edf5c58fb887b8d1d8a0bf1056285b14138a1ed70aeb87c3c143e) (ReplayFast.packedGroup 6 0x81e569da87d351829e70dec7c87d35a0b1c70d8bffb54359a1abd0d7bb2a0794e44a64253c08ac055a76a1dff0af3826dc129e0b9f0aef85bfc2f1aabb4de86f5435ea1acd0d050cbbad5ca19cd0d8fffbb054116df50d8fffb2ed4189dd50d8fffbb75415fde50d8fffbded57ef2b015047a833fc11ce1f37042782a7c2d3e0cdf0edf82efc2c7e0cbf591a82684149a08016f5a85615f6eae20d045e85e0c8b420b83053e8760cd6e20d070b839a0442ed60aeb040d8286c11b61ddb05cd8276c3d8e08996906b90341511d20def5a87fc4ada1e20de2068c404158e15c70bb5857ac14360b1b064d8236c3f3616996a06b3dd5b3e9d40d8400b7ad5c81b2bdf1f47879c3881bdeb55dfa974246432f875206c8eec5101a2bdf3420620361002deb5054485f44174a25b10476b7ad411b60adb0bb582bac14760b3b06838561d002a1f870b3c82fa43dd21f050b4e915c43b4620110fc16efd63ffe5baf797a877bd5bea08db066d82b6c2db6176b047582bac3dd6159b0b8d8786c3d36d9f50400b7ad515e9adf58f4c85a641152aef574fa85dac16360c9b05c3a45d42e0e0aeb05cdb67d615121fd135107a7d7bd6a159b068382a2543eabe350612be81495e2688cd0faf85d43fa217870fc3823ac15d6171b0b4d9a8835deb08016f5a85a257c6a9af50bb58341dc2ea1f87062382bac2bd6169b068da2bd335eb08016f5a8286c19368af595efb53d3e5eb08016f5aa53d42ca2acf50f4c85a642cd232cf052085dac10420c9b0f386b3d61002deb50b6d87bac3d36d4f59de6879c329ebdeb567ba8236c19b60adb0bb5823ac15d6159b0f6d828ec158e0c1b05ed834ec3c360a890f3c9f0846a9e092511a787be418ca1fa50ec982e656769cf758f1ab7ad43d3216990b34831a4659e176b040d8286c4a9dfb75847687ffc3c6adeb505b587dac19d616eb04f585dac11d60aeb0f75857ac10360a1b046d824ec3d0e0b870ec387b1c3c76088718808c2443d3216990454a09d43cf25baf48ba877bc2cd20c690b4e834f43f064ed12d7a827e42ca2254ec8bac3435c2eb1ee304ca8770d74eac8c52649830ac2c561e2b0599832cc2d661ecb0ed5829ac2d96652b057a8298c2bea1f231e286e9d63eda08ed6f5a8595414aa1e8105289ed84c6c2081d0f4e982f42d3a09fd640a609d611da1fff6f5a9c36417d21ee90ef785a743d3a0b5d053487e0c130608d30b8985e945ede33defc3af7ad481b23bb1386c8c40419b60adb047582bac18360c5b069d876eddf6a0d2513ab859441a2a16495814879c3df6bdeb5054482e94469e354efbdac5ffc3ffe1dff0af3826dc129e0b9f0aef829fc11fe781169da87d35c369abb58bffa8253976b17ff06a7ac054122db3b58b2987b63a76b17ff6f5ab8ad4142a1e151880824cd2fca0ac70f63877fc2bce09b704a78353c173e179f0aef829fc2dfe1eff042b85dac15d67811064d8236c19d6e1b51b909b00416e2d5d54e8a878bbc36b17ff0efbb63e4108a094d050cb6fe3bd6b1fff73ea82b7bdd6b17ff635abb75410521fc932128305c3c2e0897054ba37538d6b1fff067f82bfc11ce1f37042782a7c19be1dbf05cbbdd9472d217c9050cac8d3c56b17ff0fffa70d42efe1f7f047f833fc15fe08e7067387cdc116e084f062782a7c2d3e0cdf056f876fc177e0b9723ebbdd9472d297e5050c823d4197ea235591a82685466ac73505b5833ac13d6176b0575857ac10360a1b064d8236c13760b9b044382dc4151230910fa49e1a38e6beb35054d85a6cdde208eb05758af3bd66b0b71499aba45411b6176b0acd8b6dc15119335a2d088edc2e0da335e69a9168417061d8306839adc42ed61771050d8af7b9a6b89c90bb582dac11f615fb0ac3a2aa41536169b0f4d823ac15d61eeb04fd8786c2db61e990b4c8af7d6c6a16f504768cb3c11ba1f5d0408831241219be358fc687dc4bae20aa3707c8cb442c56dfe51b346d8d715521e9b0f7585b6c3d321699748a8200411da0a4119678308413d20b5d0ac6915c4d6e1b2358fff87bdc108a094d6dfc688d63ffe0a850ba2825143dee85d90ef7670d7202aec1576eab9f550faa0a85040aa5f959fca64253912a40d4182e1e17044b82a5c2f2e0c57061387a5da06a1617407cb63e3a06b0b3142ea640d62ffeb0153c08877fc2bce09b704a78353c173e179f0aef85bfd2faa1df70ba2a57543c5d97d5faecbde63cfab17ff0eefac0542d2d87d58bffa0f54182e1e17048b8225c192e0a970acb8765c2f2e1f97042b8315c184ee6d5460a60f562ffeb01506a785e7c3dfe9694f6eac5ffc17feb015052b6375610ae0c570613a3053abab1e854aeaee2558bca1e15040aa5a530bab17ff060b8785c122e0897064b82a5c2d2e15970ecb85e5c3f2e0857062b8295c184e0933736a82a14102a174506a2a5f94984a1f1706ba9c8952f521dbd6be479b563dea9e9506ba9c8942eea1e97052682655812a28d1068bba5543fe2db557a6a85884a9ea0b6b0bb58326c1ae21e910b2887c5c170a1dc306869ed855b29f4d5840082dc419360a9b0b4d87a6cdde2176b047582bac3dd60b6b0b5d8341c158e0c1b062d8261c3b7616070fc385b6c61221e99620abdd5412dabb550bc4829041a2a1dd31e947dd5611da1e351d90858b414920d150ae987e0c16ba1602ddaac29b54829db55e4aa8d05411da0b6b0fb5833ac13d6176b047582bac2bd60c9b046d826ec180e0b870f5d87b1c110e1771184887e242f12169904b6834543ba60b0505328764c2bd209390b4e87ff43f05e955df2aa255592ab16215fca625563fa20a890acd82e6c2ed60aeb046d833ac2e0e3091748a6f95764aa0b71064d82a6c2d361e9b377885dac11d60aeb0f7582dac2b360a5b06838561c130e1dbb0b0387e1c2db630910b4ca10543d31b255aa7a82dac3ed60ceb0b75827ac2ed608eb057587bac2bd60b1b064d826ec2ff60c0705c3877ec3b0e0b9b0f6385bec110e0d71054485bd461221751602a83455cc520cc90632825b43b26)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa85060a82855c56a178d7946b9c35eec9f28d8fffb5434143217455646833fc11ce1f37042782a7c19be1dbf6dfc87bdb591b17ff391299095311a7811580a877fc2bce09b704a782e7c2bbe16ff4bea877db311bd50d060b8785c112e0a97062b8309db7f21616c846c5ffc3ffed50d6686b1c34182e1e17044b82a5c2b2e0b97042b8315c184e) (ReplayFast.packedGroup 1 0x4b46858543c2a28d123ebb8ad41432ab89596085ffd2d1a16150f0a8a3448faee2b5050caae25602a7358cb46fd4352fca0d7567f2a8055211a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), ⟨(m.upC 0 0 [16, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 4] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 26, 42] (by decide)), ⟨(m.upC 10 1 [14, 2, 42] (by decide)), (m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [2, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 15, 43] (by decide)), ⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 4] (by decide))⟩, ⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 30] (by decide)), ⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [13, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [24, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩, ⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 17, 57] (by decide))⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 59] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [24, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [30, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 63] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 58] (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 35, 59] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), ⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 38] (by decide)), ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), ⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [52, 56] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 58] (by decide)), ⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [53, 51, 39] (by decide)), ⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 49] (by decide)), ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 61, 41] (by decide)), ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 57 1 [61, 49, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [62, 50, 42] (by decide)), (m.upC 58 1 [62, 42, 26] (by decide))⟩⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 51, 43] (by decide)), ⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 28] (by decide)), ⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.sepC 61 (by decide)), ⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩, ⟨(m.bitC 1 0 3 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 0 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 2 (by decide)), ⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 2 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 23 0 0 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 0 3 (by decide)), ⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 1 (by decide)), ⟨(m.bitC 41 0 2 (by decide)), (m.bitC 41 0 3 (by decide))⟩⟩, ⟨(m.bitC 41 0 4 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 46 0 0 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 49 0 2 (by decide)), (m.bitC 49 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 0 0 (by decide)), ⟨(m.bitC 54 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩, ⟨(m.bitC 2 1 1 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩, ⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩, ⟨(m.bitC 14 1 0 (by decide)), ⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩, ⟨(m.bitC 17 1 1 (by decide)), ⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩, ⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 22 1 3 (by decide))⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 1 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 1 (by decide))⟩, ⟨(m.bitC 40 1 2 (by decide)), ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩, ⟨(m.bitC 42 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 1 (by decide))⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 2 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 3 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 1 25 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 0 (by decide)), ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩, ⟨(m.pairC 7 0 8 1 (by decide)), ⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 47 0 (by decide)), ⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 52 0 (by decide)), ⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 1 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 28 0 (by decide)), (m.pairC 21 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩, ⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩, ⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩, ⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 47 0 (by decide)), ⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = true) (b60 : f 60 = true) (b66 : f 66 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = true) (b125 : f 125 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 55, 65, 77, 85, 121, 132, 142, 155, 193, 200, 215, 251] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 42 ||| neg 60 ||| pos 66 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| neg 107 ||| neg 125).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 16 ||| 2 ^ 55 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 85 ||| 2 ^ 121 ||| 2 ^ 132 ||| 2 ^ 142 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 215 ||| 2 ^ 251).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h132 : (2 ^ 132 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h142 : (2 ^ 142 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h251 : (2 ^ 251 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h16, h55, h65, h77, h85, h121, h132, h142, h155, h193, h200, h215, h251]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : assign p 42 = true := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (assign p) result b1 b8 b27 b32 b38 b42 b60 b66 b71 b77 b96 b100 b107 b125

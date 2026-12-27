import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25839664226311)))) (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113810124955783)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 120899075936032527735685256))))) (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 30238650343447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613)))) (.fork (.fork (leaf 119307280507029) (leaf 119309428007061)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 12550627475) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 105014032031887) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 29140078338053) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567)))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 22542605918217) (leaf 57727112241189)) (.fork (leaf 57727112241161) (.fork (leaf 31338833158153) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128105521160357) (leaf 128152926073696271925018760)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898317)))) (.fork (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412517) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 103915996995733) (leaf 134702322573477)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802102669463) (.fork (leaf 105015642841239) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (.fork (leaf 132990990575935767857922200) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 42336097181701) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56630687883271)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 118210990497927) (leaf 127007083520135))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))))) (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 59929625468997)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 112713566560397)) (.fork (leaf 121509793849485) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271330891) (leaf 61029271330887)) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 122609573945543) (.fork (leaf 122609439695047) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (leaf 62128917192783)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 134704738771093) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 119311441748119) (leaf 122610110881943)) (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 119311441666201) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 142662397308512430458470552) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555702301) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734)))) (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332690051105) (.fork (leaf 53332690018385) (leaf 53332689952801))))) (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332555800609)) (.fork (leaf 53332287299617) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 130307766132963) (leaf 134705812644067))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)) (.fork (leaf 147498100659037338227769512) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129722695761)))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005018599635))) (.fork (leaf 2007157) (.fork (leaf 112434676543674628493180980) (leaf 139104664330421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 140204310323383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 66527500640313)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304224768237)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 141304358985975) (leaf 140204578889951)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4227365) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4440469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4555175)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4522421))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473273)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4424129)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (leaf 4538823)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4424153)) (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4473321)))) (.fork (.fork (leaf 4506089) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4440565) (leaf 4407799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (leaf 4407803)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4424193) (leaf 4489729))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 13825064979) (.fork (leaf 745491) (leaf 1794067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))))) (.fork (.fork (.fork (.fork (leaf 112160387203096) (leaf 113259898847256)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))))) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 98967589650476)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112161729380396) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))))) (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))))) (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))))) (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1925187) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 113263388508236) (.fork (leaf 13690953804) (leaf 14698512460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 1925211) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235)))) (.fork (.fork (leaf 37716295688) (leaf 37850546188)) (.fork (leaf 38387613732) (.fork (leaf 39193231434) (leaf 40133034092)))))) (.fork (.fork (.fork (.fork (leaf 40267268206) (leaf 4964915)) (.fork (leaf 41478251061) (.fork (leaf 5145195) (leaf 5227125)))) (.fork (.fork (leaf 5309055) (leaf 44297167421)) (.fork (leaf 5489301) (.fork (leaf 5571231) (leaf 5653161))))) (.fork (.fork (.fork (leaf 5735091) (leaf 5817021)) (.fork (leaf 48458424905) (.fork (leaf 5997267) (leaf 6079197)))) (.fork (.fork (leaf 6161127) (.fork (leaf 6243057) (leaf 6324987))) (.fork (leaf 6406917) (.fork (leaf 53290852951) (leaf 6513241))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x153b5a14454ed453b839bc0eac077e077f81f081f0c07c903e6159d10a5a54842a76a29dc1cde075603bf01f080f9207cc286221608ad240f26429d029b80a70076d43dca1ec50b9837ac1e920e24ca0d488c602d701269a9da8a77073781d580efc07c203e481f3082221e5f455b211d5b8d41860ab5e54ed43b6a29bc0f728b9f2a76a29dc1cde075603bf01f080f9207cc2100817247a483ce91c49953b514ee0e6f03ab01df80f8407c903e611e3da32a3d3aa9da877e03e101f30a9ee50c442c102318a9da8a77073781ce40eac077e077f81f081f0c07c903e601f34ac72565b079321110ac9f42fea9da8a77073781d580efc07c203e481f30ac82076d444395939171f41aaa9da8a77073781ce40eac0eaf03bf03bfc0f840f8603e481f300c30c66aa9da8a77073781d580efc07c203e481f32718553b514ee0e6f03ab01df80f8407c903e6016b00b5a05ae07c7a1f19ab320f266b132217c110e548d0edb55da430a014d0ab5e54ed43b6a26380b920b9f0200b53b514ee0e6f039c81d581d5e077e077f81f081f0c07c903e6015c47a483ce91c4991e3dac06079d428881158465ad50357ff223d996dd53b514ee0e6f03ab01df80f8407c903e601510156cd5ee4367236780dc4049947a72239c11ee41e802a710afc3d8c100517becfa52a76a1ce41d5e0eff07c301f34abc221bf42bf02bee0f3d53b50e108da70372012610932d5c01e9d54ed6ad8a15900a22079d47a7356c00eda853405cf93e94a9da8739075783bfc1f0c07cd270bacddd0e0c870846cf0369c0d9c06e4024c21005a9da8739075781df81dfe07c207c301f3011ee08f603d8a209d6512090f0f7355a4453381728a9da8a77073781d580efc07c203e481f300c305280a8a954ed439c83abc1dfe0f8603b6a2638aa068d9e036702e7e861d3e94a9da8739075781df81dfe07c207c301f300f9a09d7028901110a17e8b8f2ab721850aafe076d44c7074e021ec879d47a7235b9306f5452a9da8a7703ab01df80f8407c903e6043d90c2a0d6f435ca19b80ce00d4706af81ab80b6904ae9f4a54ed453b839bc0eac077e077f81f081f0c07c903e601f34aa0ad54048bda18681c5c871846cf01b480a6a3d2424498e3509a2237ac1e748e24c1b740dee06e7155349a921e76126c865167d2953b512ae0541039c83abc1dfe0f8603e6894595a127222126c865167d2953b514fc0541039c83abc1dfe0f8603e6954a80f3a9d2c022b0d9cc599805004234a22fc284a8afb332f54ed453b81df80f8407c903e6014d471263d2424498e3509a2237ac1e74953b514ee0e6f03ab01df80f8407c903e64d49a7d2953b50e720eaf077f83e180f9a4d9f2a81a36780d9c0e2e12560acb89e721ee6a9da8b9f0edb09364328a18c00bca54ed453f029fc195e065903808393819ac159aa9da8a77073781d580efc0eff03e103e180f9207cca909040145efb5299104c098f04cb81cb00e5c0e9603a603bf80f02078803c481e340f1c531a28c8a25fc0984055505578156430a68ecf434021a050d048d064683a19b00cdc0cdf0338019c80d120d1e034a835f80d9a0cde069381ae00d1c0d972a57952f5110f4342712c4e2f0777261410c281e680783352c0650c85b203bd21e196cbcb96e171f041e0a740539087b03bb91deec107594f817a84f4a1de2080289366a0221044088c044a044b011300e52072d039c039dc1d0c0e8e07478207ca6345487442f95231110e0444072b2397d09840a67a35b0e7b45af13db456aa2f8ca059548428652160aa4141308712d3d82a8a6891f029a81730a0d2d28002d6016b40b5c0740473f3516ca8e88618a8a90bdf67d28397d0a24046946dd236ed0dbc8d9e036801b480ddc0e2e038601bc81c1e0571058ba167115f605fe4603027bd09ec8a6e13ad4fa5030a151501cbe851208bda5058234c6c828d153e941cac898e2a1921850a81e85ac02d6816b808d08740473f236e91b7686de46cf01b400da4070e071701c301c1e117b2a1d02e7ea1bc2f7d9f4a0b0f62a30bdf67d282c590b388afb85b14fa52a0c0397d0a24053a17b7a36e91b7686de4812a36780da006d20387038b80e1806f204f72f91d17becfa502d6016b40b5c07406a058e7e830c014d0a81a8b66023421b790da40e0f11b224be9f7d22e3d9d7c39f90b5cb806a80e05fe457d818482d542f7d0ae40c060b3951c205ef21941a78e8be605f3818e818ec0c770653819500e8a0ec703b281fa8a79608c629f0a13080ab2185343ba21a010d04866c066f833789bf8885f29ea891a9110e0fba45af0172156654f440fcad31903f0a16b84ebccdfc442f94f55123e52fe295d4fb883ba291a9110e06191f7505ad13af278081f74ce7c030c079a8286828780ab40558a1935367298d14e110b5a05ae05af02d7ca72853b129c414ee4a7708ebf29da8ee687575392a9da211b00e9284c2a75b538f29d6a130a9c6c1ca00e840e7f698c073ea6fe2217ca748876107d383b99a730053528d68798a9cf21d680edc8f9f43e8a14d697b54beca734d1ad03a4d38da9cba712408894e2e1e5c879643a75318874b83c3e99fc1f201f1cd3180f8b0eba698c875e83b8b4c603b843edc0fb2d3180fb505d103b003f19a6303efaa06851fd29b814ddd0e820ebe07d303ed921ba8772673e01ad19ef23cbe0934865069b8a14f014f407c0524505c9a0d3040045ef2132009920e5703a503a5c1df60f0ea015091f29ab211b00e500e97075701d680ec0531a29ada2d78a3461d729eda4dfc68352221c172c1d729bf8885f29a7a1434143c055a02ac4ff4820022f79a67484c802648395c0e940efb078703c3c0be4533f27512130009820559a3af05ad02d702d7c0f0ad3191e0f532c439d01f001f4c0fa72997a16b40b5c0b5f03e8b4c647cfd3db4a0b48b963f6b08c628f58221c110c407c1df18ef94713e4da003cab4bec0c30531b42d6816b80fb4d2f60fb34f6d5fc5055aa19f0b3e02c914bd90ab25311478703e980fd14beea61a8efb03e003e5a97dc2f799f4a530342fa01ce80eb00fae07d793ddc0a683c9ea5fc52fb6860b39f80a681dda9bf88534029aa46a829a014d49bf8cec211e2cf4ca8f8137f110be526742c101110110e04410f2ea10f80d9c86d146cf01b481b7406e90376037b81b9c06f50c4914af8a5b80772039501dba95dc12690ca085cc296821748174c0741075f03c381f4c07e827008f2f8200349dca572840903a2810010934cfa5295ca223c08900e5e6900018608bce09e644cf14a628ffc3bec0ed885cc9c9b05c9a57305cc0ee9040045ef21941a5488be7031d031d81d8e079a43ba219390c3006c446c72363d0cd8067003390335c1a2e0cff4dad4fa5294914a3c1d9c2483430c1179c13cc84f244cf14a550a2204562904a151917e41da509a052020ed50400440b0deb19e4d49f40eec4ef35bd60f490912638931c6a1344479d209264249349f8a3564d491e3d0cde4c2a49079bbd90f6820022f79a4f084c80264ce7ba72351a283e003eb81e4e876e430c01730a356079e6517870910cd806890362027995b98899f68234fb2293021f001f5c07ce45af02e5a76b548b913ae24674443021ec796c06ce46cfa1b45811a3be51df1947c880f851fd2765a36780da006d21c498deb079d23d240e23a36e80dd20dd706e702499092498920473823f8a470849a425b01180129cd1fb1240d1f5824d224d9095897d0025682ed8129c84b568fe0150855b548a50e8a0fba43cd2186593c4ef9477c651f2203e1488c713e1e560c302b5528d103b7d131c087f043d091690d9c86d146cf01b481b7406e90376037b81b9c06f502e49179c13cc84f268d583cfd09a052020f534fa5022087975087c06ce46cf036e9972426fc09c059e20a2207306716873285af503582a687a9849b212b40a8804ac479fa11828d642ad917ae854a4d83078245af50c1826001304098451ea43b93468e7d9547950f800f9603b63468e03e5475d17bc8650431d031d80e8a0ec7084fa1a010cd806c426fe219350c3091aa0934cdfc442f9471d110e08861df18ef94129c8680433601a2458524f6d45af017a9e68d40d11d9c072a03a401db9c4b42b381cec075903c001f040fa807d828db213080ab40ede68d1d0c6a86794319a36451a31dbd053526fe2217c08880794430c51a28288a045849b33e940a2204561022aad7908c050c7095908879bf9040042e6123f16f5845e7066f82499092484f244f321b28106c084f92210c8e04df02a583ed4df5608028bdf44c78265c099804cd026701cb00e5c0e9603a603bf80f02078902fc82fdca1ea0eee689b943410b040618029a02318a2c251630767a2638a2e08b9f210081e1116cd45ba0ef08511a2ab093642b886f691b3c06e518be812b10ef4c1e8077d21541951cbecd0b5d43ee0934885f19498a1211d9e85ae02e60e24c6f58049264878cb644a7544ec8402078445b301158a29c50fb1d9f0936448f8263865a4158043bd21e191b749434687c217241b3c094f02a102adc7a4832a3055b22a5877d42e3c667a50fb05cf8ecf829681588158c0abe2868a2d7c0b5805ad02d701e190f08d103442f8ca4c1d9ed11403bc21de965a684ad024d218600b98389326848deb07a4848fc44a72249919be054d036502ad99c24a1560c3005cc1c499224c79d23d24247e2337c0d1a06b20365123e809f24e0a077ba14d882dc3beaa1f00778430c143ec1d9e8a6f077d307a03bd4173071263ce992bb09365969a253d96c4275ca1a085822872a14b40a740538053713dec1d9e8ef7477d33cbd118c37ac02d740e2849b274f00a2404f5437821bc91b3c06d2037281b78312450d142d6016b40b5c08d643c321e1108c0317f095905c99e5f4ec21e0d050d050f015600ef40e66a193389f1cf74dfc442fcff485db283f87cf22d7a7a54e27c3e241005131c46e61cae0efb9d69093644eb942ed12ad37f2126c865166fe229dc14fc0a7f02a0839bc0eac077e03e101f24195e06592835a16b00b5a05ae05af02d7c1f1e87c643e221448a142850d1e9d063002f293e94a11e4f384707add68497a4f3f43690dc647a48870207278173019ac076d44c705668318017949f4a061408bda38b90e328d9e036a836e81bdc07010383039380da80cd602b3226380eda85cc029a8e24c71a848931bd6134447a483ce90200a15c4162c857e26a48209d0f3a84d54a2d05c92068befa82003417d08140446073d34189143d4186a0c04e7c1cbd09d76733505444eb828789e94339967d2839dc0eb0075a07d383ebe777d413d1cee075807d393b2c793d412981a2872903a6b39f075bd3d28a06ed0464394befa8200212699f4a5038679ba11b008da046e075f81d900e90b6f842968deb24b241d36779c39ec1d6f3c0a0b0540b20984055a039503b781d9c076c03b903b3e7b6d40240b90501f2810940140ed08f2703bb01d341cbc07929e03098f03c0cec2850f1405d131e072c074b03bf80f024b431d9f501543e04ed6820022f799de284c802648395c0e5a074a074b83bec0f000f0f9ef10f0e07d3091b89ef81dca0b90500243e0407c820033ff90812040a9d854fa5275a13b09159c0e7703ac01d681f4e0faf275ecf77a7d3a160816bc4fe827f0a263c0e580e96077f01e040f10078d81a30a77073781d580efc07c203e481f32068d3ec5110c4fcb27ee21faa7e1d3f4d159c0e7603ac81e000f8207d4076f22e5e78053f0d0ba20742075f83c3c0f900fa727e20ee6822301ca40e5a0738073b83a181d1d0346172f3bfa17bc8650604693ec89f6e863a063b019500e8a0ec703ba2afe43274ef8c77ca4081203e13ad2765c1fa1df4c3c9c0eec074d072f03cbc1cbe079a03cc01e480b913b561e3e84440f530bdf4328a17f017f40c3e061f818800c420cb6065b83a1c0e880762076301e280f9407d607e703f5c17dc4f8442d6016b40b5c0b5e0d3421f910fc087dc428602878312284440f3340d127b693b080fb8cdfc5f7d21730110e3b9e172f3bd60a7405cc1d9f0cdf5beb05f29d454f7227ba13db6777c2d789cf81f3a9ee005cc0edd4dfc45cb011143e741001098004c1026113d811cee075803e1010140810076e66fe2217c86c53d5d9eba87569eb94f5b27179853839481d219bf8888776e51bd3423601ca40eac0ebf03b101d900e9a8748429d0e279db843958490737f2159c073c03ac83e187c8e84c20c29a3b799c5e079444434dfc925e8d9cc6eb40f4e43dca1e7563481ec60b61385e9bf8cf3303ae03e7a77bc11149e604ec59de94ec51cad040145efa265c0998072e03a603bfc0f124f0a19ccb3b081e0c8512276283b3d0a74098e027aa1bc10de48de646cf01b481b4e06e5036f01b909e240b9f20b90b6602d901e11448487864eb0b37f45a2e1dea10be4f03077732d0c56aa0ecf44438f06a7611d3c83ae4ef795824ef583ca33b50e28d3bcd9de8acb0463313bd43892044403ee03eee77941609ad4c3b9a765c1e6276ac3ede777c16080c32d6a608008bde676593b55080a040802f883c9d143c4ed603e7214d00c304ade442f93b78110e1dba0ca0acb055fc83279198c065643642d12c6cbd3af832853b490b0424756b533399450f01e559436c10d442f8c9ed2424275c9d7a4cb2676093b08388e853517d9b0425b3dc1609c4fc8f190b0431c0798d31c0769d055826592217c9d704eb7821b044481170c2f06330b2c0e23c100117bc898f0264013240e5a074a074b81df80f000f0f02f913a89143c077642e4937f110bf3a5a0b924e7b26fe2217c48d2ab06029a8f0947d22be7d0e13a7209061c19410a1a05581234aafe408882b061429ab2c10f048cc62742017b5687c86c85d8b219b05854d9b21acc86b443360337c0d0006a657050b5e03c1211126fe4275c143c4e4f42d682d780f0a878266fe2217c110e1e5d47672367d0da28a67036801b4858528dd706e701a251a2c8d174c49019b019be0670034001ad019fc0492447f01269126c8906024001df1129c84ad1240812b117ae846002a826c1829a01862718c39b80eaa07c007cb01e49143c4e1d3ad90c2e0c18a35b91ade86b9435d219b00cdc06700339033e81a8e0d5f0357019c491f6057c02da06c8063ec373f124d276f09e132875f670682571218508328338951ade86b843370337c0d2206ca9bfd06504c18938510a9c06564fefa1b2529df26fe0d38869e43360337c1adc183191f9058e42c6a15c9bef42f7990dc17d60ca098f3424d21941150e065644a72178592c41941150c099f0ee922ad913f68656518a833385ebd322d17ae982f30631cd20cad0c463eab09364328b32c90ba205d502eb02eb80e840ebf03b083c3c0f900fa703ea83f3c0fd40fd60657136819b50079866d281724820e4dbb429d137089b2a8530053301ef90f6ccdce2086023dc1f7ea85042b88185021ecaf235221a15901776375a11870fc782d6016b40b5c0fc747dfa1448131c11d326cf8235d50c088a7621b050c028703d19131c11d30ac0104307dfc3b990a6a4d95428703d1982180fbf422b02d980ae20b37470ba1c311b3c06d00367038b81c1c117b3a6f0a1e030c014d2683c2e7c1dcc853526caa14343d64e27c7dbc10050de086f246cf01b480d9c06de046b2235d117e945e9ad28614030c043d90c2a0c2f03cc235bd0d7086b947dba19b819be067006a38357c0d9406ae26bf22e3c64fa85ad20be065085efa18c00b92327d42d6016b40b5c0fc747dfa14480ae22d5e66a3038390da0070c071381c74166c85b943010628a68381e619a7a05c920838ccf479d238d41c499224c6f583d2426888a1291f7e85ac02d682d7816be0fc747dba14480ae24d4607a3335241dcc853a04c70c69d621a88f65e47049a63c7a24de6a04115868468b3745630385d236303ca0a8848fa26900ab6824d22e3c820e333d1e748e350712648931bd60f49050948fbf42d6016b416bc0b5f07e3a3edd0a244cf742b891e3d126e4d0f07a32151091f40ab6668893474153ec16b82dd065042ef0199017ae8c9e5240a1b110cd8068c0356835780b69249a1a6cc9461a6f04561a11a2cdd158c0e1748d8be8e834cb0ca034d4275c0b924107199e8f3a4712637ac1e920cbc067328fbf47dba16b00b5a4cf664ae82e7c77342f7d99bac8fc466f81b28920e1b200493215c411ce05ba47132389d0e288d9e036801b480d9c0e2e070701c34162c9d37459b2184216c42f7d0c600ee644c70d08c0ae24cc505eba17789482863e02dca38991c4e871446cf01b400da406ce0717038380e1a071e18919d37824d215c468460f4663c7a12c412be0ab6665d232380a9929020f7c8a6f1791a23dc0f6c899f2147215383d6412690ca0c1cd25fca1748174c05d4032a81d041d7c0760078703e980fa80fce03f401fa4127c04a20797aefa5143c0618029a01608991085ac02d703ef90b924c8b03b9332010aaa0bd746b3219b01adc4c4498b904c2247e260905ebd321899081dca098405cc6733091f2640215540b92ce66118c098e2631215880a7207b542e482e7c98ea0fbe42d73f848200a2f7d0b240b661711a15c443b207a245430cbe817ac85ad07e32dd7c565821bf4308015f88714209e98800b9f1fc422d980b924c5107bda2f790ae24a3f07e3216b417ac86b542faa19c018acf82a98888bde42b8886440f4485f54323013886f908c9e44cf8363948cc13c217ae86b4466f81b18982c35b91ade86b8435ca1ae90cd8066e066f819c00ce406760344834780d2a06a00355035980d880d2f034101a340d280671261322abc0b922f5e981a8a27451329ea9653e100842889305c98360fbe65fd4c168200216b80b2c882f15bf1c9f08010b660ac02c02020c60dba436f236780da406e5968b3f8845b312ff01ef68b9f2600aca7c20108511212f03f190b5a88020f6acbfd42d6817245eb52d107e34cadd137c3d5e171e4c160800849a432832d090a780a7a053d814f81cdc0755075703bec0f8007c103e503e581f2e04a1065301e4980f88a1e030c014d00b042a8003b632e08131c4b8503e2a16b8173e4bad07c727d552b1c17e7062301e710a224bb846b7235bd9732066c0337060511a1c068906bf036180d8806880302831bd0c5c4bba03dc2abfd0a2c1f774201423fa5b181724a1342f790bea91db430281b0130288cdf0537834580f7084e2656f0b3e02d912e351adc8d6f435d219b00cdc06720344835f819de0691035f019c420aa0c6f43ce21444972a8a6f029c81ee196c61ec2080098144d6aa181489b08c5e420a07e1196342f793d5e8bde4537814e40f7087b065a7920ca5aa82d9897023e3a16bea91e131c4b5b42b102af814de053912a1040c50f7087b046dda1b401bde4b6325b421b110d8a8d8e4336019b80ce00d2e068f8345c96ce9eaa0b92d0ea2da8b40403ce21159977410011adc8d6f4336019b80d12069506979eca85efa2e7c6d14b68902b8885c8c0a416b466fc8d6e4336035f823c631be08008d7e46bfa1b010cd8066e066f834b80d2c0d163d950dc73f4149da84bd32825a99049a45ef2194195f68be605f3818e40c740c76063b818f00e8a0ec703b281f601fae05f003cd228780c3005340326a1b110d8a86c646c7a19b00cdc0cdf03390335c0d000d2e06a3035780d2c0cff0c298c9e14ebc858202d6016b40b5c07e543f0b2c41126e0bbe02e4b25882002427d961805c948770bce258401dd10ae32c16364048fb1b9b892684c702e7c43b44a3f03d223dfd0a881f9d4fc7823fa11d4100117bcca2b4567017d00e74075803ad01f581f5e04050204017c41e4e8a1e030c014d095bc07ce45af02e58596886a44353219b019be0680035a0614d061c16080b924acc07cfa16b8959a3bd2432821300098218534e472401559f6066c1d8b21b1129d4cb41f7a41648957484c002608130830a6900543b7219b016cc06c4064f32af40fa285ad3abd0571251f832383dd415c4956a07d142d80231a54b412690ca085ad16a4928c418de8638432b218b843ec86c846cb219b00ce00d1e034a81ac01acc06c40347017b50bdc8c9f427c8d9b16c4c095f02580d04513f68a2e636d0650459f128bc952007ba464745dd8290128fc0edcca4d024d219410cac86c84364a1b291b2c866c03370337c0ce00cfa034a81a700d600d6603620c8ed19de0691069b8349c0d1c0bd742f6a3279193e8937025681174144e362604af892050c843411455b2146109d831b6054fa26780f3c84f8028881158659a050a431492940396eb2e21400036e909f40d9e028021c840e4a05615f4f05600c49249c4280419410cac9cc44364219b019f406c4064f2327d16fc3411423ac96496e50c9f96e50c9e8200a2f7d131c0a6f05cf8da296d120b16612f218400afc0abf21c5110bc413c16b40c58b52a190e05de11bf28e3464f4100117bcca1b4264013240eec8a1e030c014d066d08689468ba19b00ce00d8e02e4c9158200212699372888e022401ca01cec0e8703a302018080c049d072f2ef8d143c0618029a0160893f005c91c6a0ce6509840986043b1261818dec9fe11ac0650832823318193c86c44336035b9a00c16b00b5a05ae073fa1cf993b2897f026102abc0bd4072a64498100517be857105cf90de043b4230e50dfa1cc10c20057e04fdb0e28133e08274733aacb10a720abf568f040145efa17240ae249bd1bcb81ca9131c0b9f21bc08768461ca1bf4398218400afc438a0413aacb1157e056222178ad1c0e64873559448e67862b813802854321c0bbc0c9e4c14b25882002126992c6846c0236811b811be075903b101d90100e080e03a6aedc9143c0618029a016080b923ce91c6a0deb092c8074864bf2261810ec498624c708e4493160eba45cf82d980ae233a464c6216b4179e075e42e0b0de015de86fe1abcc9461abf238c679705ae0637ad38c3fbea4e069c10bde43602337c1a2c06c60279232790c187f06673285ac02d6816b80ebc8eba44c7010050ae20b9f19d230de05fa28b1642bf02bec87140827559622afc0ac4442f15a381d411d4eb2890ea504c20923394f2478a17300a6a08c624a9495ca487c78f9c4f81e550c300a1e247e2e24c6f580cdf03651241d93cc160891e633995e748f49071a838932449816b40b5c37ac247bc9418336019b80d880d6f0364b7a5a3c7a1269126e490f249ba1b210cd806c4064f2321dbcbc19419228c91a11bb019410d180d3606a301ab41abc05b42493124a447562f5e3848a78d1ec6bddc8200323e80a8804f9055b2d01010ee8482021208e44170c8c8e153f0d7e4360219b019be06c611ea0c9e820022499313804742483840d8200323f119be06ca24809241c91f61b2049190cd74338a19b00ce406c4035d37a5867d233fd0cd8067206b737a6866f2a788219189ca3c7a151082de2ada21ec861506b7b05a835cc1434143c3c7e0b92410c22d32231891ce874e43a4a287865e00b9f0eb946b742c11238d0a688d960934c8a4244f1228d6732b2671e748f49071260abb02b002b180ac8098e026301310312485ac02d681da11dbc077503b8a1dc14a2606e54373237394a842b2c06cf01b400da40dba0370837781bfc06fa02e6815c48f1e893723eeb22c508ac17d043b4a10840a884889156d040145efa11a5117e08275bcb10b990a2888fb2174817f915f6333c162f061846cb489e19cca16b00b5a489d70a30a1e46cb32671e748f4907126236563c382e7c1dbc077524488770868f30ca068fd1fa590124877422b01da58f1e854424418ab683b5215383fbe84e003229194464f41da90a9c1fdf42700315c0c8a0c9e4362319450cd80af706bb060e849b321ad08c008bf02e6812358f1e86e142569df082700315c3038cbfa08d08dba46dda1b791b7c8d9e036801b481b4e06ce037001b940ddc06f9037f01c380e200e2e0390836b80dda070003860389c1c1e0e06242283b5d17bc85cd048f2323808420c9e4362319450cd804e224bd0401424d224d917be85202405012b1096c097b048b81228129c85b50413a15c4905805fe641781da55fac862605b7059e84fb0151090562ada8e1a2f7e17be85f6241122afc0ed4854e21610108185d317960ca2c817447382db811f6059e476b31950133e065c4331428e85efa194508408c0704db016f10a2805da032e2152409d20566433405298256c78f849b219450a940ab7055d0157812f40ab65971040c51b748dbb46df236780da00da7037001b940e4206ea06f7838180958845523f52154465ee065c43b4a1770150cd9ba16f6123a8fc6845603b4a1da98f1e85448c65049a42b891e3d126e04ad23e683b5d191c0c9e4362236390cd80670067701a300d200d1703b5307a0152c09be027c32c6849b31f110a940aba02a802ad90958854414000769a3e1222fe3d4424d917be846846dd236ed0dbc8d9e036801b480dca0dd6037f038b80e42249443860383c0958b97242ed02cdd0b3c8b4e031202c5d667817fa126c846003b5212b1506086e543732373908280d9e036801b481b740dde06ff01be82062c202217321da50a288544047d82ad90a9d17f20934894e45df02f5d64b08cdf1ac9a1b19660410050ac40ac702ae02af8173e0ede03ba81dc16ebe25421596040c51b748dbb436f236780da006d2036c81b800dca0dd6037c81bf80e1c07160390836b80df8070c0392037fc8e420827445f815f88e9a46be042f2327d0c7c4755422a82f7d0ae20bb6058ba167972a650da126c8bdf42562e5c9492a057102ff2184458bc24d98e888456022a81da50958848a03b5307a076bc1269126c85e502e6815c4162ec7324245012b1095a0bb604a731c94177c0b5745eba17910cc4d64e126c8bdf453b21454091c897b1cad82d5d0bfcc725430082ffc16dc28fa17be8b1742cf23078a1b41005081c08a7057311bb18dda8520029b014981dacc7020210224d917be85cd0246a118012f6470a02ff22bec162e8c1e16af0bdf430083018180e2495058ba1671169e877a0934893644738173416dc048d42cf212d812f6094e454382ad98de2076944cf90a390a9c1daa17be865146270189967fc173448f51b658dd208fb14ed0536028a024d917be85b805b7011f0166e84ac42300e5c912fca49505a7017f98d8a2c5e126c8bdf421031b0d0a6c0514236402c5d15f605fe46030301c4c9eb337124a82ed872e412b217beafdb0aa4a1844183e14b21dae8a76426c81da583d01daa080288274210822fc0afc4651426f2ceb849b3020c713e0edf43eca1e551f3c0fbb04c7028780c30053419ccaf3a47a48389302d6016b40fb4c6162345a1588157c0a6f029c812542062a7be07bba3d991b7686d0037511a30095884b6084da3238150e0c9e455b21b110a9870e208aa879a0802849a449b319285658103153df0209d1b748dbb436f236f9117e0d9e036801b481b4e0dd6039081ba81b8e0e06233401259121e048507bba12b1095a045505db09e00507e094e5c5d0f3f849b2125016de08f705b7011e41ecc84ac425b0e5c921368a87055b215288ca8264f43d4a1158152c46241e7f06514330019742b3410010d888d8e4336019c019ae0d172b3b0aba055f814448b7007a9479fa3ddd093489366312118b108aa3103024b21b891b3c06e510d4212b1177404b605eba426d09620ab642a7070910cd806c419a20c9e8200b1878092cb103448782ed8104ea846096b08e7047b83d99150c099f1615c28e8200a1b891b8e8d9e036901b380dbc2fd0104f0401449b21038082808a722da817380aec08f622eb22ae80a2245b803d4a3cfd1eeec5dc425681510156c854e22fe012b108c0048617cf846885efa1b950dcc8dce46cf01b400da406d60376037781bfc06fa038c01081133c45e544db017f90c0a16784fab21a2571a4345e17be86504c10214500bec04e90294a19085b92327a0934894e45df0153464769fb666ab093645efa19450c6008d746dd236ed0dbc8d9e036801b480dca071006d701ba81c4e071d06e3816d48b5c0420424b23ddd090c04ac53c002ed84ca085bc46033172828881ea583d03cfe0ac40a6f046ba3ddd1b7686d006d703238193c86c446c7219b00ce00cd7068bafeaa2cd8ce650a180a1e19a321d380f2cb44e430a030bc49641e5608028bdf42d6016b416bc0b5f22a981e500f320f3603a701e550ed087964797226388ae0840e05730229c8ae2856202ae0c0054a8410314840a2bec0bfc8dba46dda180417fc0d9e03680620d1b5c05a805a701081124e08ef4929317c60770401612cb15950a5a0530053301e450f20b1034487811e0ee9c10050ae2437810ec886fd668c0f1e42bf0f490104eab2c455f8158869aac42f198e81e4563481e420802893645efa28780c3005341e748f49071263267210c10ca88a588ad6056b815b40bf00bf603e921f411f3c8ede542222c5937b4898e03842dd7d1b3c0da702b101b940dc833f103d4212b10930c1e802430f768200b12c80fbc87d943f101dc1131c44f74207023d80ae843ef6284914410ac43689024ca2c590dc48dc6457d02bec1b3c06d00aa4a1c401c4e05b572ad08d7627d011480f78a51305378c5a9813c36e91b7686de46cf01b400da4071007138371c1c1e0e371815224b9162c8b8e0b6b08d743d52229a27441005899a2fd3626c229bc0f78c4e70413a1b391b3c0dba046b211800f54a82e20f407a085efa15f8117e08d646dd21b791b3c06d203850383c0b200b165816a2b9c183c552608028bdf48318209d117e10684bcca3678183c070a02c8302d8200a2ae80ac405111b4481ea90f40afd160f401ef18982857e83c9040145efa2c5915ce154943088307c8968082743672a6b91b3c08f77d8108bf048797a085efb12250ac8098e02630131031248edf43ba81dc54a2606e543732950856580d9e0368074dd1b740e17070f1124c437e85720573017f950608c1e045f816a90b3211a608028bdf457d815f82a9288274be802ff830d685a808d304004200a194187f60fbb076fa1f698854446a42b1029bc56580f774413a1084191c0c9e4362236390cd80670066b835180d5a0d5e03640345c081a85b40fbd2138a0bdc1005126cc4600818aacb04f7c06de4413a1b481b8e87f20802849a449b21941157e051103d4a3cfd83d00f7762178209d117e090f2121a12611b3c0dc74372837580da406de023421154634684ac45dd012d817ae894e425882ad90a9c06564e1221b291b2c866c066f819c00d120d1e034a81b1019bc0d2703470ca7c6822327e0d9cc23e46cf0c40d0dd307a6126c88a7047b015d888320468446ba11800ac441fa024ca1b891b3c06e50388012b10b6acfc617be865146dd236ed0dbc8d9e036801b480dca071006d701ba81c4e0e3e06e3810810932892e429c910000b6a0b7742dd2301c197c1906126c890e1c62012b143f03cfe86ecc3b803f3015c40802c3e64207023d887dec3ed058b30ddd800cb92d0ac4cd9e17be86100aa4a180417fc309942b1300a85bd887680f42c3e0058b30ddcd97c100587828d9e036701c401c5c082742da810b410ae43cd0497237190dc886d006d38389c0e10071c626d08e7047b811e40f68899f054302ad90a941b7a47ab2198883d10a3a17be86e20383092f90c2030a0453783de983d03d5a0802849a449b22f7d16f6057110ed10de0162ca30e457d815f887140827436721b451b4cab2c46cf01b481b4e056206dd01b881c4c1bda46e701c4809328bef05ff816d411ce08f7023c816e509588baf025b01180129c84684226812c90a880a871e6f0bdf4453823d886fc154943008bf6d61328dae42b101b401b7640c617be863005f7881490c38afdc1c4f375f42b1368983ba81dc50802893642b890a3083bc42be455d02afc0a22076a43b4b07a01daec3032191a239c86928d9e036701b941bac071003908209d0b6a057e045f886fd1c1c8e0f436801b481b7e0e27036f011a108aa047e42562122872e485da063f85b98200a1269126c8bdf46dd01c181c4c3675458b22bec0afc1bda4413a2ffc0da28da643690369c1b9c071202da816e5175e0bb605eba12b1177c046004a7211a10a88cfbe0d0886854336019b81adc06c80362b7a58200b0c591b3c070607130d9d5162c8afb02bf06f69104eb95656760da68200a1b380dca070e03880209d0b6a057e10dfa38391c1e86d003690389c0dbc05ba593b22ebc17742f5e08028bdf42070229c85c48d9e037701be40dfc0710071710b5c0b6a42e6428a223ec85d205fe457d886fd1c1c86d006d70389c08408a3716ef09b603200cce421042f7d0a50852a461304e985efa36e80e0c0e1702342d9d5162c85a8057d861ad17fc5526093486e00388038b8091a85b5025b01180129c846842a2036ed0dbc8ab6436801b480a9c0e270707838dc626c88e7047d83b59133f0a3a0802849a449b22f7d6ebe25421596040c55c968b1646dd236ed15f6057e06cf01b400bfc8827437001b941b5c060105ff0229c0840a64f4c41a239c12ce08fb05d7817680b500b4e025623b5917aeb2a8124a212d80bbc091e44a721480150e428e44cf881883b4c1941494a195a0802893645efa19450ac40ac702ae02af86ebe25421596040c55c968b1646dd236ed0dbc8afb02bf036780da006d202ff2209d0e42072506d701c901bfe060105ff02ffc492a08a702102993d3106865c44b3823ec0b500b4f05a7019a914ec852649291fce4230022fc2fa02e633fb1040145efb08f8104e857e045f9090d1b3c06d90717109210ac4326b5baf8e54c162c86000bfd049843722369c0e1042210b1b0dba0371040c50ac4126209ca7dea0d9cab2c46cf01588af04100517be892e4371237191b8e86e446cf01b400da40da70367038b81b5c06de0384040c53a6e85622110a2bec0afc05fe4413a229d7edc100517be8b16430002b980bfc88274308822fcbd041005126c84120238011c411cc076603a4a1d711d76898e049721b891b8c86e446cf01b401b4e0e2e071381c200e38c4e20a22cb5a0b5c0a1e030c0a12136da1ad40d8bb3ee849b22ae8157e05621c5307eb10dc48dc646e3a36780da006d2037281ba80dbc31890256211550fbcca2598b45525104e8601613308274367236780dc404995a7084988200a24d94380870647072383d6ebe8d9e036801b480ac80aba055f81b380dca06ea036f326a8200a24d913ae41014209011b008e004710239023980e500e97075701d680ec00ec603b281d988372389f0eb9058220ac83a7d0a1c05c92083906610a5a05350298029980e928754475330430173e0ebb4ea2215c40dc48dc646cf01b400dfc0e2e0713845ec16eeb39a117da19001574279a0a553ce91e920e24c82c6417f03a4b0430173e0ebb4ea2215c40dc48dc64372236780da00da707170389c0e10117b126ca1639175e05ac0bdd08c62086105b60bd416d07bb8195a82e285441ea0273107b68848019260321c7b7aaf9a156c875142a7379786473ce185430dff03a8d056c24d419b80ce00d4706af81ab80b683ddc3fbf049a429d014e014dc0749475321d516f5832da158b094e82881052d0a5a053a029c029b80e928ea643aa213080b9837ac20860231a071505140b924107208603aed0ae304fe0a6a0a6603a4a3a99173e054645cf412a430a043d90c2a0d6f435c21ae50cdc0cdf03380351c1abe06ca0357016d0825a074945cfa2fb993ea16b47bb8de5e821a8b5f208d245ed1c5c8d9e06dd037dc2b00856004c708c700e928751475321436089d04145b4a8ea643a8a2e7c0a1a07495c498dff109348a8704a721201bd1cd139428416b87c6a344e46c723635e74b6f382ac8e24cc29c13500a8c051c4eb009efa01c214300a1a050e050f815680aa80aae02ac103650b5805ad02d702d780f5103c27d1c3673461d40ea079fa3d1c0f4a07a05fb987a183d4b03801ebc07aa47ab303347114b3347b8f09061bd21e5f85efa1945187c0c3f031001f8131221f920f5c40d04567039d80eb2078003e081f500b9302b68158858202e4c0cc8563340a87a7903111e1c10dd46b3219b01adc10f6689d40c203a840af8200212690812088e022482018093a344e431a043d91adc866c035001aa80d600d66056f817b9165c17660f4c07791b3e344e9df18ef9477d24089429d029b88116407c204681ea508008bde43282e27d185e04c80264826581d9c877c5d8a819590d9086c946cba19b00cdc0672034a834bc1a0eb38a172c05cc1dbf07ce45cb408182e490204809687ca07cb9015603ec1e28713e1f720f8007ce55839010d65a501e91df6389f1f0f407707670e27c76fc100117bcc0624202017c80f048c2f1f3f0f9f40bdaa349433601a800d480d7706bf0b2fd0ae0341a0583a1685d8b4e27c1e7eb44e430a043d93a4e1d2c06b7219b01acc36f316a387309bb9c247c8096849a4328229ec0a7c0efb03e0012780942d45a08008bde601d22b3c0ad007ce558382c1d0d4886a646a7219b019be0670036403638687e327a0f528779713f0bde43282f3610b043fe445f302f9c0c72063a063b018f0194e065403a283b1c0fb00fd702f8019487fd2400c429d0172466f6275e430a01448131c0b9f1fd38b695267007e54faaa27bd3c0e8c46035a21e9119be04d4036303dbd14cc193a0ee884c202e6014d44ba4864e430a01b110d8c8d8f43360337c0ce40680069701ad019fe05ee42890ffc07fec1e070fcb049a42d90e07c0fc285d8192a094e824d214e014dc0f6f47bfaac583c8e253a0b5805ad02d701f957b941f860800bf921fca0ff387fa03fd6420501d187f9885ac02d6816b81cfebdca0e7d04005df30fdc1102e07641fcd389e872b81d29fb8439d80eb2fdc20800849a5fcf2223c089204a403a30127409403fa4429d017247f5e897f02aa81448173e3fa7073fa2eec7f60073e4f45ad36d21ec863106b7a70c02d2c2d99f6541448131c0b9f1fd3839fd3c0e8d664a42ae5697e9a16c86c48cc8a0e5484c202e6014d45a98bce95a353be61fb821d906df0852d029d01d21098405cc1bd63418874381d89fb8412690ca085d205d303c381f4c07d407e701fa47f0c0fbe42d73f859fbb0172417ac8d6646b3a1ad10d6a866c03370337c0ce00d6e06c381b180d8210f6228905ac02d68f7287e34e0b44a722c067bfd3be61f87a25fc098004c10261026180aaa0aaf02ac8614d0d00868143412341d0cd8066e066f819c80cec0d1e06bf033bc0d2206cd035c0365c7e9a85ac02d6816b80bd43e4219338fca5c49cfc847e66bf4819338fca4e72c100117bc8ace0567815a00ad2056a02fa01f581f5e0405020401db91f3e853a028902d984a7231b745c78c8c8eaf4fcad159c07d607d781f450edc8f9f42d93dd499338e5350f00078c0767290581dde8f07429d014499f94100117bcbf151f8b86b5d099204ca0407811740a101de60fa285b27c8506504faaa75790c6206565b361e75820022f797c103ef15f7e2132409943efd5f82816c83c2c19413ac28d66433601a400d90065643163eb285b30f079f7c0fbe5f23cda0d428416c83e8cfbb116cc0f9f42e48b5247c6c283238f13ea8459f0faf87dd68ace02e4bebf8200219410b922d491f5fa1f581f5e040502040f8b818de86384316071e01f3ebeca03b7214d43abc06564364219b019cc0678067d01ac01acc05ee42f6aa125462a05a204638877829d02e7c0ae2368902c7245ed4bfeb624071721314cd441b8824ccb51d4284100117bc84c90265017247d629d614e3c2ea481acc866c03480b3483bcc781d1acc8d674f01a19b00cdc06c8035e0cf2c623c100117bcbe5a4264013280f00078a03c6017c80f0a85c91f37a18507ce63e7407672f9f81e0e85711f48a23184a2405126ed32d0717388f9f02f74d9cc162e8afb02bf0509438c889ef431301bc56e9086d0022c036b80e18059e45b70420993d2d9d81acc86b443360337c0d900674068b01b19674414e9f38414b40a6a0ece45cfbe6e9de73e6d9b44ad5e8783a15c47cd005c91f3020798296814d414cc0ece477b2df7d11ee3e374bff3bc25de18f7654a240512129cb769824d22f797c8c3e4742f88f9090b9805351f170ef097c1c05ee42f6a830d12be066c067d01b10464012466d06d89e7c663e4202e48f8d91b1c2b380fac0faf03e8a1db90a740b9f1b448b5794bfeb6240262b3229f17043d9305edbce0b9805351f11af8b879d2b46e08008bde456702b3c0ad0056902b501f581f5e040502043e09824d22f79667ab38302f88f8380bdc85ed5061a81b80cd81c42467d036180d8804ba04b78327d156c849145178c7e835aab3d00ce03bcf03608c6f830a323282d6016b40b5c0b5f1efea2b380fac0faf07cfaf7283e8cada9c0fcc99c7ba23dd902890f7c07bce853a03b8a1dc10eea2c061c16894e55b54100517be8ad6056b83b790fa087d245cf8dd7c58b42f7d0ca2b884463d031ec0eea87e243f32be78131c2b2c6127040042ef0321d21dc1e000f180ece4783a1e154a72053a0289381f82e6014d47b8a878003c603c1d0f0aa53902890e07d705a2c0656d5049a5c6a0f3a47a4838931ed6224dc7b64f6d2080086c546c7a19b80ce40cf7067f812455662124a79dc3d54156d05e11eb02f60964b0866c032235c0824d21941129cbd8c5ec1215300c880ab64543812c40a8837e55beaa2f5d0cd8066506770343c0d18069006b70df6109f010f615f321204711206c642722337c0d803cd70c6d06505ec1219590d9086ca43360337c0d8806b806472be6824d219417aba8615087b27f7d1adc8d6f435c21ae50cd8066e066f819c019f40d4706af81a080d5c05b41eb0025397ace8cce066382ad9150edf960934865045eba12c449028ab659c4ab11824d224dc0bc2c8ee0934bd22055b2f519126e3d5442f08c96179cec8ee09348650432b2d64c0d9086ca45eba19b019be096f067d0dd4d09228a2f6823049a5ea022a1c129c86804336387e824d219417a5e065643642365d0cd80672067d01ac06fca8d071b130253917ae895e05bf049183282f4a10cd806b01bf2ad898198e2f5e0934868004a7212c5e7141a7179ce1a7a0800849a432822a9879dc3d004667019980cc8054e05ebaa14d0d8886c543632363d0cd8066e066f819c80d180d1f035e01b0064b08cff027c818d94902895f0248a211810eeb404188f049a4328219590d9086ca46cba19b019be0672067d034386ea68d0704a72d04508ea37fb1a09a4a5824d224dc153c04ba1ac98bd786b321ad10cd80cdf06b701b200d8cde960bbc2f5e50a686c446c7a19b00ce40d260697033fc144ce1f6796cf282188ea1f6435e232180cdc06c5193d05590c29a1a010d048d0743360337c0ce406c4035c0365de444100117bcb89f4567815a0080a0408165a2c6e40d4886a643360337c0d6820c345333b5d85ef2194117cc0be7031c818e818ec063c0653819500e8a0ec703ec03f5c0be0065207dd22d78185e0b9613602d8943264ef8c77ca3be91df301724783806505e432156430a6868043412341d0cd80cdf0339035f80d8806b806cb8327979108b5e0d718c6f83c101f39bd2cf1880f0407dc07dd83e780f9c333d03ecaa1410b5805ad03ed21448580c25cc15960f1d10a5ae8b20ca0bc681e35092b077f88f77434e2d70d0cd8064438473b44448fb951829a814c014cc395107bbadc9c7b342d78789e389f565a21a910d4a86a646a7219b00cdc0cdf033801b201b0e06b406c70830d0bda8a666725040045ef21030099004c90265026580f00078a03c6010100be43c344296814e014dc3383077b21df1762a3c25103cac6d03bf28a960e530ef3c637cf0c57688891f77c33c24024d2f09440f2b1b41de128f700a8809fb4258017b959e81de67798ef4a0a600a6603be23bd9779c0f0758da0aea83c2c1850560e247e087b235b91ade86b84336019b819be069c036681a080d9418531c4f81f701f760f9e193ea16b00b5a05ae031901f690fb2851216030973056583bfc4296bbf591b4092b0565c07a9479fa3ddd63483d9a0ca08538053703d991eee8656432201530199e8ab642f082a1c84dc3c381f4c389f1f6d07c16c470400440b3b72820021025dba4100117bcbb7742060132009940e5703a501e000f14078c020201e0916bc3bce77933bcd1de788d88637cec6832841de559e8b2da167c2d491d490c6f8783a81e513ec31b403c2a1449dd7c2279ddc419415ce22d070637a17b90d68acf4066f8ec590d8c94ea0934893717428b9f047a4ae75468f2b3d00cd8830e131c05b116030acb04b98113046dd236ed0dbc8d9e036801b480db206e5038701c401b5c06ea037681c301c4e0e3e06e3838dc772a3b82772308f61c87212650b9c16d60802893645efae5bc104e84ac445f8121472b60498424b217f916dc0b6f05ff264f824d224d9089a04550256212d80ef2acfb04a72151047b827ee0800bb721db7a1028713e39ea080088171c4f8eb79db4a2d780fb80fbb07cf01f39ca1ced94509487ce5d9dacb485538155814cc3b5d1ac181f701f760f9e728707ce565a21a910d4a86a646a7219b00cdc0cdf033801b201b0e06b406c70ce482f6cb2d10d4886a643360337c0d9006b40360019595cd617b6767287c007d301f390edc8b9605af0b2d10a6a06a4525a86a6820022f790ca0ba4242640132409940996072b81d281df60780078701e280f18040402f903b390f0485cc029a82d784eceb3830289018a475883b135d4922cf8751e3b16433283318305617b6394619420a9806442b3504014783a81e56368078542d88b018565825cc0413a22fc75e8113053df036e91b7686de46cf01b400da406d9038701ba80dda070c071b8eb3475a48779429c029b9d5842f7d0ac00ac60c4921b950dcc8dce46cf01b400da40df7038d038780df407795d6f218040bfc861005aba2ee859e817b617be8630027aa184409cc0c3743be2145417fe0a96028e877e477b413d509cc077c43bca2a58acdc24d917be84f403008bea50bfc89f61cad8e5bc25641005081c3a9c1d5522aec158c18924372a36780dac3a9342c9015d85f5287795d570108113ce09ae149f83bd963481df211ce08fb077b22a19d514ea7511ce08fb077b2ea4d0b243aa245432079832822ad90a3086660e2186959d383a94822682298114e0eef4783a555d20aa85445ce33a8e1d480f0783c2a18b0e3c41de559e8c9ea17be859202bb0bea56368078548982b0180b620dba46ddae8601b3c06d0037c81bf81b5c2fdb0210217f913ce09ae060f83bd90a280a56054301df1156c8a960ef30abe029c029b809e80ef643be2e9810b2405760453810811b5c86d006dd844c063681e161e0eba461d28236780de83a510467a1de509f40dbb454b01b403bf20def02800eef9d2686508328236e8119e88b603bca2a580c5a0508432b27280348c1134114c0eef454315579c4f83ed81cf40f8703ee03eec1f3c0eb7076fabecd0b98053502d6016b40b5c0b5f03ed21f650a242b2c12e60e8a90a700a6e739d04015ce3210380828057604538e76873f4ba18455d81310312486e54373236780da006d60370b9cc849b22f7d0c60113046dd236ed0dbc8d9e036801b480dc006e50387036b80dd40e27071f038dc5fb60420461ba26b80c200c1e1c7f224d9129e38cc5c7da1710246c2f7d0c6039e30898236e91b7686de46cf01b400da406f9037f036b81c6e2fdb0210230dd13ce09ae060f83d990a280a56739b0abb0c4921b950dcc8d9e036801b580e340dfe73a9040044738e5796f6488461bd6092683180bf6c08408c3744d70ccf01eccb8761eef08fe02462e578084089e704d7293f8200a2f7d0c600827445f8e6410ac018924372a1b991b9c8d9e036801b481b740df7071301c540e3406da070f01be80e220469422b03cfd73320c3743080307872a68b5742d5223f80f52859902cd0e67911ce37890923399b42e2817182dd417940ba060a217be860105ff813d509cc051507bba147470ec3d9a126c8bdf4318044c14f7c0dba46dda1b791b3c06d0036901b640de8070e037501bb41bde070c071b8e5a872de04ac5cad81ea5186e8601027aa13981eee8a96704d0651432e2caa0fc042f7d176c0455141f85f49c6cc24d90c6004561cae030dd72a6b95b047f012b1176c0a8f025aadeb011ce124609f47472126c8bdf43080307871f8e54e17be8bff03000b7785efa1845c53c3b7d728685590c29a1a010d048d0743360337c0ce406c4035c0365c0b92de96080289364328ae335171e05ce199e81f6550a085ac02d681f69388e051204c7097305658113046dd236ed0dbc8d9e036801b480dca0dd6038701c400e420dae037501bb41c4e0e3e06e3838dc0b6a390e0413ae43d08ac27800256212145f3a049645b70993d189c065c595402f18fcfce3d079fc1005126c8bdf43180103811ec05760453812590840afdb04d7030dd0c200c1e1c7d812b10978097b16af09364328a253c176c05bc532821978320c1005126c8bdf4413ae398092c842c0242813d50958860105db01154305826ee17be88f707b3229980f52b8d94300813d509cc0f77454b032386b8677e617be8630061ba26ec0c2213d619cc86754336019c01adc06c806c737a59c5cb68b8328a22bc176c182c17ed812d516f48cbf0c8309364244824381eee84ac4256822bc176c109b4c160cb687b341005126c85ac02d6816b80fb487d94e2381448131c10630898236e90dbc8d9e036901b941b8e7e920c20217a0d9c86d146cf01b480dc40dce0f091fac85af361182c10dbe10b5805ad02d702d7c6e2a388442ac8614d0bd4068043412341d0cd80cdf033901b100d700d976f4b33346ef3040043168734959a4842608bb386648bdaa5800e3086d206e738688e62323b8200224186e569e5f4fd68291d108edcde70e88644687706505ae1832790d8886c643360337c0d90065642a602ad9150ede0e0a2418926669051202220dde56fc6381d5c0f83d597046382d04f72137870908a861c2803de9497a09ce02730de3c0b1cb7fc05cf8771832822a583bf2869c433601b200cac86486f31049a432821ed16e4e0f7a454b0df550c880656436421b250d948d974336019b819be0672034e034bc1a4e0d07055b228980a88052144a7225bd91dc1bc10de48d9e036901b380dca06de6d0b37b806470df09be0c29980f68b72702980f7a8200addc05efc1f797026b81905330f679c0b814c03de4100550f828604c49380a8200adfc80f78a87c0c4901ea970000f67543021bc10de4b75046cf01b480d9c06de046ba2359083c9eda150c2db745cf81dc16f32de5e080086c84365292950cd80cdf0269033e819bc71ba0ca0adb745cf81dc1120c0c8e1b990797d6f4837e5433601b206370df621b0c06c447bb0b8f127601f795f689e9e173eda2a17be8afb02bf017f96f1e181a1c5d0d260697028985234df2d0cd806c415f3235bd0d72866e0338034bc0d28df261a4c0d2e05130522830a832790d88866c069302898a15c185464f42a586f702be6464f235bd0c64066e0fefa1b35a63c19410d88866c06b701b200d98cc720800840d466ba19b019cc0cfa3cc50cfa467fa19b00ce40d6e03640363c21ecde6a08ea1cc4192b0c9616498323b466f819b00d8c06c81a1e8c9e864381779947cde50328424d912ee12360cac9fdf4364218540c8ade2e08028bdf4573015c8a10c19b00d88a14e19f4867e5bc1219b019be05440d8e32588328233e90cfc866c066f81b200d3c63ce313804806e7f040145efa11106ee6b71e1bb807a083d0a74b03a4e732a580c2b2c12e60dda513dc8ae602b914d38200a2f7d580c2b2c12e6027bd6ebe0b17457d815f8e25c383d4a2686d2026301b798bfc1c190e128d9e036a81b381c5c0de7565d06b80363043d942941bc96e9086d2036f0235d11ac845202301cd08200a1bc11bce8d9e036a81b380e12082742bf0b178200212690d7086ba466f819c80d0406716e670400424d2335c0d00328a081b0bde467d233fd0cd8067206b70363d5fec9189120c10f651e38492943e0a181312406f04379236780da406ce036f31b58e960749c3910b40a6e2f0a97129d0a6602980f5f846ba1180e67c10010934846d0237023781d74875e529e0144808882b2c12e608da0580c09ef44f7292b0565c0e9e44cf013781d4e875043a922a18152c052e028c24a20290cd8d86cd436be42e48dbbdb75443d90c2a06b84804b358887b218541adc866c06b32d198d6a061400bdc85ed42ec0b5306dc2b33d45cf874882002126967dcb6c642368201c101c36a203a42da685094a35c4298029980d8086c24753a1d4919be067215b2219d00cf40510021e03a79113e11960934894e573886c7109720638433601650e15c10010934b69b423683ae96d4436a81b56017245a9807485425229980a60369a03a923a9d0a24ad920b92368703a4214d5b51c2e3c173e0748429a8a1290c2a8f4210be1dc0429a81730124ca84a4a428cfa9b4236278200a2f7d0ac81e124372a1b9950f82fc546cf01b400de00dde04f7210b8184e275a62fcceae461c870650edae588289026398dbc62498dac1111b3f443d90d708cdf03650172593ecb6dd171e328521ed10f6430a871414886ab0e5a0505ca469d077051870771838321c251b3c06d503672faf825aa23e876b41269364c19420934897f0260013040984098602aa82abc0ab204441b22ad968e1fc194138e8865645dfa43d82002126908da08de03a4214486ca436391d7510f646b7219b00d2a0b9f16ab04ce00ebc9f3644f7a3118133c34411d3d0400424d2d8e108dc08df03a4214480b92239105cf8b5583aae1d7a173ec6de09349850129d061408bdaa5801c5c871846cf01b480dc40dce1ae68d89d0984074819ab094f03b84172542847edc24d4cde0c29c11e52ffc12690ca08a77029e029e814f6053e039c01d541df60efe03e001f281f2c0f97024f01284194cd842172cd76e6bc805121af9a16b00b5a05ae05af0a5101f1c87c547c3ab018088825cc15960acc00f6085c905330ada85128b38804f7225fc131c07b8426f01db15134566e6bb035eb430a0a4846bc0076c5a8b226399faca4846bc0076c5a8b2263850e4148c67f5098605af8d7606bb4a92102e481db1088a0f874617b5a99ade8d75c7c3c14e94914d72922f68e2e438c2a4841b3c06d203b621b881b9c1e1205cf875152ffc17240a24338803dc214c0191c0ab6434e21a790cd80cdf06b701b195f3416080b9035a94f34218581adc8d6f435d219b00cdc0672033c01ac01acc0d7e035f019c40bdc9df112e9a47f8200212696972855802ac82a9c0aac3583425201294100c049d05330d63d46168d7f43602d3a80cdc0cdf06c381b199c7c19410bb286564fdb06b09ac222f791afc8d7f4360219b00cdc0cdf06b701a840d4cd32a6af631be0800849a5ab5a11b811be094604a381271abd4d305a634c66c6ae21ad402f7217b50bb285de0358219b1a66c35fd0d82866e033801ac40d6a840e093486505aaea2e98174e10dd558a235990d6a866c0338035780d82285118df049a45ef219416a2aa850453b829ec0a7c0738075703bf80f8207c803e503e5c093c04a1144d81db16a7aab65421c8335d0ce2b5234336019c81afc06ba031c217d50af47d7617bc87925a8b2974d19ae86714336019c81afc06ba031c217d50af41f5d03b62d48d4ba68435066ba19c50cd80672035001a901afc06ba699d351603c92ad9510de09de066ba19b00cec0d1e06bb835f808a2115f0c71098e68dd2850424d219410a7c049e1a79018e118deb5035a84219b00d480d663efb0bde46b7017d50c14115b0b0d0bde5a7e219b00d48058643050a1682fac2f791adc05f54305016190d4ab4f00337017b90d6217661afca9ef0d810bde46b321ad10cd80cdf06b711728328235f90d82866c033801b200d6ad10a17bcb48f0ca1047962070bde4328235b80d9006cc69a90bde4f2ca75440cd805f546bf277382890f1f82faa19590c5405de02f6a1554667cd118637c35781af606c85cd505f542b8015e8583c1778667c611d0d90866c035001a91a23419411adc86b843360337c0d600d6603652138824d2d138695284a402528d2c0193c86c453cf86c683282d2ad1afc866c0364237385ef2d2403284d180193cb46d1a500a1293ad8869c434ead19469f4100109348bde4328225fc098004c10261026180aaa0aaf1a45211b811be09461a46831bd198c06093fbf0d7e433601b211c9c12690ca09bd7453b829ec0a7c0738075703bf80f8207c803e503e5c0ed8b46e03c92d1d11afc86c043360337c19aead2617bc8c6f4304817d5559420d26813051268a3049a432821748174c0bd646b32359d0d6a866c0337019c01adc0d874643049a432821b110d8c866c066f835b80d9006b40360031bd68a485d205d30bd68906ae6584eb891bc0a7451e60a1a055a02ac34398336019c819f40d660683ab4a85ef217d50ae0060a160f341b0bdb04d4028c0752835a0d0702f6c2f79581019420c8c7f7e681a327a0ca0b42b46b721ae10cd80cdf06b301b100d9410dd02f6a3279198e07a60cad0f571a0921b110d8c866c066f81ad00f4c8d26126c865145d703f1d1f7e85b202b8b12183282331c32b419410cca46ca0800849a4236811b809221d223ef8249a6816327a0ca08c7e432b27ed86c342f79284e1ee2235e2f7a56d2624a1adc86ba4336019c80ce2ab320800882e020a89fb85ef21b191b1c8cdf033801b001a2e6aae13ae246f029d0144828f28b9f0bc584ce1447494f0e9c411e4176cbc8e089a12ca6794891f19d78cfa53f84bf8a5f6a8400424d211b01d2c075603ac83afc0ec407640407024fc1d6e898e19e783a79678c851102d90a0005c02852d029a0418c0e9a91d36301105546bf219b00d9005c9486f2fb36757085f02220922c3a6c2f790ebc9d510f16a476d1afc85f559d80755d0cd80c5602f6233b80d18069006ab82c9809f00b4642d2a183459a41172177e755e126c872902540bf898bbc3b7d1cac074803a483b3c1dbc2fe26335046c039483a580eac0759075f83ae91d6e874853c70e9e863fa53b99c9a186021ec8e5e079781d35942cce39428419410cac8cc7063f064c886ea35991ace86b454a486b592e18400824d2194114f6053e03aab36b834e234fd0cd80672035b20c385ef21e992e9617d60ab218534327249c83404100509329b62437121b9115cc0d9e06d381b380e10082742bf058d824f0128452581e4a0a6893da173e2e58024ca6d890b1a86e246cf01b381c5c040145efa15d015ce0827457f85fe82f72ac0c2f6ccd0cc29c100109348650455b21510398806564643832790d88866c066b81a000d0c0d5e46a1050e050f0f1e83229fdf83412341d19be0672035c0365d96ac16b91b1c2f7d0c220c1f14af0a3f524b06d88573061ad0b502c5e08028936529c845ed0fbc8e2e438c21c651b3c06d2036a836e81b9c06d4046b2235d117e046029150b9f172c012655abc91b10dc52b470f2d065645ef217780c5a0ccf464785f5824d21941152c09be19670cbf90cd80cd70348034981a5c06c8195ca2898656e8d16466f81a78156c854404a72195912dc062d142f0689034e035f8659e13c21acc8d67595886b48328a2a3c0acc8551027d01971189c607a16bc05c85d470bde45efacb9809e0899e0282217d50c4c9ed617bc84e20beb06ec06f72b5e837a21bd51b3c06d206dd01b443cba40c60afc6d0a152e77e612dec9a608a8143411af05b12aff05ae17329c8e9966b29082d68c5f93abc614e65902ada137ccb12126c8dee53ca2367808c0792213f4185b0c6d04f258c08508834021a050d04866c03370337c0d120d2f066f0349c144ccade1a4c0d2e56bf0400427927de80a42a0d204232ff58336019b819be0cd70346034981a3e0696068b329f849b219450dca072110fc84ac849b21b940dfc31730959040044cf813c13eac09e64206a1058082a31b644fda289d137c13e610be088715aa8f06822b0500831681538156c8ccf4ea9069c823a094e854b026f8c2141729941414497e7c1ae119be06ca64fb183145338b0090d7496c73641065051d5a44386332cb092429c8b8d90247d87dd22d793af41005126c8bb602562118008d0a494445381668104e842d0b533001622131896473323b553db25885efa19450bf80bfa061f030fc0c400621074381d101d8c078a03e502fb834d0b4060d6406b448f70618192610f685ef219410c740c76063b8b3f1177c0480471d040046b7235bd0d72866c0337019c019cc0cfa06af81ab80924849142da010580b82842410ef06b006b3247b825621154176c0468425aa22fc08f8209e63ea84c2190da14b4642c049a430c03c9d14dc07ba464702418170c8d5e46afa19b00cdc0cfa06b301a04092285ee44af894e830c014d41e4eb1ff590a292153bfac7da64068bbb02ef01f4538489c42033603e7d19cc08c6043b8144856582542122e0973049581eea0bda8d664336035791eac17b91acc866c06af01b200ca0a3ab032828dcc2e042ef98dfc1db93bb431f142891dd998ec225fc098004c104c30156830a690054340a19b00cdc0676035501ab0173e267718db81f451f3e9f554623018c408a00b4642f30596830c0263816f60b9f18e08c735175e24044364219b01accc71a0bdc8d6643360355c0d90267718df07d182f6a781c0bbc0bbe0e21240282868f4f82c12b07824005c183282780d0cac863105df8b4684c31cb082a6065685b31ad584cf851892958401832822e585a920c6f4316019590d90866c035001a901acc0570133c05ed8200a92f916ccc41e152c77e608028936422a8229c0958882742a8022f84bf48d39185c24d90b04319418c8a12a862d03b9a126c84a918b4076d98bf01dd41dce2fb503b822d9863042e0f0ed10401449b2253c08c005e2124a293d4234494e56dbcb400200414457d941154e62cbed58b8c115408f20bb60fec21265157e73aa62d0b17417da878482c9317182430528832f062882e48be65469c1ad4121ba31bd46ac8d2615f42ffd162d0401449b2c53d0822044a044b01d101d1e0e7b44c70c54916cc046846dd21b791b3c06d207170383c497c917b17078e5f97da8e7e82d52180092bc1005126cb1324209011c008e208e6076301d980eb8898e049721b891b8c86e446cf01b401b4e0e2e071381c200e38313745b3313697da8ebb82b8892f916ee917b43c909364328ac4150baa05d607dba26385f6a0fbf588e015c45e4688f703db21725743c2cd917fc18a20a221580422b036ed3a5c2cde0a5a053a029c829bc0f3087b643df287c50c442ff202b8884d07a34100545be1b430b1b040148e9845ed11ac8719445fa0468847841e8da1c2dec61fcc406121e0486506105c911a7061703d4c1005126c8bdf586722b5815ae056c07c302078601c098e058b21c191c1c8e0f4384236780da006d206d381b940e1c0db6036f01b900958b012049b212610932905a4243012f012f60512028883dd908d085a903ca21ea108b487d2452f06171152c059205dda1b684c70c0506062859216888c048612c309718622c03c7c7c1005126c8bdf42b88b960497c8b1652ff818402a929ad4030082ff8613230a04371237191b8e8d9e036801b480d9c06e506eb01c280e1806de0413a12b120fe8591042b810b415740b364e87897e8200a126135ea842d06cfa16050da01c12114e08f62077300f0fcd0651583f21969844410050ae22e58058b215f835ea882746e3223d80da00e2716ef05c9172708d3835a80f364637a17b50a24062905dd260e983d21724469c185c1e9d303c172d2614017be8571172c08c39162c8afb02bf05525604e8bff02b282ae8157e30684453b03b8200a1269126c86514413aa0c10d9c8d9f4368a3699096c046006cf01b400da40da704a7236e80dc40e26072381c800e4c072203890151008d08498424ca92540b6a044d04bd8121811ce065c42dca3258175e066a4259218a40d0a929d18df253c5f690bdf572c023d8461c8b16424ca97fc15f6103a4300954997da81724469c185c0f550401436701c38cbd423d80ae821e416ef040145efa4c1020c60827447b015d009328b1643712371915f60d9e0368017f90e200e2705ff816d45bbc2d980b64c0460a5ab8065f6a07de572b1e0785b3016c80fa09de60fa508a7129488d783832383d1b3c06d2036701b940dbcbeca16cc0ae604538b94046bc24d90e0c870846cf0369c0dca06e40e1704ac82002103526c421da17bcafd5427107f7d0beaafe102a608c3435c41001082808f60453815d8081a842044cf1f5697ec2e6d85ef219410bea9fdf53b00d6e83680e3685efa18040c00108210be2848478b08a6506327a104cf84f08200a16c96fe416c96af422fc234460750de086f246f3236780da40da7037281b780dc841720dca8dce4e93836780da406ec037801c180da2071804f7a27b90b18a6a40573815d04ddc17251b1c14496ab417296a6424d911aea52538df0e2e06f38100517be89ee527c09ef903c014d5062424d90ca28ab70547815200958865c45e3066a8fea049685cf8fbb8200a2dbc0aec2e8f092d0401449b2bdb85eb4844a044b811301cfc873157430be2d10be284804430e5f97bb214405094ae87029801cd10e6c8546047b813500a008def437c21b400da40dc60378837e8125e84f54527851c872faba8c1cf6857104c70144416ccbcb2131c4056080289364238011c408e40e9f57430bd74125e8dc6436801bf05ec02e4e0e9d2e8707532151918e4217c509008860e9d2f48179da3d191f7eae8617a8a217c509008860f31098e0288811585d0e2ec403db23f1d11ee05b13fad2f3e17430bd105c9c3c9a131c2e8703d8a23dc09329dc25a1f085f1424022187934100517beaf1e456b015b00fa08f3e5790a1440110c098e022b0bcb10b622e8e0fa508d746dda1b400e18059c459ba1888175e1c9d0c71049953b885ba83ca2ba8c50883e7a08028bdf5779a265c099804cd03c701e110ef0aef61743024d9131c0511022b0bbf509ea86f04378a1bc91bcc8d9e036801b481b4e06e506f781b780dc81d194280212610978864a1ddcaea3117423c190a621fd8447b8ef7842f8a120110c3bba5d0e2eee442f8a1205c9a8f165d5e853a0289026385dc407a0479ba23dc0932aec406e3aac5c3d0c10055d9c07e007b3a23dc0a8c04d4024caa1290a6006e246e321ef11b3c06d0082081b380de80def027d1483822b0bb0d11ee284a429803d7d5d8807b442d88ba8941ecb524e85c1005126c84994371237191b8e8d9e036801b480d9c06e506d701ba80dbc27800467a12b1117c0827426aa7a697270ba181e3c87965750abaa15cac77c6131c0511022b0b968433e8686597aad9608c07f3a08028936478f21e591e5c85b104c7014442062a8000831836ed0dbc86d0036901ba81b8e27804be30485104f0650572b0b5240bda86384637a19950fb42999425414b5425419e10cf2867a4336019c00ce406c8035a81b093b4433b919de866c0337035981afc06c94ed104004463a11950844117a1afc86c14336019c1188c217c5090920e0cca31be17bc8c6f4e150a1144700317a17bc98440ca10401449b2235d20c60dba4413a367811de7922508a31be5c1e278e1e3d07084dafae4c86b321ad50cd80670036401b04e1541b7920d22c5a0a68a12a0b908d0e47d2126608028bdf56d68b4885be62e23456702b5815ae0e7603ac81e000f8207d403ec01e510fa0858c450f02d980e0c8e0f46cf01b480dca06de0c490235d08aa251303e9216b40f509a7503170781d30a69c8e434127f74c18c93b00e7c07e107cf83c1c0f2c87c5075d03ef8143c2e081708a16b00b5a2e00568ea13184a26b57a5c1c0618029a2e0184bf8130830a68770533b873943ef414b4158c2e0017012614d3a7661423a7605c95095040142d6016b45a3aad5e516f81c191c1ea51346cf01b495f5433780d70b47a080289364328a11b008e00471047301ca01d2e0eae03ad01d800eca074e475da28780ae224be4383238390e108d9e03680369c0e420e2703720936516ee85da031f019710cc42dc8429682b18125c074956e5018600b98327e0ca09c430d8904004ea22130814ce061802e60327d0d888d8e46c7a19b00ce00672066b8345c19fe1b204dad09d702890b6b45b4a840145efa265c09980784568e04f68200a24d908940896073f22d98497c906a08d30401449b2b4885ade841202380239808200ebb42b8892f90e0c8e0e438421c251b3c06d006d381b540ddc0e2e0713838f80dc80de7126ca2ddd0bb4063e16c2875110b98b5fe17be8a6e029c019050bec0c0756310bdf44f7a27b93a888c07026f014d40bfc89ce03a8a1d51191c0a9604830b3f124e614920802ad43039f01f841f3e0f0703e801f141d740fbe16aa01f790b642d5e43832383d57dc944e08028bdf42c7216350ae80ae7057d815f8a10c14e8131c99de0b5a2d51428687aa8e728614c0b922d4b431707aa829aa84a96a3831bd0d8298263a1b10f6430a8910d177e7f7e16cc24ec525f292c8159c0e7603ac81e000f8207d403ec03cf90e0c8e0f4287036780da406e5036f0624811aca453423001f490f5085ad031702eec0b921ade12218781d21ec723a17be8bfb03b3093b03f1460c5684493b03ef476f925f417300c2a05ed42ef1fdf85ef235990cd80d6e118fa18202fac1945196c9eae126c8651453f015000f3aa31c0f6308bf284b1b2050912d0202eca17b50d62866e1acf204d363927ab0ca3042208bb05fe432e2317d0ef414d4327419410d008d074336019c81afc0d9759db065046b321ad50cd80670036401b04599c195a508e16d6080286ce036c9f578200210300808080f16620b36d668c14b414dc053803be23bd93cb48a873cbd0650432b214d4118c0c2f03c1221dc58e4862d0ef3054e0a130650432b21de50a1a062d18df0dee46f7a36780da006ce071701bc448ce93f20ca08614032b214d4190e327a1aee0d7e23650650466ba33790cd80cdf06b301b291d6417b9456c17b608008bde4567815a0583c14d456a62be315fc8b08c595207ce58152ca644c781e0560e4b2810c280c6f428681de41e9eb07208008bde5639a2b38159e056802b4839dc0eb407c207d381f581f5e2c750793a144808882c2e03e8ab0391acc8d67435a219b00cdc0cdf0340035580cfc092642492b1fc48b81eea09348a6e02400253912be0475025701ec90b2c25d11f3f0a1e030c0c6f9607210011acc8d67435a219b00cdc0cdf03400353c1aae06a106ab0361c0cfc092642492b0710e5a0e9703bf01e001e1e078a03c6010105852851202220b1180f0a8b1f024d291700900077c44a7229b808ea095f025702b7c1dec859615d50f07824d2917009000bbb03be2253914dc287c023a862481deca860437921b480dbc2c31058f03c1d0b4a8b66045b08d68e3c231f8190e78ee17761bf850f28b4682a70ab6867d1c27820022f79099004c903bb228784efc1a251a2c8d1743360337c0ce0068056e5231b424001208581c8400424d235990d68866c066f8335c0d00067e0cf8040d91a4a19b019f41c274ee507821600231b82faa321832b41c654a8486d5036a246795f2aafdd221c2f7957f8244308d7abe682ef02df839d6af9a0d889ef856e10a1e15f2a6b881adc86b843360337c19f40682509304c606cf01b4845be06ce036f0209d08a4235e21ec327a143c18315091040055e3a1a010d04866c066f833e80d4006a406b309b4419bc092642492ae780bdc85ed55e6091d4161c8586441b810a0206c100108082bbf02c2272242b84100156ec2b9e15d1a10105762ab1555df216f918dc19410b08abb91424aac406b3433ed0cfc866e066f81a840d6805ee42ec057082f6a7f711acc866c036401b30185eaea60a2497460b0c8c6f42aa0194116fe0ccf0cad2b9a123a817b5161cab8f0b0d040045ef22b3c0ad0161248ea0b0e42c3231bd0c6a850e15c7817b950928b2710a38cfb8200235991ace86b44336019b819be0cd70350819f8124ca56c041b857083282161956fa866502d0ab7b8fee22dfc64f431791af6866c067d03599424c1a991a9c8cdf033801ad019fcad2a0d8c8d8f466f819c80d680cff5695057156550dce4e93a1b480e3045ee41a4ad5647322860543e01bc121ee9166144c1486408a84560230013e85060981e454789e8d0c4c26ea16bc061950910d7e436021b050cd80cdf033801a000cfc06b5142485ed830c8834937ec2f7d0ae20b9f047b812650dc48dc64372236780da00da70367038b80df80708038e074dd162ca1e40308055250c0228fe082c23ba4a78053804f729a904f7c1b394a801b4608028bdf4563029b822608dba436f236780da406ce03770383c162e857e057d8209d0bfc84d804eb04f68ee09130823a9e5f8c11849a85ef23e98392c43760cc817020cd806c847570bde4328217d50d708cdf03650935432b430bc3e741dd9088891fa172e91d6093485d80fefa17844a7412690ca084a6029e029e814f6053e073701ce00eaa0efb03e003e58093c04a103d82299855562ae74617818601f0e87924222292c88da0aac55500076c555c0263855bc0f874443aac285ef22e58559420d2137ea337c0d800c6f5566219b01adc05f5430481828193c858646c7219c06a741a240d489bee17bc8cd74338a19b00ce40d7e036201ae8a54c1e9917bc974b02faa35b90cd80d7e0637a18b855643e3a0b5a0b5e07c723e1d110e098e05cfa67783c92a4b155588b5e02220f879490a46f85efa185055102a6f426f01844236829f9149081db15520079243d32aa4922f68e2e438c21c651b3c06d2036a81b881b9c06d40f0928829438a25fd52bc18c013ae098e0aef818750e348d9e037715ba85af0a5101f0e8792450f0aa000ed8888754ef04c202e6075b10d38869e43360337c19ae1b204db3098e0884236e90dbc8d9e036901b380dcaa8ce17bca9e3455b82aec0aa2055003d32143453f2292103b62a9581f0e8b96152baa91c2e9605f54a2821ae9137e067208b7a19c50694a5483c9416085492079248bda38b90e30871946cf01b480daa06e206e701b514414a91c123ea90e130c1d6c54242810834e4a9050b92a856545c8d9e06db81b940df206fe071f8145054640a5644878a86d0dbc86d206e3a88285efa307c30288b9e0c950bdf46dd01b88510495880373237390da006d2036e037f80e4006fa028a0a86d084217aa052b2307c32541005104e94b80467a235d0b64118a126c8651436721b451b4c9e1906cf01b481b4e0dee0713037380dea07220389012b109f4065c42da8a7f04d4c863e05cf811e4176e2dda133c099f13d1879c842f8a7c952c00792542421308110e1db25242076c5237a9eb83360337c1adc06a623670bdf4318091690d9c8d9e038d018750bec187a17be863014bd01e49143c29d2442f8a1210984076c444389169530886ce42fb036780e34187617bea9a742c10a7083ad8a848434e219b019ae1b2003b62263853728b9f060f85f30bfcc2f7d12fe04c204c301db153728c1f14d622e3cc0a479051b3c06e214d70a2090dcc8dce436801b481bfc06fa3c7f0d9f4f228da685ef21908193c86c44ac206c68200a24d917be863007c3aa4840ed8a97e44bf8a6110bec06010300018750e348e36438e236780da00da7036701b940df206fe06d701b900a281555429421218121e049402562209d08a4108217be8630030f255250e348c1f3d291d6c542421a713efe834a13ae297208da0a4fc52bc897f0f090a26c3b64217c52c00f8745cb091bd0984246746cfa36990da00da706ff037d80a28052942942190811fc918222f6941f3c7d11b4149f8a54922f68e2e438ca36780daa06e2036a0a208512e1db21f0e947945cb026183ad8869c434ea1a791a7c866c03370337c0ce00d6e464705ac02d702d780f8aa5391f0f0bdf431801b950dcc8dce46cf01b400da406f0038d037f80df40718027aa145022f606010294a307c61bca1f051420f8745af0a3fd09bc04e603d3214345240076c4261289b8f09051e5130c291b143887b08200a24d947322860437821bc51b3c06d0036701ba80df808275436a19b01acc0b9606178a26c0bdc876c45d78975108f4049651d52121851be84b4095909ee437821bc51bcc8d9e03680369c0d9c06fe039081ba80df806e40c49051e5130c0a1f1463224d9185e289b03b62975151a228e14547012b1090c0528451b0496946f823dc24b41005126c849402430243c0958882744d7028fd0b6c04b54226822b8115e561a126c8651455b815440aa0065c4256211e0092c8a4e063f851e83d82a2b80ed8a5d445c782998185e1d6c434e21a751a7c8d3f4336019b80ce00672066b81ac40cf206c1035b0974c0c70a3370bdd0b97021c014c83ad8869c434f234f90cd80cdf03380335c0cfc06794b8b289603b6213083124289408da0a25d0a6a10f64c1b1d6c829a94b68f090a2350b5a05ae05af83e390f8aa5cc143909ee88da0a2190d9c8d9e0378027b950c0a1fe51028de646d381b90173e975213dc9ab803d82a1a9130ca1ca08028bdf4372a37391b3c06d2037801b440e3024a813df04de3903286d433601a7014cc75b217bc8d6e0a3f920885ef229983ad8869c469f219b00ce00d6e0360843d890642f7d13de89ee4d5c226bc139c50821adc916f433602bd80d48161a0934895e0a8b0535193d0535193f233617bd234e0637a6b500bda865042ef23588d6f232b9232849a82e4a78b86d38712887b86e98c6d86508200a2f7d15ac0ad7141f0f3e847d182c941a07d082d88a00022609063036f27e640da40f5f46e3a5d482888221d28fc18b0637c136821041005205224da08028bdf53fda15f815f628144263062494a2606e546e72373d1b3c06d206d3836e81bdc06d1037b0209d114c057402c726f6917dc0601392b0401449b218c04f68280002562115011ae8dba46dda36780da006ce06d70209d0ae8047c1106a108109b418720dcaa7be46cf022981b74235e08028bdf431809f79098c1892528981b950dcc8dce46e7a2c590b1a8d9e036801b481b4e0ae702ba01c681c3c06d1070b01871104e85fa060f022fc0b2016aa4f6827d7058b2383d4a2686d2022a13ff8200a24d917be86300573815d04f7c04ac422a0235d1b7486de46cf01b480d9c070a03870383c104e858d445f81871183c05aa42fd05908200a1b951b9c8d9e0369036e80da208d6445f8827830285fe849b21c691c6e8d9e036901b940dbc04ac422a08d7865ba4df84f3213c909a25b2e0b981dc20aec1082123e22e845bb0511022a05008344a34590cd80cdf06b701b200d80611e17be8651471701c840bfc86490cb90dee46f7a36780da006e506dda4e182b8a1da824d292383284100117bca7834264013241df60f0e13b784f193bf89df50a689df208b287e221ba853435c505344ecd0bde4eb621a710d3c8d3e43360337c0ce00d6e355b0c5618df1cc40bdb0dc643680e278344a34590cd80cdf036401ad00d80249018df234e18df06504d71017b90bdaa0cd524fa19b00cca442a17bc865045f302f9c0c72063a063b018f0194e0654074703b1c0eca078d03e601f600fd40fd702f8019484d8089d7139f09d0c0a68064d42e4a6f8824d224dc0b920534138a064d842f817244e7485344db50534139b89b143ba49bac4de2049a4326a1b110d8a86c64336019b819be0cd7034001a580d6820d204a7217b91f748baf025881760131c07e14fc7815c416cc049946e321b910da00da7071381c200e3821e416f50400424d21b110d8a86c646c7219b00cdc0cdf03380335c1af6069a034f01ad00d800d1702f6a31bd13cc84f2425d01780fc1c34580d4c09e642792836c200412690d8886c643360337c0d0026ce129d064d4362219b019ae20d205cf8fba8200214e414de1f744326a3dbd1efe8aa6036224eb50cd804ec04170335c1a5c040d44230a479326064d8200219f81a2c092642492279909e488363eb3049a467d03598d5d412690d3c06b40360017b918de86384258880fc55b46c8119ae866c0362064c85dd097e83cd297480ee8853a1235017244ca226765352a15903c2486e546e72749c1b3c06d203d221bc00da2071804f7a27b9133c26a407b7a2a1814cc4eb64d441932080294d517bf0400424d224d90d8886c54363236390cd8066e066f819c019ae0680035081ad00d800d4e02f7217b518de8bba031482ef8129c84ad02ec01f854c20267d45cf83ee9160e9df1057782bd80fca85124c3705121280898381f7487e542d08b0782d91ad584c7099340c98849a436221b150d8c8d8e4336019b819be06700340034b81af60d1f035081af00d6806c006a70427d0bdc85ed4637a18e1095a05d80258012c4177407e14623a14484bd20fba45cfa5019326a6498be8044c10b6284be0c9886c6466f81ad0d8ec100109348936432621b110d8a86c646c7219b00cdc0cdf03380335c0d000d2e06bd8347c0d4206bc035a01b001a9c109f42f7217b518de8638425681760096004b105dd018a4188e87e152f6a97fc1f74851204c709840160e8aef02d0810900fca840d4898216c408280dba46cf01b940e1c21a84256212f85abc1001105e15c2126c913042d8836e90dbc906306cf01b480dca070e06e3812b109309af5025e0b578200a24d922f68b9f071721c610e328d9e036901b540dc40dce036a0784809588498424ca1214b07c1448131c25e9129e0fba8200224d90b0c8b0e4fc8815c10fca8c5e420a01070226085be04fda36e90a0c0a0e06cf014940dca21a84a300f7f8fe2840191860400829aa5c685efa95084b98181d518809ee837821bc91b3c06d2037281b78e5fc967d2e1411954912920a084815f20800849a42e6019353ebe86c443632363d0cd80cdf03390335c0d00068c0348035ec0d3c06c0067f8427d18de8638425d0178012de04b9062f22ad909248491420b01035108e0508427e04f88289095b81f7485ca022209639158c18924372a37391b3c06d2037801b440e30117b127e255e824d2327d3ebe86c44362a1b191776066c03370337c0fca8d7b034b01a780d6806c002d9017b918de895f02588176018bc851a055b21f85152c0f6f52a1094e41efe85364aa90b9712b40c9f820021249161c84283d350400436221b191b1e866c066f819c819ae06b4067f9f6784f7292b00f4887ae426f03dfd0a8809060523a2a592a1c40c546d00dba436f21eb90f488d9e0369015100d9c06f21256027b91efe84de048302a58a85c542455b438b90e308d9e0369036e81b9c72fe16cc94e60bb42dea198c327a080285120222045ed1c5c8718438ca36780da406d506dd037380da81892046ba41fd28bc36e930e68d9e038505918200a144411ae88d64453022f8413c2d98162c87064707a36780da406e5036f1cc684538827822b056010ac0140249e824da08008bde4264026580808080f03bb214e01dec84750543814610d2c866e0673833ec1ace92da497c857105b306cbd114e420608028bdf4c0ea27b909ac04d529a7061809e108a73eb107064707a36780da406e5036f012b13124880a497c8b6603832383d1b3c06d2037281b78312408d744539b2f8c49204583362197832c02f7d0bf80bfa03a203b1921c41005126c847004732317824d21941499605ed42f728cad199c04b1087b260d855b419411acc86b4435aa19b019be067006b701b180d8210f6064f23318637c2d98dd741c190e128d9e036a81b381c5c0de749590877384f066c066f81ad1061c2d980ae2045602c72420536261c1a08028bdf42890607513dc89ce02731c4b836421b290cd80cdf034a8349ce4f419410cac86c84365219b019be06b80c188865cfefc369c6fdc1890e88424d90dca0dd604bf04ac832826bac2f6c12c435e270923c92249a0e908a673fa70400424922499084a8c4a177c74fa110e1c470ed10b5f08c9049a42f41c258fc605d9861787828493291e8249417645ebc1001313804800206a11d084dc19413cd086b85221a337c0d948eae110c1db21f4c0fb6486ea60bcf34477a43ba41dd9110c3b3a3cc210060ce0345e09249c2704b7894e864702418193c849246c7a19c867fc1728120c8c6e3ccc100608028936424c2126508f4047836290401449b22f7d15ac0ad7039e03ad81f3c87d043ca216310a240b660840a1c1908aa592e1adc86b843360337c1acc068239490bde43031c3782e021709085015f2437c1f820800849a45ef28f0d0c2a240442600130409840986055789044129c86804340a1a090cd8066e066f819d81a3c067c06af81ae0482c05f542b4015a808101cc402e0a8df9191c121208008bde42640132808084d2a0800849a432822058102e046e046f843d91ade866e06af88f4c46e6170a0ca0a3e747590ace073b81d680f0207c207d383ebc0f9c8f2743e8a3e7d0a740b9f02b888c390e0c8e0e46cf01b400dca07100713878480b6a05ba447b011e4dc2419411acc866c06af08f7d4756065051b9a37e91eba8dc83bcc31f8327434791a3e866c03370359d1a4c194135bc8eb20b808c87384923ab0ca10544044f09fb82002126917bc8816040b811b408dc05f54248a72086b7411103e74711c110e1e560ca0a3b611bd019590bbc0c8702f6a359d0d68866e066f8361c0d8c45020800849a432822058102e046e046f86b784726855902f6a177832b424d9092c848611cf236780d9c06e50d5c212b10de28a8e0e7404b5849b21ba40de0182c08141ab8837121b911b3c0da7036703798d5c419410cac85de0643832790b849dfc0d890bde436421b250d94866c03370337c1afc0d5f035c031bd0bea860903050b86820022f790ad0056a0b81065042ac8614d0d00866c036203279190e195a0ca08d66433601b200d98065642ef0321c0c5a054e199f1d270e9606248818c2e7c3b442e7c72b48d711afc86c14e4ea19b00ce005d8462306504637a8c090c540656436421b290cd80cdf06c301b100d70450e081aa347129d0d7e4360a19b00ce006b502f6a1778e1241001120e097644270b87919a017b51acc86b4435aa19b019be067006b701a980d82115d18df231508cb060a030485c085ef2177840861ca602c3231bd0c148c0a08ac098e3fb10bde5061a19b01afc06c40637a32790c128c0a1b0e06c60360914485bf0c9e832821b2031e4716609a8147209249fdc467d21778e1c416e90ae23aee093484b002ca05d9820c040d835a9b5c84d7827382ff415c50204337d0d7c10d4e18c2f790ca086384637a8c090c54060a032b27ed8faec2f790ca085f54fefa35b90cca71e609f4140217be84450ea221b891b8c86e446cf01b401b4e0e2e0713837980e100b7744f7a27b90b188c07061385fe84eba200829a029980e9c8ea64222813503a889dc20a39057e045f906c8200a2f7d132e04cd03a603bf80f02078443c403c580bf2098e11642186430628f06435c22e7c19be22404341185385ef21941457a98534e4721a091a0e8cdf033901ae01b2e611244848b3e115aa2e3c173e0f06504e1cb382ec1cc4915083c194488840045ef235f90d80866c066f8335c1adc0d1603530834809e485f544e301834081a8ade20a3058211242113409348bde42888221c0b640454113508a140c708d7e46bfa19b00cdc0680034601a401a9e0d6e06ab013e0163e0b2f42ec0253944a617d617bca263436421b250d948d964336019b819be0670034481a800d540d7e034881ae00d1c06a90637a17d509f00b1f060b018a844a61f7a0e211c3d849b237b91bde8d9e036801b941b76880e0ca086514311014050cac8abe02a4019880cb887214723236780daa0dba037101ba082e424d9096c04ac4372a36781b7408d6445b01de918ae054d142d063002888221c0b64889e18de985b0ef507864c1722018318018500c320c2e0c18a3c191adc86b843360337c0d3806aa06b301a080d50098e02888221c44028b3e02d902c7c441a856e110f8235d1b7686d006f781c740a00986442a40c4f824d224d9089a04540597216590c4405d80fefa2539096c0a9e025622ad90dca854206cf037b8280c24d90b1c908143832383d08a80d9e036901b940dbc04ac423008d68eb0878682c9082d80c3005c942f10499424c211e48ee4154832e42a3c08f2879a0ca086564623a1b210cd835de0c708d7e4360a19b00ce00d3e0e5321530156ca1b645439b1c85db04b58a880d5785efa18c0162c858e430802ffc30e419450e4207253a7b11e03c25088705efa18c00a22098e022b02d982b008dba46dda1b791b3c06d0036901b380dca0def06e38383c1c6e1afb458b21639157c06101075061c857d016c058b42f7d0ca28c3e061f818800c420bee02fd1c3c824d21b0539fa8670069f01ad443522ada0934869e035901ad0156c9fb70bd904b10bd90401449b21b380dca0dd60413a7e7c25643d9911ee12660dc48dc746cf01b480dca06de0467a22d8e8142f790d120d7e027923058637c2a3c25642f7d12fe0511022b0221c16cc158046dd236ed0dbc8d9e036801b480d9c06e50717037bc1b8e0e0f02c722c593f408610055f083a82ff412690ca0a17142e902e9840f02f5a0c202c5a0800a0e810a2a1d680f0207c00202810200f9ca07944bf81300098209860802a19b00a220456044382d982b008ce60344835f81b748dbb436f221d80c708d9e036801b4813cc8622036701b941bde0dc70707826783f408abe0a09066e035e0c47832828454426a84c10e472614d0d008d074336019c80d600d6606cb817640cac866517ad2071425b051104c70115816cc158042cf274b86ddc12690ca08d6e0364019594232a0cc02f6a359d0d6a86b64337019c00ce406b10360834fc0bb28c6f42589af185ef2727418de862a0beb049a4328214f014f40eae077f01f28093c0f8742b888408156c869d469fa19b80ce406b1035b017642f742f7d12fe0511022b0221c16cc158046dd236ed0dbc8d9e036801b480d9c06e506f78371c1c1e1afb42c722c59157c06100aa4a18980c0214124182207102002335c1adc20d2106ba1b0119be0d1603530752909e48b0e42c3210a4083810360c708c6f5068a337c1af4311e3efc100217bc8d16035101a9904541b2009348650432b26c710cca0cce025885178637c81c40bdaa06e3849040045ef22b3c0ad00b074352a1a990cdc0cdf035e01b00fb04100117bc8b8f05cf8186041468acf02b401f001f4c07ce4583a1a910d4c866c066f81a000d68185340d1049a4328282690ba40ba607db22f5935c4886f40cf0400503da1300098220855038219b019ae0d6e104686184081a886f236706a648ad8337cfd7417d5182c060a0fbd015c0583c19411f0e109b4e4721a011a0e866c033901b101b2e6b9240ec0f8710342359d3ec81ad640d22072443786b890344819d034419b01aee0d7e3ec1065043328331c18de9838193d1f663ad920630bdb040046b326b890cd8813a0bbc812e08028bdf46dd236ed1b3c06d0036701bd01c5c0def0413a13e80bfc8458026d01898c3242f7d0ca28c7a063d8b77843397ab82eca19b035847298384886384336035dc623c535c413c16c408ac11aa38701a920cd80cd7362f05b00b1d040045ef21941406c84c8078b827990cac9fb60d130bde4328280ac09e48689468ba19b00ce006c806c707f6832b4100109348bde432823058141e200904f321a250d14866c033701a001a1e068c06a78355c1af606c8068f81af018bc865650068427d152e04ba025c0139508527f92093485d8025807ed0623c100109348bde432827f7d0c740c760ff807fcc3fe8094e42ec07da10cd80cd70206a1340188e86bc433701b14326c7f8034042a5c09ca9fe01a1f0400424d210a4084c1fe2425d07da10cd80d4f06ab835ec18bc8b4745930b1e8ef4234d90cd87da217bc98570ca10cdf0d7104924f3185ed831d031d8326c2d98110e0499446ba77046e3c10010934846d0237012403a44100520c608d646dd21b791b3c06d203728371c093095e50487882784438eb7820022f791afc86c043360337c1adc0d1602faa13204f3412c42ecc19b03644221c3e74279913f68d16427ca337c141c06c018df0a97148d0401449b21265093088f6023c82438091040a609328498447b011e4d8a415c4d7dc121408c225fa08008b864523a10a42be424d91b7486de46cf01b480dca0dc70d6004ac8637a16842c34239c11ee051a1edf04004232a781008c885940206a22dc18bc31ba137e103618bc8ab644df9f6985e3097e83360cd784339d468fad0b0e8200220b84d34100109e4882e09e104004206a269cfab414e40c9a8f6f436221b190cd80cdf034001a78213e8a87156d1dfb081b06c40c9b1462384f069d469f219b80ce006bc03608311c31c417303a06193a0d480d660583a2c9c2f74213c206c2458413c2178413c6088200478b512fe04c0026081308130c05550557815643e68063846bf219b00d001f4543a29d71820027d010812040a07439ef78f9e21d281df60f0e30a704004f9b21d600f800405020410058f7da1f28f7bc7cc11df607c007cb1e99820022f793e26840c0264013281cae074a078703c5c080818534340219b00cec0d1e035001aa81acc0d7e027f031b908a0062c0e2102cbd0b3085a00f490bd6820027c110e74075807d303eb8080a04080802a19b00d540d7e0eb8231b90c58710a3e028e8703a29ef78f7da3b1c213e86804336035f8f11c7bdd0ec40fce3d13066c0d011ef243a301d901f2e07e93d130400424d219413d2684a6053b829ec0a7c0e6e039c01d541d5c0efe03e081f200ed89e99031c256382fce0d7e46bfa1b010cd8066e066f835b80d2c0d56068b01a980d8c1ec6429d029bc0a72079243dc21ec13d7e16d4426882799082c14623d888b9f3d810f874f5f81e49110c7aa63d447aca08008bde4ea527ae0081a88670d3b04f28200221bc15bc04190587217a42cc42f793d5c858209ca181487c3a2e58193c9ea803c921448a3cc2f790bea8c1703060161910ce55ca0800885f044383e1d172c05864587215e415bc103621ec8d6e4336035f823c631ba1b3c79060b927a46160c2b7e3d16849a432821748174c1d8b17ad1e290f4081269129c86804683a19b00ce40d7e06cb9c5b82002201c3ce885e60f08843d80c709d5746bf218b00cd806cc06438ccf8f33a30bc21ec8d6e4ebf0762c0cd80bd64350035f818dc85a038a51d2f17bd182e3cc9087f043d082785dd8bd68c12067e843b89268220021ec413c2418248c11d428c410050882043e104f0a5f3ca7065046ab81b200cac862c05df85a582002126917bc84c904cb03bec1e1c094e454b823fc290c11d0206c1b9425642a5c11fe291a0da00da706ff037d8f1fc1be40dfc05140a5304014221021f8413c12690b980535032721b110d8c866c066f81a000d6805ed42f7217800bb0253a093486504ef721748f1447844f0fc78853c0e86b5433801b0418dc862e0f5d1e0a0f019e078200212690812088f0224843d8f02c1b390da28d9e036901b881b9c15884d7b89368328235b90d70866c066f835f80d94716a1df607c00ec582eec0b9217b63bee18e2089c11963bba1942177605c802bc077c50b808d6643360d5e8268013442a2c14b8150c2ada1afc9d574336018b0177e0d570b4b05c8366104ac436806e68ef2a2e58185e05ee4c1386388443079a8270826fc54fc60b8eb0c19413bb88e5703a503bec1e1c0f170eb0a76106b3475d53b7677620a7406181e4f0bde4328277310c740c763ba31dbc0933099f3a7f1c36435a2337c0d8c05c90c9d1d8c43e003e983ae086aa46ab219b00cdc0d670e9685ec8d7286fc836906de83a4211143a6c1c250daa379e36841b8a08009da444030201c080a1d8c45ef2194118ec0c77065381950192e05ee4e4e835991ace8c6e4336019b81abc0d560ec71d6885ef219413afe866e0350835583aca1d700ec6231d818ee0ca7032a03b1c15be05954e2fa19b01abc0c970e4e831b90b400b3f0b811c3645ef235990d6a866c0338035b80d8275de0cd806b54364019c00d82716a1ace70da17bc86aa46ab219b00cdc0d6e06bf817d518ac31ba0c7086c1433801ad4e1b43b1c84fc100117bc8acf02b48595824d219410a780a7a156d040042caa1068597c10010934888e02248b2f82e49d3a8378a1b4037e419410d008d074336019c81afc0d97385306504ea88195923b6958f0d91066c0d99065046b721ae10cd80cdf06bf01b28e14c100113cc84f04423821bc206c11e424cc1005126c84700238824bc3a4c2a1827f417282f6c19a832e41110783418603cb417b5177e71e23a58560208028bdf4829816390b1a85fe457302bfc413c18582fac1b4038642efce1241b793a309c6b43690273cd6b42f7d0dca8dce4e5f236780da406f0038c027bd13dc84d622fb0bdf43130180428141158e2442f7d1b7486de46cf01b481c5c06f20e7f05fe82ed066185d782ee82f6417b5177e729a385486c846cba19b00ce40d6606838614cd98460942f6c730839949ce702e49cf6826b09ef86bfa1b050cdc0670035881ad40bb217b239d805ed45df873ac394c1c24487b019b01aee1cd323651cd339b718560ca104b546e321b403754156830a6868043412341d0cd80cdf0339035f80d700d97087b1c2a86b321ad50cd80670036081ea50a1a1c3518df062e0f53062d02a70a168e660936849b2115808a80fbf03e304ac87e383e3c0fbc87da4c49158085b308d7824d26d9032841f651f6e07c40c4911308200a1b951b9c8d9e036901bc00da271320f840fa703e8a44c07cfc17b90bda85de395104c0026081308200a866c067301a9008741612388484c0363b06504e218d7e8c2985ed862f219590d7c866e0d93041508a10a270a310d7e4360a19b00ce00680035a8614c2f74497c6b3424d90ca285b2046ba15800a00854109f5055a0c29a71e8637c17b50bdc85de388505ac02d7011a511ac845603e3189283360cfa824d219410a780a7b029f01278294c54ae2b1e1a022a2017b6388a05ed42f721780e2142f7930a68682466f81ae02fac115025641245124c8846081b040146dd21b791b3c06d2036701bc8e2642f7d284a05fe44f7a4aa8717435981afc05ec42d00c6e8328270a0637419410d1806900364013e00cac862d0a130adf0b2b04441f3d10f642e6035b92a2017ba30c4209e104e84d80bfd04440eb91892119f044404430edf8328235990cd8708e0934865042ec1b2484a7270e834142b7c2cb41f7116cc708a19be06b821ed066c38490c0e199f0bbb0bd90d4f06ab835b8163c70be086210360cdc1ab2385a2f7a121c12620b488c0f0beb0678118f06504637a18b032b412690bdc895f124d0650436406568d5986c7d089a1bd6429681588158c055c0dfb83b9d09841c05045386244365e1873046b21f91116c07ad4317015c438040b1642c722bbc0c280c6f4c1a8d7e8200a103837fe8b8f0c4886cc43f241154365e1b854200a215c36f4945b11ad05ca36610401429d029bc0a72079947bf23db90c301bd702b882e7c37b48d9e036706f89081c1be50d978b168200a215c08aa6dea08028827422c03d1d0f5a8a86054b051a855b418c00e0c071a35dd185030a71b5e0773a6f2530a6868043412341d0cd80cdf0339035f80d700d9735af0b9f0dad21005126c898e04538115437081bb508318209d20d08d9e0372812b120fe8485036f212610da4371e15740512046701e650f5a9bad430a015c42c7461711afc8d7f436021b050cd8066e066f819c01a4c0d2e068f834581a7c1b8646cf01b8809328498447f06e49133e0a860298813c113f68505156d0a260dc606061152c09be052f052182108243c1efc8a9604df02978b9e46de80ae22c5a08028936438321c211b3c0da7036701b940dc811dd104f0401449b217940d9c06e506eb01c58104e84ac421682bf80afc0bc712fd0cd7466f219c50cd80cdf0339035f80d9406ba308f0bbe02ef1b2482c7212650e108da70dc904c20da09b5b8d8e05ed8dac811587a3c6d1036ac1b350f330bde43282299c3506866c034481a701afc09e64279218e118de8c1604fd017d5156c86b843331aed8d9a98688383243dc413c6cd40f329b20466ba33790ce2866c066f819c81afc06ca035d1a6e8289062440fc885cc0d6f02eec2f6c10050e0c8e0f46cf01b480d9c06e5036f041fc413c1780177e094e432b2341d0ce4365e2ae8100235cc9af036250bbe0bdb049a432821a000d901aa8129d04004218010d0206c4770413c4780c49415c40b388e174386236780da006ce0372836ec1b8c0e0e0d7d83b9d312408d74200214480f328618021b010c8081a985f19af093645cf82c5935ea8987026284ac8200a12610932842d2c1f0666156d056205631aea830e058e866f81b2832b4199432b4235d1b7686d0038618af8d6698af83680dc6864f2331832b435990cd80d6e0c189ab286b321ad50cd8067006b701b200d8210f6308f06f213dd107a30cf0d66435aa19b00ce00d6e036401b04c23c385d0e188d9e036801b941b761892046ba14440a2407ad47a3a6afc3ccc11e024cc186030b88d7e4336014d0d41c124912de17b6080289ef44f7226b809cc209e10be6a9e17bc86b4435aa337c0ce00d160360813c918de8c160beb05e10cad0401424d21941110e0444021f011041dce87994413a130814ce06ce46cf01bb01bdc0e170d3683d1d315e97d0425b06a1130628d6e435c219b019be069c034101b28129c8544055b263c83d6c617c08008bde466b835b80d90184743602337c1a2c09e6427921340081a89c60beb0d66435aa19b00ce00d6e036401b043062611e08ac05110281228190a8c26ea0802893642d6016b40b5c0b5e03f221f810fb899850c49069381e8e8456028886245087c04410c398209d08d486ce42300367809588dee303d040144fb0687110be08870222010f808820ee743cca209d09840a6703672367d1b3c06d0070b83878345e8c670c57260c509a00d6e435c219b019be0d1e0341066b8c57c24d9319084d004f32345919be06b40d11a118008cc04ac45db059d85ab216a917740588059b21728175e2f5e17bc989142b1014480f5a87994d04a156430a686804341219b019be0689035c060c432ee84d00c5a84f08200a1269126c99a70c39814d033dc1962420a01340104e86ce46cfa36780da006e2070b838783194046845ab25f41096c097b0c65999284a7211d0493410050934893643190319c315c983143f823f7d082804d006b7235bd0d708fff0413a19b00cdc0cdf07ff01b391a3c069c034881a080d5007fe06cf02c7c1ff606ec07ef23fe809b807fc03f723fdc1fec07fa03fc81fe01fde0fee03fb01fd40fe80fe707f3066b808d088b6023006269095884ee025681fb1129c87f142a681fc8156c8a1644fb87ed824d211342fa089ff425b015104a74483824cc24d9117e057e02d521c391b3c0dba037101c1808d084550256212d80a681996430a015c458bc1269321884d00cc303b9d086c09e64344a345d0cd806700340033f8129c847402e50926824298cb8200a1b950dcc8dce46cf01b400da40e17070f01b4430d60827445f815f82d54100117bc84c00260815540ab21853480d21a010d02868244df819b00cdc0cdf034481a440d7004f24211044f050bc1001126c8650429a063c5321818730c94222d8119c04600256212b43284040d480d2335d0cda8cde42a6819b00cdc0cdf034e035f80d2206ca055b219590c5a0636427e0a168328226fc08640ee74c9b813c10d12866c034001a400d9063720802899e04cf83db908f0192a46cf01b38104e8ae602ce21081286a1c360dc40b9f09330401449b211a1114e17d04413a12d80d9c8d9f46cf01b400dc40e1e05ab225ec322e84323199040043282103520348cd7466f215100cd80cdf034e01b28c79c100109348936432821084117e057e0206a16a919ae8cde4387219b019be0d9e034e01a080d940dba023421154095884b604a721510156c854e0cad04004200a19413192040d4210826fc30e604f24344a345d0cd80670034001a400d900cfe0c6d0209d114e04684c4d218b432b424d90d9c8d9f46cf01b400dc40e17070f0632816ac84684be8225ec31380ee745cf8498846718af8c5e0bde842f8221c08880ee743cca130814ce07ad420022f793168040d466ba19c50cd80672034481ae809e484e00beb09bf02792345d0ce00cfe313905710b3904004c348624510be0887022203b9d0f3284c20533860c51adc86ba4336019c819f406710206a12080b94124a09348936445b01180142e84ac42a6812b44a74621449b424d9310688bf02bf016a90e1c8e1e46cf01b401b7406e60818a1310098c12b2080289364c39840c5098804c60be8012b10dca8dce46cf01b481c2e06d102ce22b98413c10051b748dbb46cf01b400d9c070c0413a2b98114e16720a2406180f33040148318423c413c281d157e140a09aa27be10ce0af60b0d066c03d6a35f818de8bde43282315c0c5a05f5432b21ae119be1b2a093484c00260894e834021a091a0e866c066f819c81afc06b806cb82f790ca08c6f42faa18a832b42a18133e0ab6434e21a790cd80cdf06b703458306213c230521b020cd81a7227821a720cd80d4f06ab82c782d242f79185c17d62a2035ba1acc950f0d6b0a8e096b06b4464f2337c363416d42dd41b050ce01ad60d8c8cdf0d690bbe129d04f0442389e68288814484dbc2a3c503414484f7c19b00d20285e0b1c8d9e0e0d0401449b23db92c9c3dfa09348650429e029e814f6053e073701ce00eaa0eae077d83bf80f8007c103e503e581f2e049e0250859082eec86140bc581e49143c17cc029a0100517be97f50bef84988200a23f82fc20499447b0209d0da286d206e7055540f7087a644df05928290c335d0ce2866c0339035f80d74476e08028bdf4371237191b3c06d00367038b81b5c082742ff252e00c0206000be7042085ff018002cf41005205624da080286ce2c1f0421029a05f0d0b5a0f8e445f815f82f4097aa0f4d1111020025e990a2207a643ce25ea8093097a046e3a15f80b1206d207c721b780c5c04684637a11341afc939004fda19b009a00cd7081b08fe048781ee1137c5cf22f3285b202c483e392b1c179c024c221790dc48d9e0db308fe048785ac43dc4100517be9068446b236780dbc8e2e0369017f91b8e0e0f030001261085a2c5a126c851208e98470c22f68e2e438c24c111b3c06d20371041a11b9c11b4024c22d982222048503e2a233d2e9412b22e3684210bb881e490a244ce6126c8bdf450f05d080f70890f024c21b891b8e86e446cf01b481b4e06d90372837580dfc0716071701b780e1005fe482981f150b5c06180888821790afc0afe0ba4012b12e9408cf428881e990f38959842701207822681150ac2c19450bca055004bf2295d0cd22f1e14bc1734024c223f80c3017270200214851a5c8d2f4336019b80d12066d2b3b0bdf437121b911b3c0da7071701c200bfc905303e2a16b80c300ae72e4d09be0f4d0bde42c7216c81f1c97070647017240a448c9e42710497c3624100517be96ab099c04c1013dc05fe43c9228780a6816c60413a1050211e857502d602d980b6407c54b808f8e85ef234bd2b1c866e0617035bc2fac18602b1c14b80b6a01ee12dba86e246e32371d0dc88d9e036801b481b4e0db7037c81bf81c0e0dae036f01c20119e858c42c0a12242dc6079c462304a81133c554609b40420423d011890a2805500a5115e54ac401b950dcc8d9e036801c180e0805810b1904004b65814852856866c067301a2409e4884610ed040045ef2138809c259da0ce419c60d9c8d9f4368a418d1b3c06d00369016b00b640dba037101b701b9c0f8e424c2126511fc16b003dc218602b1c0c8e148d09364243012b112cc0462119f050c0288814480f4c879c43c9259c909c009bf0b432100108028bde4a3fa13b40bea866c06b7a1ae91a3c066e0339027ed09fc8691033881134188c06310206a1f15142c841405b3022d8104e90f808d1040145efa59e108280827436721b511b3c06d5038301c640bfc90530acc07c5820022f79081a8671433901ae82fac100517be9663437121b911b3c0da70367038b80e10082742ff215d420a615f30b1d0401449b21261093288fe0b2a059280a4207b84243011e409588dce436901b44b07c1005126c8a5e029881ee10f608486023c011e8814c478025642f791a5e869843370337c1ade0692089e05098200a24d917be84de0b070587c2bd4850c02888144809d287a643ce21bb91bbc8ddf46cf01b400daa06e203830367c0dcc0e2f0382812610932882742ff215d411de15f542c7212b10b6456aa0c2816190aa181e49143c05342bbf04014289013a50ddc8dde46cf01b400dc40d9f024ca23d8413c100517be842c0217012610dc486e446cf0369c1c5c070802ff257a90a180511028901e990f3887924afaa18500c000b16429a016b0ad4c414c0b1a87c542d6016c8188c0f8e48eaa18b80d20958f18dd154303c9228780a6806182bbf0936424c21265090c08ef095906e20931040145efa55f80ed8959546dd21b791b3c06d2036701b940ddc0e0706e38383c2b8085ac02d701f152b8486110613856e1162e8b8f05730209d2b3604e80f710b9f0ade840185efa56e50c2256ea09309555021604ea8ad484e985cf81005126c8bdf424c21265085808274847a20fc11de05b202c6212b1184e090e0b03040045ef210840f4c920702faa35b90d74866c033901a240ce204f24ab084f086470148924e6327a17bc9055492f8d7e8884053e90b640f8e43d3244348eac19b06bf434b91a5e866c0337035f81ade476e09120b9e093107c54aab879c83360337c1adc06c024190b66022b08d7820021308156c869c434f219b019be0cd7068b013c908640436081b156a027821a251a2c866c066f835b80d80476e0800956008eda35b90d74866c033901a240ce25566105c103608008d7e4360219b019be0cd7068b01035105c13ca188c145120ab0936424c21265090c436628a8099f03d8211e80932842046e321b406d742f7d0c6005fe430e238b91b3c1c6a294c152b44f3845ed204a0719488401b540da8153308da052f50b1414f80a5b04c103b6415600a6a05300a5ea1db10f70858a0273130488da0542114cc07b04a91827bd290005350ed9099e0a8f236781b74110829c50bdf4367038b82a2e05fe44e7014c03dc4100509b009af0413a1ec109cc052e0f71066c1acd066c0338035b80d82476e156c8521491a869c8a612267829a2076c4a6b0442029dc14f80a1281e7125408c4603e2a2d98297a8b9f20c70bde488881e9911ac920702d9017d51f1c94411adf066e0d23040045ef21814139c05f543d321ee11ade866e067781a441a5e529217be84d404d781e7125408c4603e2a4b4816cc05fe4a0f94bd836a86d485cf91d384d7826b80bfc89cf104f0bde426101730156c869c434f219b019be069006b701b18193c85f54304814243d34409413de91080a40052d83b64100511ac88d7442b0209d114c14540f390bde426101730156c869c434f234f90cd80cdf0338035b80d8c06c102faa32790c1231be236814a00f4d11d5028421485084a117628fe866c068f043d91ade866e067781a441a5e11d5028423e39116c05b2046b236e9204a8d9e04cf038b8996c27b929105206104e8452095904c20a2fa1a710cd80d6e21ed08274453050083b622e7c99c42f790d200d6e02faa18180c10142617bc8f8745af051680ed884c208da01e9928d6861602faa35b90cd8069c28bf145f45ef21a711a7c866c0338035b80d82113c18df08660437040d82a804ac829a8ab68360a2ad90ce034fa1b3c36ea123e134745c78507509bc0c2f2891044d04538506c8ed44a784ff42f79289685f54348a19b86b7c2f79240e11d5287f11b403d32481c17bc85f546b7a50f90cdc069123bf05f54200235b91ade866c033701a9019de0691260d0bfe0bfd06d21b5f093646dd236ed1b3c06d00372837bc09588a8f0a010bde4697035b80a4486460beb0c7e193f040145efa135409ac082742ff21b510daa1c66185e11b4282907c546bfa31180cdc0d1f13fd0dba46cf0e2e83d324f6d082813f703ce24ff90cd80676068f035f8269a0c6f482a8476809ea862e03e2a1bc91f1c86d202d881b7846bc100117bc8cd706b7010350bea89c7240f093644530135409ea86f04378a1bc91b3c06d0036901b940de80def036f013e80a0488cf428021888116c0a8f031c212b11afc8460033603e390d2043ee0800938f44cf04ea40f3884d6026a01ec1278011b749b2a1058105e13c909e5219b00d2a479224bc2f7a17bc9207462b8183418de8b0743602337c353419b06b74100108028bde45efa108408040827436a21b540e3205fe4302829980bea8d6e4336033d80d2a047621c10c9f428ca1b150cdc1a5a0800840145ef22f7d25408c4609c8027ed2726842102010209d25620451436a219d90daa066c038c835b80bfc86050beb040048dba10549b2c4db85ef4100108028bde427aa1bc10de286f246cf01b400da406ce036c81b941bac06f4071701c841bde06de070f8209d09f404210888846dd119e88d6422684d800f3893654417027ed1a3c8d1f4336019b81adc0d7f02faa31bd182c481e0800840d421d2335d0cd8339a126c8bdf4328a18c00bca0454022b012b116ce8485042f216000b4c05fe44bf21548156e065c4312850184cf013540f3889fb427f23118228c2f7926388614030b017d51adc8d6f4336019b81a3c0cef0348834bc266e09ee48f112f8826f04cc9084211df022e90fa897c04c1013de899e03d32100117be850d08ea814210a12845d43188109409fc079c426b013500bfc87b044e704b583dc4100124ba129c03ce2143825d012f8027aa1378172c127446b7235bd0cd8066e0352035f819de06910637a1e990c5c12770a110c8e193d0401449b238b90e30871946cf01b480daa0dba0371037380da84bb208028936437821bc91bcc8d9e03690369c0d9c06e5036f01b90104e8498424ca10749314100517bc8bdf44cf04a81188c07c5495484b0109bc12d202ff21360104e906342d883e3925aa48260a5c14861ade866e034891de820022f790c0a05f543d3235b91ade866c0337019d81a3c0cef0348827ed0a1091d50228a100822ec100117bc8bdf4958817f90c0a05f546b7219b00cec0d1e04fda11450804041523cb040145efa13600c02082744f721b391b3c1bc208028e2e438ca36780daa06e2036a01265107c209e09fc8638468fa19b86bfc100517bc8bdf487a046d024dc1286426a8135809a8082742ff21ec10d9c860506cf01b88093288e7053312618697219b034ac100109ea84de02e4049d11adc8d6f4336019b80d480cef034881e990a1091d5022ea21380844161a24122f7a1a5c866c0d8904fa46e7a369c37b41005126c8e2e438c21c651b3c06d2036a836e80dc40dce036a10e7847790e2887021a550cd80d6e0beb040142108103823c4125508da1256860f05fe888892348200a24d917be8dba46dda1b791b3c06d0036901b940dda0dc7024c2126511fc042c04878121411ce04f544f721ee109588601023c01ec11376852e0870232380d2a8a4643360d2e85ef22f7d11ac88cf422684808241604f544f7226780c02121d03ce227ed1a3e866e06bf831bd20aa07c542faa16c418ac3e3a09a807b04906a35fd0cdc069605ef22f7d0bea91e443028239c0bfc849947172367837142f79227a31be17bc84de03d3217d518ae0c6f4284a35f90cd81a4208008d6e46b7a1ae90cd8066e033901a541afc0cef0348819c418de840d48f183e3908ba05b103e2a41540f3891eb426f11018200213d509a807b048f2210580b9045be14cc43820c5c1e9a0de0904f46cf06e5826f047543d341261090a12b222062f7a114c08a703ce21f150a1c41560a1a062e0a13040146dd21b79204a8d9e036901b381c5c0dc70379045ec0930849944f7220f80858209e080285ac05af0442120c60f8746dd236781c5c117b0847841e8413c2e3c220011ae428687a688b88bde8623863586cf038b88bdc19142fac1001232a84140206a335d0ce2866c0339019d81a3c06a406bf01ae8233c0c6f48ae90ff82d702d782210845107c3a4095133c04d504fd879c8200a2f7d22aa8dba436f236780da406ce071701bc81c1e082748be216b00b5a0b5e07c723e1d0afc102548bd82c5d13dc860404e785fe88bc10ff85efa30d80c3417fa17bc916f08af031bd0d808cdf0353016190af417d608008d6e435d219b00ce40d1e0352035dc1afc06710587218e1081a841c056f0106813f6311e22b60bde488905868352a35390cdc067006c3836388a1c4420173e0f87489d82c390d4886a54353235390cd8066e066f819c01adc0d8703600363818de8bde42faa1824193c864c45330c7e83d32315c2fac10012238040d420e02b78083407c54893a22d8225e0f8e42d8903182bc02eec0b0c86a443360353c1aae0b1e168f08cf446b211580b62079c47c7227ed0af00d1f42c3219b8352c2f7919ae86714336019c80d480d7e035d0161918de860a0beb08bf0884a1e991f1c86904317019b01afc31be116c43fa0b5805ad02d703e3920621f1618de8c560beb05080f4d0c2f05cf8f87845f81e991f1c862e142d07a64286850886dd2367836742f790c2a17d608028936437821bc91bcc8d9e03690369c0d9c06e5036f01b90209e0498424ca209d11de08a60256212f0467c267809a805180f61049a432821748174c17b208f212b208008886044384045143c1098085d0103519ae8cde4338a19b019be0672068701a241afc0682035d0426d213e0b5e030c831bd17bc85f5460b013c509e48531134f040045ef22218110e1011484c0103519ae8cde4338a19b019be0672035001a901afc0682035d0426d16bc06190637a4154213e05f54305015c0828c12690ca08ca7032a094e824d23ed81f0e253a08008bde4567815a00f8007ce4802a41450cd81a9208029084024ca371d0dc886d206d381b780e1008d7420f058e8200a1074107e08d74835058e849b2235d11ac8455045f04ac8200a41bc09308dc7437221b481b4e06de03840235910ae16360802842a0216823590b1a86de43690e0f8200a36e80dc408d642150498836721b451b3c06d206dd01b881b9c0498424ca24d911ae88d644b3012f0256416b8188c18e216cc05720b1d0b5e030c85858200a24d90de48de643690369c0dbc06e4024c21265085404850467a25982564243c09cc0498427aa1b911b4e379a09328bdf4371237191b3c06d00717036b80bfc8aee08410401449b2235911ae88bf02300229c08aa0827425621b450da4373a17be8dba436f236780da40e2e0379027bd09ea8611061b05fe8200212690f9407d607e7100c8200a24d908940896119f0400424d21e481e4e0f2f0206a253919bc8cdf0d05049a43ce01e884a74100109348cd70340010351f4c253a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18120 22215 == neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18120 22215 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩, ⟨(sz.scIncC 1 1 (by decide)), ⟨(sz.scPropC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 5 2 (by decide))⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 3 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 16 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scCapC 19 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b50 : f 50 = false) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 87, 97, 100, 106, 113, 121, 124, 128, 145, 174, 193, 213, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 43 ||| neg 48 ||| pos 50 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| pos 87 ||| neg 96 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 100/2=50 by decide, show 100%2=0 by decide] at ek; simp [b50] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b50 : CertH5.Sinz.extAssign p w 50 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (50 : Nat) = CertH5.slot 49 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, true, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b50 b53 b56 b60 b62 b64 b72 b87 b96 b106 b124

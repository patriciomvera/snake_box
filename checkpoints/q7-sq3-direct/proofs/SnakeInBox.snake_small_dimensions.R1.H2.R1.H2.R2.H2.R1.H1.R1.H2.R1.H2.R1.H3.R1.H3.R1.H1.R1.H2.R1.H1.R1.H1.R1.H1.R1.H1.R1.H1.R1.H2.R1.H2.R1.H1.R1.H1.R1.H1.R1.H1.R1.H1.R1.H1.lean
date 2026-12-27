import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583))) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (.fork (leaf 120294539230241169366663302) (leaf 1187857))))) (.fork (.fork (.fork (leaf 44532435656719) (leaf 44532435656713)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (leaf 97316511015053) (.fork (leaf 88520417992841) (leaf 97316511015049)))))) (.fork (.fork (.fork (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117110136348821) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48930482233365)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 119307280490633)) (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 34636696870927) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 87046200935750735069642768) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 56628540137479))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 34637770743847) (leaf 61026049810471)) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063)))) (.fork (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 130572843752768134553338000) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 33538661834789) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702322573461) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307581975) (leaf 65425170161703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322675) (leaf 135802505322647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 48933703852103) (.fork (leaf 44535120453641) (leaf 48933166964745))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933703852101) (leaf 44535120437257)) (.fork (leaf 57730333810761) (.fork (leaf 48933703852041) (leaf 57729796874249)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 44535388872717)))))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61028331806791) (leaf 52232238784527)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 113813078204559)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 134705007206611) (leaf 134704470319253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 65426915254343) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 142057860602721072089546950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106505241) (leaf 103972048137830297449857048)))) (.fork (.fork (leaf 123709622509781) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825364418639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 144476007398866557538582686) (leaf 145080544100153216969933008))) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930162520133))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 1925227)))) (.fork (.fork (leaf 61030211084387) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012))))) (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (leaf 62129856913489) (.fork (leaf 70926084202577) (leaf 62129722695761))))) (.fork (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))))) (.fork (.fork (.fork (.fork (leaf 65427854778423) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554793) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675))) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4325685) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945))))) (.fork (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4325717) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4260199) (leaf 4276583)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4424093) (leaf 4440477)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4473253)) (.fork (leaf 4456871) (.fork (leaf 4407723) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4506033) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4440531) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4473303))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4522495) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))))) (.fork (.fork (.fork (.fork (leaf 109960827043856) (leaf 112159850332176)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ffca7c684cc074d81de01e5e07a243d203d3e975424f91ffe53d944758253c1d2e0eef078ba3c6c0f214baa1ffe53bb429603aa80eac078003cc83e6c0f9c0fa707d521f581f5c07d903ed149f00fa08684028410c48132c53be455794f0085343b6e8bc085c16c1f4e4842e08295e320d4e450b8253b7474d534687ff94ebd0eb20761476383b38172c52e91d6f0fff29d1a3c1c0f18878e03c882e5c0f0c8618292e317800a121da61ffe539829cf231eca5d43fea1ffe05cc07fb81f88a5d205c91faf0fff061b81f901ffc07fc697482e587ed42f59196c8fff297894d2517ec0bf7061b819a819ac0764078f01f901ffc07fc44cb14de10a1252e9231803f690fe4c5df4ef7a1a117244100185840eea697483f69088445df428414971972e0c2a09e321b450da48da6436a2295c0d080686068781a240d1843372688266d17bc006e8035701a700dcc0d17031b031bc142c065947bb2191079c0534a46ef92d8d116c08c704ffa1051136e835e1bf5344ea68e87a1a5d15344479b81ea297343ffca6748f0703c621e380f220996297481e190d08b4b21ffe532607fb83fe81ff6076103f103f18a6580ee7697483ffc9a3c84421faf0fff0284949710c304d1e67700fd7a98114c50a6408fce076f2142697042f59196cd2ea463d81904190c07fe03bb21424a4b88618265187ee8208825780eb20ec7076703b3c9c70874a4284826580c300eb7665ab18c00d080a57175d33862775d4bf108220759271c218609dec3adea5f48fcea5d50bd66975217f018f607fe0284149710c304ef60fdd0fff044383a581d340760476301d980a114b820a114a021fde0508a5cb07a595dd0fff075f83c581fd48ff6296b21d780f120f3f07df81f841fdc07fa292e218626b141001a590881603a603bb80f300f3607a383d389daa079c45cb932d50d0948e60bd4d2b442f903ed81f9e52b607eda1a10132c05cc052b921551556429942d602d581dd6b0aa1fcd0afa0af6523b820034aad08100eab03ac01d88a4b88618293e0eb682f534a610be20faf07e502658a5328afa03420173014ae47ed455590bd90b580b5603ba2c2a83f8d3b9c3f654a451dfe0f9e07cf949710c304eec0fa3527f457d14a08a500840042f522ae81576055e055f0201c080c0bdb05ef8186293c4100108140618a4b9527b478301e15172f323e9df442ae03ee4e4783ee21a10171e5261076f2265c14ae48554555949a89eee8a9f185510b0a932d0b081536052507c73498c1f768b56576911b74238360ea161016b0132c0a571f60c19e87ff90b08a2c651642923223ac08f2047a04ad812b81d2c077803c623c780f240769674681e190b583d1d0787a295e76043ffca46a8798079b03cfc0f4487a407a793b540f388b97265aa26595fa4295c909c4eeb4292879685eb232d91ffe521f42fd02fd80cd40ec6078d81ff11dd4d2242729a3f690b8205ac04cb418a857d13ba40fe48b9703424ed787ff947e01ff60760078b83eac1f8c0fea0773b4808a4268afa9f690fff216103f5d911685ac054b02a680a9c0a9f0978a52bc1b9486e6434301a240d4a0688965d42c202e082e689cb6c88b42d604bc58c0286e64887910e865b347050ba205d205d302e9c0ebc078903f083fd81dccd1e942e09394d15f53bd217acc2c225f922be80b5811dc1e8e83f7d0d084b9a439821cc91bb40ddf04cb0295c0e320724072d037ac83ba886620d291c90a3908a9b02928f8700f9485a545a72c95c085cbc9685842c8c176a849dc7c3808da444b428ba8db23bfc1e0c079003b421730a3724d790f0b0afa02d60265a48942f59196cc2c202e6145b8a2f08afa0342146990c82064203bb216b07a3a0fe7452bc275a161146610a9c12f165cba37290dcc876e434301a240b5806a506bd01a226db5464d1f3e076e42d60265a14cd462c1dbe0996052b882798220429963249d5ba161016b026cc472428c28295e8c0c3d691ed6850a052bc911843b82658858447ed5e89309e51bbe42c2217a41be85eb232d99cb8ce5b42fe01904190c0776677493b647f3c3aac0eb007661f1aa1d2516ae05ac03ae23ad9865d0d16119f4582103e095f074dce5487ff90b08a1608cfe054b02a680a9c0a9f0978a52bc1b948dcb4373237390d0c0d0f0344834580d4206a506ab835e81b0c06cc036f01a900d5c068806d3035580d8451194413023ac12b604ae074b01de00f188f1e03c90265ca26485c105cb0d87272dd448c0f0ccc9b44330f3ac720213d404e7a13a11df6a268077f21df196060a169a6d14fd09ea12b6d139e84e843be22d5896060a16191a8f0fa869a2be88c00361c42e0943a1132e510c465b219a819ac0ec6078dcb97a883a3aac0eb0075e03b34f33865b34404a1fc8668033481e425cbc3c181f3e07e196f550f8477f81e2414ae42994f43a09e865b343bc96f485d102e902e9c199c0ccf22f24adb852b853f4139e84e849e992c0c2884c0a21ffe07fc07fd81d801e2e0fab07f50132814ae14fd07ff8273d09d093d3256db2c0c0f728b561eea81ec189221fc21ffe50ca03fe03fec0ec00f1707e303fa89cd03f5e132e2a05286023aac0eb0075e076301d981d6c8b969d2b0bd6685da2fd81e364d311fb550b6285c22e3a72dd34ad0fd139721dfe0f0603c481e400f0a8b96854d040047ff94251081208eb077f83c180f120f17478d81e40132e50a2277b0785857d10c519eee85c103420291c8f608aa60292814980efc8efa627c10bd608f43ffca0d28826023c811e811ec08f704ad812b80ef0078c478f01e48132e506a457d117810b82068424882295c1bee86fc46fd21bf91bb406ee06ef837980e240734073b8395c0e6407402835817a50bd0af2a065b2ddd0b1453a2c5eb53bd83c342f59196c8fff2805a2fd80cd40ec603d2017d017dc07fc44cb9408c1fb4cfb3452381524152e0b96216101a100a4a052603e623e1d0884160f67bc84091866e45df455582858142e05e942f42377c1eec87b242ea03138580a86fc46fda1bb80de24b63424081c401c7608b605a38231c0b1484144563820a8108c05184322140a113541d9d4ae1318c836b50b089dcacf7e43430c96c91342be88bc085c1034214075148f3ece9f668634029303e1da0208dda037608b3c580abde006fda1bc40e7140360c680e6e073d830d80c981966196c8fff27f2a17440ba40ba703af03cfc0fc20fea46670333c132e4ef4457d117810b82068405e721cc10e648e6646ed0377c0de206ec06fd01be414ae42c222f208b3c1276849e6693055057c1c0a171ebf0fff27d9a291c9fbe8f3627d687a2a7de2265c9fae875827ec93bd875b50b0864a8c03e9f7a4e5b675ba17049fa0868427a2cda4865b33efd14be053107db81a100a4c0f7b67e308b3e0a041bb11bb4073002f4b0621175e0b561f4d06842592360f857d4ed287ff83fec0ec00fab07e31222d15f40b9a27704d1e87ff93eac9f4e8f3603d121e909daa4ef60f390400440703aac1d8d3d6a9f468f0607cf83f2e7ad53c709f408f1b9e370bd6465b23ffc9eee8c3e031081ff1132e068427c0a2be89f1288661167a37791bbe4f82616102d58922a46601f070510937350b0814ae160f450b81ec97c1c8b561f1107f287ed2295c0884ff4a8584063a497f236f90a6c7f7e0e648ddf412d4f1b27b9a13301d353ba21ffe42c227ad23aac0f300f9e07cf83ead1f6e4ec944cb93c759e3c068402e08295c60508a16050b83da91eaebe0e45ab02c1861403e9a1ffe4f5607fd81d82780d0b08132e4f44455d01d601e6c07e82764b3c750d0805c1057d13d147c1c0f5a450b8295e3f6c2d5a3e742f59196cb314432103d3c1f9c0bea05f793b250d0805c11f0eb3cd014ae22cf481447a3857d4ef6a16103ad9601e9278524f076b81bbe072c0862a1cc10e628dda037701d041bfe0722039d13c81155ec1da8f608aab90d50a579dd74e5c42e0cec98200224f91ffe04090205025381dde0eff078303c5d0f204ec944cb817049e12c2a603c2a7a1de87d3c113d001dae17b5906283c2c3c399b148afa831507a203f103f189116cec9457d0295e76b43ffc1f8c8fcb27778fba85cb8110a65ac3fd81fac875e03c483e9e77142ae80eb407849d090f9e9abb0afa05cb4d2785abcd76879bcaee85cb8afd265ac10010d0a4ed4102f0fff078b4e5d87ff81e301f564e68452b82e6890d116760d080b96994104c9867305c19a4f0afa8c010d5b0368ce3985eb21a10172c4eca42fe058a9996ac3301cf74d839abb0fff275322be89d584ebe447581e318bc04ead0ed3099602e6322c87ff93add1dfe0789078ba3c6c0f2139021ffe4aee275781ff01ff60fab07e303faa445d394d7c9c85ac9c79040047ff820381d2c076043b34e4687ff93a511d2c0e9a075581d600ebc0760476301d981d6cbe3545cb132d59d2a8b572430075ca153874987ff9399c95dc4e5b6744212b80f18868405cb4e898d9e1001c2ff4265969643ffc9d068fc647e581fa26c1c3ffc9ce887fc434202e58132c0a571fe9211083bde8eea46ef318c01bbe42710fe50cb647ff939a50cd00ffb434202e58996a8a570ef7b2438b155397814af34a61ffe08eb077f81e241e2e8f1b03c801e15172d0ab61ffe4d5d1fd54bcb97e50fff07eba3ee81fb40fd603c301fba723c1d9271c539181f740fda03e883f581e740eb62723a14240ee0899705c7bcb585c7cbf1a2f0138fc7f9a07491fe703b98171f0ab60a1205ac1f1a90b0810ee3c2283c513cd0bd50fff020801044110e088f02240112812bc0e9703ab01d851d8e0ece076781038171e050827053387516ac05ac075d21d290d080997052b9372d90e43add991c8684270592fc1148e0526029283a990ea8844216b2a1d291bbe0b57039903a182af83aea0ab124029b940eba670103add996a8684248b811083a542be80d08099621610295c9bec94fd443b844840e948751450b322ea161137cd9b9ef4420bd4c2c226e9b069423b8472417612b7989b9e0ddf16460bb541c6c12771e5bb15ec0d4a86a8463d218f10d0c068c062b81b441afe0b4e42d3217880ae2057c4a6121824a8fd0b080e94cdcf26decdce82933292a1610f4641d3e8a17645b42c2133d935d915f4460203a521a10132e0a572161053f49b6a854e0978a37290dcc8686034481a941af40da695b742c226d7919807a3207514a22cd6c85eb214981d4c84840326016e491c88ddf073f045dd385a7fde17ac856002b102b181f3e07e103f402fac0bf00edf43420265c14ae47d4450b828581eb48f6b6553a14981efc92614326012101bbe072c16df4d8243ad03c180f080fcb03f403ee9171d2f2e9aec88eb074b83bfc0f120f1b03c801e15171c4cb544cb0a9c1d2ad0b089a824d3e065b335b90cd4076426ae0fdaa6b23352875bc239d1bdc86f946ed01bc40e48074107332700a6b0a3fd89aba3f5a0b984d1725ef335403f742e5e5f9417209a2e4d5044cb135508c604d22452bcd10a1610219808843c381dd542c225ef332d510cc04421e1c0776a1610257c0ec80ecf05cb9326d10cc04421e1c074a82a710b089a6884ae078f01e19172c4cb544330f0e008841da6150c3ced1ded4d31075b82e3e695c2e589a56895f03b203b3c97e132d69a2e4d19972f0afa05cd1242e65ac14980a4a07c1481207caa690318c077552fc9996a1fba1ffe07fc07fd83fa899363f5e1fde0ff697e50fff07d5a1f601f6f311a093c893b471d425ca1611245433688ab6050b0285c7bc00f7643d92313899ee8c2a061784f190cb286d1432201a180dbc06e8063ba48990a6c067042ea460ca1610f39079b093c2213401b791b7c8dbf43430343c0d1206a906ad81b000d880dca03560361c0dd20d4e2669214980a4a0f8743e6240911bbe073202f4a17a10ba8059a058d085a596c68ac705a392c8a1611198197d24cba260903e1d998e8b1a5e8701f3197de40920800865a6161016511654882f040ba26dc084a04e6551aa56e119b6f3820800854a02a60279909c8dbce17ac8cb647ff9326d18f60641064301d981d9e079003c903d3c0fb40fce03ff03fed993a8509231803f9d0d08427146ef81cb160f41dd9132ef8161ffe4c95429601d580f0043fb1f550fff264723b380f220fb607fd21a11536c3ffc990c8ec703c703ebc1fee86840264bce9a61f814201ffe4c6b440f8221c111e04480225025781d2e0e9b03ac81d85132c432d075d318c00e9488e657cc037b90df28dda037881d041ccccc1a1ffe4c43263283c5c0f1807a298434c474475811e408f408f704ad81de01e0e4c510787a2ebc15ac05b6472b2395d1bb406ee039a01c703ac21632989c899723180769a624215642018874146ed037de486d30c049bd0fed1dfe079807cf4bf287ff83a581d5643fb0ec10fff028301568156c0aaf261aa221c1d2c0eab100f076087ff930a912b6078c617ca37dd1bf48dda06ef81d040e64cc1a1ffe4c15261223a6c0f303ce90f450fff260f81d841f5607e298234c174447811280eb2432d075d318c05e301d2a97e48f9e403d0fff077f880f478bc1499e63c3ffc8584440242c7118c01dce84ca052b92ff098008ab623090aad11bbe0e3f03930397e1f44bdfc88d22c1c230a26f98376237790de48dda06ef837981c6e0e7b074301cda1d6c256809592f7a14af242e1bbe073202f4217a5177c05d4799b0400449f30b0810560450040ba2559384c084e053f8a8d42734265897a042b503f4a7a0024f08ddf06fd01a1014ae209e443308b3c8d7e1dc28c604bcd55fa3cee83b821a11b3542f591ffe056002b0815881f3e07e107e32206c17d60fba44cb10b089736c63003ef309bd3d00127844330377c1bf40705038701c441c4e0e3a073f016250d080a570615043150e6286ee06ff8e7cc74023a00493ba1a718f2614c061d401a24134c3a2d434437599b3a8edf865b217440ba50cca85840cfe054b02a680a9c0a9f0978a52bc1b948dcb4373237390d0c0d0f0344834580d4206a506ab835e81b0c06cc036f01a900d5c068806d3035580d840bd6465b32cb517ec0c3e061f81884278c4b4b65ada219829d214fd04cb03ba91fb48a57219b8583d142c0f7665b0880700df0161608e50400445b0231c5f828414442720d789ea0d9a479d604e844e7a3dd90f988f8744d30136896060a8603d9214280a70117109e94adb07ed32cb81dd48997259da21983ade93d402742273d1bbc8f7665818377c142c9b9a85840a570b07abb74142c0a1703f923dd90f64aa5b062701399285c31da29d2f2de17ac8cb66588a17f00c840c87258fa265c14ae162a473da37680dd822cf7c0b0776452b858a91cf68dda038904f1829d22ef60bd7ad9a41eee84da17df0f9a89e312c053ac03630106b0f3ac09d089cf513412c0c960a1445922342c2245dc1a5820030ac02f5410010bd4caf244cb053f495b69d291b34813a1139e93d402d6089a0906ac2b0288b099607ff8f2d50b5c2e1e17ac8fff04138267c09a004d1026901d380ef2079a03d083d190f4c07a9040d020780bec05f902e64ad7a161053f4139eb6698cc30a57034212b410a0c0509241aa265c76b52a641e7486182565324580e22e7660c6842c2255183b596642899723d02285c142c0f27479532a9d0afc058005830c1e925de26e74352a1a9925e20ddf03430343c1cde0e7e0368836bc1b560c36032ca19610c880c9b0ecec498a16104484278414fd5dc142c202d604d9810ee41a51e8c83ca91e4e8996028547a0857d125e90b1c427946ef837e80e220e27073f026588f40accc055302aac947088662540a14980a4a37160795a3cb91dacb72d922f42c2252d83ca9142c050a076b23c9d922e90c5439821cc51bb406ee03a0837fc0e124a67253503cb90a40892e1cca22a7e3b6d0b08720212f18edb13c6463781b451b4c868603448355c0d5404ea252e0e3dc795c299d5fdc27bc94a684ec2317a18d0119e050c524e8e1aa16103c9d142e0ed6648ba43150e60873146ed01bb80e820dff0384928e41e5c89b60a8c928f48f263e0d093b84bc5c91418d80c7047914234462ea506b97482cd043150e6087314733237680ddc06f103a081c241c3439d9250483c9d0a140a17079523b595c703ad9049da1279121c4a0d0797229ec136c43504a8c8147194280a1a4a19a1ac529d28d160d15065a61610b1a8875012f1093b84099bd8432d98f2a0cd74315131f87ff818d009d849b644f781431119e49fb0657b262919360b5a449da243a4e2c100185840644161f230a8195c05210797229ec136c093b424f327596d2c090e023e1277c27842ee04889237290d0c06a503590194009ccaefb0417145c87ff90b0816b486c6434301b441b9414314978c34187ff824ed093c890e023e1271416b449c949e321b450d0c06b2177db995a1610da582784497d5dc106c646c72363d0d0c0d0f034481a141abe0d6a0368835981a9c2f0609e30da1183d43ca9142c0ed6449f21969196cc2c2024f211f0933006594517030a81e568a67163510ea090b612f1093b8154193340f2e63ca8335d0cd804b00ace0665849f30b08bdec1910587c8c2a1b4babbed0d648d664dd921a181a1e0867034281b440d4cf3ae85840caf432ca28b819360c2a0795a4f080a4c2ee0449dada58121c3d1348893255248fc1e798c600ed644cb91e81154c0aab050b828581e4e8f2a4627011087bc0371624a992454858426e744ab8377c1bec0dfa0713838e81276849e4487124e0195e8659464d830a88cc0b6960899b247d18f489b685f742c21373a377c1bec0dfa03888389c1c74093b424f2243812ae49380657a1965145c0c9b061503cad14ce49324978a372d25de8d0f248fa35ad78342da80b18b674465702bbc0a42124a0cb4c2c2032ca28b818540f2b5b4b0269c0c74b6a4062f0db241e5cc795249081995923e4bbe196c866c8f0d0dca437321a180d1206a5035901a200d60da128c60b85e1bbf218685840d174a72a67b874bc18a8264c835823c811e9917c7f90376411e408f424ea10cc0fff2471a223c0890044a04af03a6c0eb20761434201108132c074a631803ae95d84ade606ef839ac2f76b78145eb232d991d048ea02ff2192015ae0606066ba2cbd863e1d06196c8cf691cb0bd642bc018482d3419e85a74bc688bd432d91ffe48db4342034180d020fab218e0cd7a466323610f30a9b691ac8f9e868d2a6d4ef7a1108132c06ec43b7237688c600730082b0fa687ff90b080f440fab03f1122e525e28dca437321a180d1206a503440369890d00f9649e33669a31810cea35dc3ffc858448914ef7a110890d00c2a09e321bb11bb68dde437925f2d6f280ee747cb21b450da48da646ed01bb81bbe0de603430343c0d120e7b0392839780e780e86039b035bc1a7c069c03730196524ee467f243e07c2a44423ffc8c600ee7422110b0a202c3ffc858445de1faf42c22201277bd1bbc86f246ef837981d0c0736160e0758414af210a127c8bd6432d30b0812ae04b004ab214f8091810260332a33a874908bca032b222d80af00612169f0a16050bb0758ef7b21391bbc8554055702ad81bbf16c60992498684f28ddf06ef038e81cd70a821ade86b8434301a240d0a06d1415f05ea641aa17c8906e0eeb641c118e07edc32d93bde9f7b4376237792f968dda06ef8329c1cf60e860d440cd78376237790de497cb46ed0377c1bcc0e7b074301cd90b6c2bea14d4939c85fad77a080085ea63f891fb915740abb02af02af81d5e0782079b83e6c1f8e0807020302f6c17be42c20284120281dbca4e703ee320681f768b562188ab29893c276b81bbe072c0862a1cc10e628e6646ed01bb80de2074106ff81c880e7406f960ed08cf23fe03eed8d2642c203ee283a00c30087702c3235e90d0c0d36093babb1a1610163816ae2b29493ba34d90d0c0d7a153601f7110ee530a09980f361517c617828402f598c8247b042b0015840ac40ac61bb9a377c0e580cb663368cc1441be3306466ba1cc1178e0dda03920169119f405d902ae225ac2db418d01dbec7cf461b2a970737d1f345ed21f7a8584267b0a7e918950b7247c5032c2a97073f432d98f740f8f4292919801ed6a6e742328377c5f2a8e7a362b0cb646539182c41be0cd743a0a37681bee0730073dbfd785eb31b4d133e04d00268813481d340eef03d282068103c05f602fcc7a0831a039b81cf668ca6ee68ddf06f5837e80e220e27071b039bc1cf40e7e04934785865381510290c1a7123cc4f82185413c6432c21b451b4e8c9b0343034580d4a0d6f0358c73099828cd7a393b1cad8f0284422ac90ed645ab81e79599810c55cec81cc10e628dda037701d041bfe070923b311b008584476d454f84bc5732ce65285844769493bb0ea1cec50b087328b99673a70cb66161030a8278c8638031b019610cb286d14369236991b4e86d4464d81a181a1e0689068b01a300d4a0d5706b7835ac1bae069c035501b980d620d17093b853a48e780f2e639803ca909d415fa066ba19288e360f2b5c7d8f27849f21969196cc2c206538335d0960212c43360255914f41a480ccb09b6053d828e909cabcb90aa142c20ab2211088c483b5a1e74c71904434625a1611173124ee8d36434e234ed0d0c068903463ce3853b818a827a418d0858408cf030c030d80cb08659464d91be473b2470a4433053f52242460f1e5542c21e88119a085843d190793b0b088df6079e5e8d03ca96cf495fa0543016e432b4f84d231e4316196cc2c205ab119180f3c90c556f301cc10e628e664733a37680ddc06f106f301d040e1206f907178e7645e940f2a5862a1a950d4c8d4e43430343c0d1206a906ad835a80da20dca035601a800d7012f161c7466a234aaddcd1bbe0dde06fd039ac8d901ec503b828b3cb054233c16ae4635075b01e140fd807e9635fa2198d1b50b0843448c2a217995648200224f90bd4c2c2054b02a680c7012f14a57837291b9686e643430343c0d12068e034c01a940d22068806d30273d09d0c6991ba5881c1106c081742148137808d48be64259026aa15a41001127c847604772070a33e918e2343c76b86ee69d6106ef8de052f768bd6464b02ebc15ac05fe4613bfb4875b01e140fd807706161016e47fa246220fd30bd65b9f0cb6927383ad80fd8092607ff90b080b5c466e46150f2d58bca0b8743f4a1b314bc710c2801118561c5e8de60733b302857d1195e14cc4bc51b94b901034301a941af409cf632c04e8a1610f46925e28dca437321a180d1206a56cb33d06861d05ac05ab0ddcd1bbe0dde23241193c0c30f2d60b0409260ea528b3c0ee2c11005d7be4d83ae2c9203a4d0b08160e0b061e5aa1d8a18c41e640f9c463803e830a681db6c29945ab0c9203e94ddcd1bbe0e6b1bc0a5eed660a85920ce086890dd542c28c4704421dad42c202a5049dd1a6e8d3a4687834580d5c0d56231141a1413d46225d750b5721d724f190da28da6436a21a180d12068c069301a701a2ef366080088168c2104828c1d0df761ff41258df3075860c6d18003ce518357c75049424f42ebc8bc217a61cac8e574396237680ddc0ddf03a081cf85868ab420a12ff9a783f177a1ffe04cc074d81de00f300f36079f81e890f480f4f034201420132c0a5722f522aac0b98418a42d602d580ed4b0aa1e77429a03b530a6516ac32481e771e833a950b5602f32c7c07efc67b03994233d990d0cfc3f943ffc8a420ee748ee016b07ca607b960c801fc114ae459c454d917300f60850a22e1a14e00a4c1f0a756c110e2144a1b451b4c86860344834980d38b1fe1ffe459f043b90789149e05250293017041f2c87c262d8a377c0e52072c073f114098b5c0ab783e5071607430263d9ab437780e220e27039481cb01cfc4502455b8341885f0064c024207fdd863c8ade265d0fff0543014947cb516690b82ea5e8ad48554055702ad8156e2c1c43a0a1d091d0c8dda03770377c0e10070c06ef11625098d10221ffe41f244330eae45daa2c8c1e8801ec124ee046c446d222d8112c4571436f236f91b7e8686068781a241a8e06d1035103539522431e90c788622062b827b90a08841e85f9098f07ff8ea5d10ee3ab9176a8b2307a2007b0493b811b111b4850a164c022d8170c41f2465b23ffc0b5c05b922129149819ae874143a123a191bb406ee06ef837f81c3e0e2b0386037780e1c431303e1284e858da8c7a431e21a950d4c8d4e43542315c0d0c0d0f034481a300da20d76035c035fc8a6285517a37065a42ae2141114cc085b02a82105119de082a1da32420d320c151888488e1746ed038ad99143ffc119e361c42e0911bc0fe08a572270b1458583804ca8a2107414743237681bbe0df706ef4462a28483ffc0a4a052607cb21f09459ed3160dd886f046ed01bc41cac0e7b039503ffc0a4a052607cb21f090c9804840657b0c411957113217ac8cab0248913b8459e093b60c6a37dd308a86113f230bd643762376d307c8dda037702f9c1bee0e7b071310c4109388a2a36790fff2240a2c180afc05800265112fd156c0aab050b0285c0f7287b0583d21a950d4c8686068781b441b5e0dab02f52f76988d222cf437621bc91bb40de6073d81cd889380caf6249983ea25dab0711d0ca57763690fff2234912550dd88ddb4379237680ddc0de606f7037f80e420739073d83a3c0e6c2f4a03dca115888e807b045dd0120860f484b94352a15440d0c33f44368836bc19362164218822ff821f63cf85aa9860e916786bf4a9bc18240c88c972115c0cb642328239d1bdc8def437ca37680ddc06f103a081d141c5c332342a88151a203c13281ffe4469160e110b088e6a2cf4376237687c1c0dfe03d8222b814ecd1121ffe1afd1f07054e83d842d584cf60a572230a2adc583887414743237681bbe0df706ef08b3cab248b3e1cdc3ffc0b72442905c31111d0a4a052607cb21f090c9804842225a8b3d0dd886f046ed01bc41cac0e7b039510c4116b7001e17ac849e4fc7ad11e092d10b01ffe29cc1f070f4680f6087b94ea528b3d10f606ec46eda37791bb406ee06ef837dc1c5606fa07430cc8d150c05457cc105ea432d21b315de4366a1ffe0a171f0707b087ff83f5d16ac4190875305dc7c5f040042f5233a818cc3b464282213683a9889cf4352a1a991a9c86a843430343c0d12068c036881b701aec0dbf06bf90c680c608c7a5320a3058083451ee10ed09ea19ae8bba42bd0afa220010fec1ffe43a60fe1058e02dcc3fd8bc69d61a1dc90fe9132cf3ba14ae3d6704c790f941ffe093b424f30fc01dce8b5784c343e70eb08dcc11c6e8dda038f01c900e5c0b1b7ad7073446ed3de4832d23ffc87760ee761e221cd11bb40dee0a9ba2858142e07b943d82d8dc6c72433c0627018e918bc36580eb00c1e925de06a543532f30d0cca86860687814d81a6c06ac090894788eb08dcc11c6e8e3b46ed01bc40e820e7f160e216e85ab81319d5641bb10de48dda06f3038dc0e6c0bd64eb082c5d0b188578382f0b5779e10bd64eb08b0703acc5f2e09943b9e1a6c9d520d394394160e10e78874085580284438d82840263e1c2c291c7ab03d4a07ff8263c580a093b424f21f090a490dc20e828e8646ed0377c1c6e0dde0735af6d87ff90e19148e05261eac01f097a94b01614ae3d58155a2f5281bbe06f8072303a18869c0fff04930b0141276849e43e1224387a880ee76130ab1a825e2436f0c708f968fbaa3ffc1936435003dcb0d705e0a36665bac81a950d4c8d4e493b81a181a1e0689035481ab00d710d4a1ffe04690a74a1a150d10868603448355c1ade06aa02750e3ee0f2cbc19136c546618542ef5471ba38ed1bb406f1039a039fd0b74265900f426580d080a571961aab485338269db64c3ffc0ff884c986710d6f5b1a86b882d5424185d7befd852bbfcc837625b9c093c950d455b3df782f322adc5e5c37680dd877be132caeca175e0ad6059721c850e448e4646ed01bb81bbe0e4f039a01c700e582c040b190dda0e4332591bba8414874324810ef7c17a917ae52a27c6ab00f42d60cbd43a4cd8703b441931bc3418603e842a7d5b04196536610c061b948dcb437321a181a1e0689035281a901b4c04e844e7a4f4c8522138217ac863402ff256e861b418607edc216c20a42a5836b64bc608f2127a09020539822d418a0fd91e8781b942c206ef037ac1bf40705038701c441c4e0e7e216181f4085aaaf085d0e214640a4a10c556f301cc10e628dda037701d041bfe0709039d01d1472a89277434e2443dbaccf0e00fd290c556f30e8710e608731428c814941bb406ee176a81d041bfe0709039d01d1424eee5520b59062a1ffe0b9b075f01e280f4007d407df01f800fe887f603fc90a7c855c1faa0d08b266080088174453010a4235426a809a875ae172d0ab2132cf2d6099212631012049851bbe981e132e126146ef837781c740e6b0eb79f0b8eb0ac0b857d02658853007724284816b00b91062a0b980684052b90a4c0a11062a16ac35d31fbd040042f52215c09bc058643010be683d081f861424dcf05cf0adde02362b2a046d42f59196c85d102e902e9c0f708f5f45e5a1cc164081cc6170d09e2099249e23f5c37ab1bd7b76c8342032bd1cfc8ddf039901324862c2f590ac0056103f083f2c0fbcaebf1f750d6f435ca1a181a2c06d106e501b8173c43ffc14ae41f207ebb083a12cc1631162e84222ec70fff211f909480f72aee4575e82a6d6f043ffc848c14e91e77906940fe0bd581eb38b0140f8485261d5cc1e587ff85a012ce88c6a1d5b41e59e33af1a0a74c3ffc185413c660c681b451b4c86d4434301a240d180d26034e0345c24ee14e915340236908d887f0445b0b6dc58c407b943d82142817acaa40155a2f5601bbe3d67177aa1c981cbe0e86049da38dd1c768dda0378839dc1cfe3323432c21518147e065660f0018c99c443ffc583887414743237681bbe0e3706ef039ac3ac241f549e321b451b4c86d4434301a240d180d26034e0345c24ee14e915340bbd43f843ffc5dea3cf00fe10fff057d106557fcc07f0430c107a93658b07210ee41a507ff9078c7c1c07b042851d4a87ffb4cf9d4badeade12432d919ec04c1179505ea60e0217b00bdc061802003049d0dbc8dbe46dfa1b850d0c0d0f034481a300d0a0d3606a381a881a9c0d2b0887049dc31b8846c5c34810a409d0852509c141be43fd418a865b2ff98831485d102e902e9c1fbe85e6439821cc50e648dda03770377c0dd807240391037e81276849e60d381051107e584210bc04300b4b0cff034001538153eed1a1ffe0ffb43423e0183420a9ac10ee14c246bd21a181a6c1277082b2bb487ff83fdc1ff40f1709b307b987ff83fdc1ff4ff9a383c1be6106ea177a0c421861f1ac32d98252852c052f814c00a620eff03cc01f501f5e07d807db01a1014ae414e44330186082ba076e5ff3047501f4c8f6a5fe8a41590e6087324733a37681bbe0de6037601c481bf44119071781f190ab885251c808142825e23e0e1eaf22cf4376237681c3e0e2b02ae22858142e0f6a47aba4f085dc0852607bda12117b34186082800f7b60a403e990a4d05127fa29056439829bc83994ff984cf6076e4a7ec13e824201930d17417a9825892f146e521b9972020686034481f190d4a0da602742273d3a523d0607bda2f9917fc7e3e7a343d080a213024a00210469e87c17a95d94196a1bee86fe46ed037980e68074103a0216e8293014941df49fde0efd05b981bd04911bdb2241c24e437e80938885a02489003d083c402e0d080a5705eb232d981fa202346ef81cb042ba85e220800335d0c92117743028120936cc1d051bb407302de50cb6433303298178c40f74a82a2cfa07aa377df03c2f591cb60e7e10aeac7312f288caf460f0184016ce0b6602e022f3910b407304398b003d1bb406ee041d056851bfe055109730a570342032d97fa240082016902e8818886660b79a377c09040df606fd01ca40e580e7e024e22d6c10b4402c60039003d265c0544041f402ba009aab41125c085a06ef9003d0e52072c041f02d6df0a42f59196cc0574497021680980097f2007a20f881362ad046ef81cb01cfc1ff7536c8b10919ae87424743a1bb80de20725039002c6c813a0658460f018402d442f590c250026196cc06a46ed039581cdc0e7b203b10215192c40074ffba32bd16b68ddf033d01ca11c7e0726037702c6c0e34057c0b510bd6465b218d00bfc8c360735239ad0cb086ee06ef819e80e340725071f815f0deec2f590ca40631032c219f90c200e8f43a421bb80de20e3e07271bdd838c81c780e480e4f039a03a3816360b5b05eb232d9801805fe42be032580b508b6f433d0395d5f7632be80aa10ad645f0cb6448381210801e885b0217010b080788a8e026121c050e048e0646ed01bb80de20730073d838f81c9c0bce458d816d00b50867a195f0cb655682377c0e1c0e27073d039f80a1c39982017219240b680cd748948bce8d98161e85e3c024842d049285eb237d81cfc1ff74bca2124944661962196c848210560c8bd10b4400f441f100390c920cd743a0a3a191bb40ddf072b01ca416b6ff4e0bb2048205e72584824e4bc9c443420f824c47fde17ac8631033f2309c2d44498d167c2f59192c1c2d16df0bd6461b83c6c0f480fae03fb03ff80be80bee03420295c0b723fd103f92ff497fcc0eea5167a1bb10de08dda0378837dc0e300e560398039b81cf6072a05adbfdb9e8ea4d690da28da6436a21a180d12068c069301a701a2eff3e0c68087f061b015c00cb2bfd31917a16d02f4c24b9f0a4a9ad98141638175eff1a221cdd4e66423baa66421dba17ac8cb6461f018802bc6aa6a1c8d3fa646150ff090c30fc1a7f7c888f022501861fc94fef10c30fbf617acbfb342b0015841f3e07e11fda018607dd44c582c4c18607f583faf56a10fd69f8f81f4414ae868a09980eef079d2b0f908842eba1dad3e3504ad0fda9082004110447811200892044a04af03a5c1d36075603ac83af81d8e0764076703b3c7f200eb7456b11809fbf81d290bd2917a4398a39991bbe06ee0378839f814ae0722039d01be40b3088e7450bb05785eb247500ea2905656f3045e90e60873146ef837680ddc0e6b070b81c880b308b2e4607017f90c6405a6430a2d7f865b2fc4d0a580a5f0298014c81dfe079803cd03e781f3e07d407d781f601f6c0fb71f8f81f4517ac85e9439821cc50e648e6746ed01bb81bbe0de603760385c1c9e0734072b837e81c5e0b5b1f180105108483f375f12010b010b6076e48ea03da95afe8501431902abc214cf8c67e54076e452b8f8c50ab8864c050b0285c1ef6852607b523d5d257ac28217ac91d407b52119814ae3e31449da325810be05fe43192d7f82f4a1cc10e62873246ed01bb81bbe06ec072781cd01cae0e3a74230bd65f7c0fbf47e0c3f0042b0015841e0c0f3607dd2bafd08842eba1dbf0bd6465b21904190c07ee5effac1e9f26a3ce90904492e17ac8cb6461f018805ed83f6a17ac8cb6457d0fb510bf40bf605fb830dc187e0620031083c6c0f480fae03f201fd81ffc3e2248ea03dd920acae48039821cc51bb406ee070b81c901c9e0e5705ad8f8c00828846616bfa10c42d34fb4109980f3607a7be4d82f52fae915740782079b83e6c1f7c0fc703f303f3817b63ec0076f2295c2eac8866588912785f120377c5e728dfa055795649f288fad47d6687a807e7be4d83d283f29f26cfa2014ae3ea7476fa49e10bd28ddf0398a1cb00ddc0722039d301a85eb232d90c683e4d440f017d80bf20ed6493c217a51bbe073046fb037e81c6c0e6f073f030d81bb4057c032ca19610e48074103248b0d019ae867a065382d3d08c8f9827d000a571f410f9351dde07a07cfd0f0603f03e7e83cc81f39f26c2f59196c863408ea021dc7cbc3e4d440f017d80bf20f2a56f30cc1422f48ddf0388838d81cde0e7e02be0e764186c2c8c176a8196524ee064902362335d116cbef60924048209390bd6465b215840ac40bfb05f583dad5bcc330508b6a1925d0fcf1a0221cf19e14ae162a59618e7e9990877696f30cc145c90117a4ed70377c1bf40729039602d6c7c60041445eb232d914ae21755f18a9bbd0c0806490216010b80bfc912519af093e425501d880eca996e585245de120e58b614ee064908dda1d110e8c8dda06ef8393c0e58117745adac299167a6cbc2f4c2f59196c8c3e03100c0807754f8143bb422d80858046c444324d491074083e03112c1582ec85b69799222b86c9409ea43110c7a9d5b3e0086e521b997202068603448d96c7b3c1cc81d0cbca617ac8cb6432081909eff4f780b15453f5e8ccbd9c72bc295c7bca8ab61ef5af7c8093cbdf34376237681bdc096a11d51afd2a830df746fd237681bbe06f804752c954959c24ed1bee8dfa46ed0377c0dd8cbf27bc032be1bdc1541424002859e99c39f90e808ddf06f301cc80dfc54261ffe0ffb03b003c5c7b9ef6da1ffe05ac0a7e83b9d27a80a160f730fff0292814981f2c87c25edb840911bbe0e860961a3ffc1bee86fe46ed037980e6807401edd03f5d16ac34c50fe10cb64d4584bfd54ac3ffdeda43ffc7b6085c105cd03f5d0b58f47a1ffe05b91ebf03f5d16ac05ac03f823b9d142c0a171b0e21ee50f608b0602c00c1e90d4a86a64d7e81a181a1e0685068d05eb07b24093b437e21bb81bfe3d375eb53d8b024f21bf10ddc0dff1e9c0f4dd92d410011ffe047c048381210082887c2421202178134e081742392225820e43ffc55688ddf071f81c981cbe3d5903f822c6c16ae0ee7450b0f5ad0dd88dda06fb824ed093c84807a673d67049da12797ac05ec21bee8dfb46ed01bc40e680e3b0eb0b730865b210c010bc048e105da16950cf82f2a7a968bd6437621bc92f968dda06f3038dc0e6c1d6102c622c5d15ae0c270bfd156446fba37ed1bb406f1039a038ed7b6cf4e0082888aa0240011c9093c8df746fda37680de20734071d91da842f2f5a8463811b8082889073493156445eb232d90c680df746fda37680de206ec038f01c901cec0e3b020a22c6c10bc0579105da1695162e867c5e75361c1dcf3c38533d910e82411a4a9b253cd882f52196909d8364110cf88ed51c944f090c845115787082f679fa17aa6bcaf42a18be063c436f2f3486dfc295c33d89b9e189c364118f5040042f52305c183604de0b3a059a80b0c8837102f06854b3a252950d0c0c17224505ea4352a35390d0c06890368836fc24d22f9a4cf614e97871068479d3053808c72d6582742f3504e7c9b9d513a0ddf071d039adb314f0ac32d41b781b4c0dcf5cf1093e432d2152014fe054004ab2aac0332c53a5ba9c31e921020c4703129c238200275b42f541a180d120d5b036883539e5c4100127a88c5f1b178d9106c80205e134e0a6702732b154ac2c1a951a9c8686034481aa41ab606d106e5036fc6c5e53fa0a20286a5dd8d9a62f5eb86909d1068405eb2dc8c124c38f01d478f24c783084d0026883bbc0f3207a003d283b590a123ca15d5581e795998b6727870079e56660f25123b83c1f131c89a916f560f2a445b0ed6078eab5fe5d743cea17ac856002b0815881e0c07ce03f003f281dbe85091e3681f795bcc12784862a377c0e628e3a037701c8878e43c7c175d0fba9e0f898e44d48b7ab045b0ed600b4c9277062b859a9da7421986e68967b431102ed82cb49b4478708fba44330dd482c54de5c2f54f12c77ba37930200217a96e6e046c445d0117858a63c4f434301b780c789635462d0372d1b9e8be6468781a304d220691069dbc39820021a140d200d3678730400434002a7c25e29b141b9b837291b968dcf43430343c0d180d260348834ec08d888ba022f0dd4440bc99ec785c8a9f0978a37291b9e86860346034981a76a9a20cb4b7a4493ba34d91a76a0cf034301a300dbc0dcf2c3f0a9b0292bbcb82a702a7c76820a9f0978a37290dcc8686034481a21de6c17a90a103ada44330ebb877e40edb03b401dc87702077057e101dc53d00127846ef837e80e1c0e27073f0efdd0a9c12f150c4837290d0c06a506bd013a130e805884587a1809bbfc9a09148e0525076d2e860862cee29148e0a9b02a70eebc77b005251df38efa159321faa6f48ef9a545e1f42545e07e94f40049e11bbe0dfa03870389c1cfce8721a4c8d2b434301a300dc2de2615f42fc21bd5814940a4c3bd05bbba8af43e04ef2d0fa4a2bd1ef50d2606bd3b4e8200217a95bc026a4531c8ed391af48d7b435f235fd2cd48686068781a240d180d47036881a881b7e06a8063d2eec517ae060004e7210a4270417a9299c63720800893e423b023b811de047804a7812a0100c040502500251c3f5e0526151781e155f842639046d2ee390d0c068e035d035e80d900d9b036f01b88114c8588463d21898191e5b5e0bd486d105f321824f27424f9770c894f02543034849f2ed31128c3b8003f52a274ef7ccbed5f8421890f40049e11bbe0dfa03870389c1cfc0a571db422a7c75963ad1434301a1470e08d4e435421a240d18069406bfbb4e92348deac48a490c54398a1bb81bfe073a1caf01f256cd2a0ba0354218f10d180d7f2cb90d36434e234ed0d0c06890346035e80dbc0da606e793b882c42e2a4587cecb119fe0680054f8ed195932ed060cb4ac8c1772019955914b2620800893e42510de210fa0858e10c48eb2c75a2868603428e1c175848d4e435421a240d18069406bf8236908341622127c85ea432d2295c545e3b0f452d814b86f1087d04f40049e14312246906ef82f991bf4070e0713839f86ef610c54398a1bb81bfe073a1caf01f151376ddda4d042ed51d5c8bb9024ee07b647adade900a1407e95b1e8ddcd218aade606ef81cc10e628deb06fd01c140e1c07110713839f81bb406ee1d0e21d041bfe0709039d01d140a32e5520bd4865a461d030ec198c0cc7078d01dd175540c7643f621b790dc2abb2034301a300fe28685069b034adba9c295d04f435bd0d708686034481a140da20d4e0a7493d48347034980d4a0d7a046d261d04534521475848685434301a941af404e84587a26a9bbfc100170e0881746a721aa10d12068c034a035fca8dcead829d22ed55dcb068543442345d2d008686034481a300dbc06e6036a2e4c9bd2299eca74c17a90cb48c3a061d83c680ee88c76436f236fd0dc2952e434301a240d18086f069b01af81a5616900b1111d4043b8bb5424ee268256460b22859304bc64dce8ddf06ef037ac1bf40705038701c441c4e0e3a039481cb01cd60e7e02840e9801dbe0ed61d308756d5bcc10c54398237680dec074107470e91914ae0baf10baa120817ac8cb65917a8ae910b42164032485e5119ae861005e3844952344897f34631def4bf50b5702d60e93874b48eef03d03a4a9d29ae954749487e00ef787ea8783077bc3c2cdcd0749e3a4a52fd078592fd07ea83cc81f380fa0ba110fa53a4544333a4682a0817804bf4295cab24e849153e0a9b093ba34d90d388686034481a940dbc068806d3049a474280a571d17a13a1139e93d31bac872ec134ce8b65e1087de545f0bd6465b2e8710ac2056207bf23dad5bcc10c54398237680e82048117e20335d178e0c660b491ec503e424315581887314377037fc0e74e57a14ae1cbb73b10a5774211def580d0bd65cf6215800ac40bfb07e50206c17d607de4862a1cc50ddc0dff1cf98e80112d446160cb484b005db0e5d01eb484d8096fa19b05f880f7e563504bc4735419960a4c0f7e424082ed872e804d817e212df85eb2e5c5133e04d00268813480f4a0f3a43cf24315599807304398a37680ddc074106ff81c2473ac85260795a1205cb94e651732c12f11cdd03cb9127c865a465b212c00902096a04b583cad5e0a2ee75bac8353912ac8689029f01ae0204c05504332a299c19d40f275cd58cd7832d232d909020f2b4258025a812d639a10290a329c19ae866c0332ae6a81e4e862a09ed093e45338269c09d094c006a7225590d1205412a8b0a7a05530bc6c1e4e8a6704d38154109d092640d71091e05438520963501204795c1271121c398e4978ab1a872e43cae196cb97307972e6001e5692f557e202aac0aa20cd75b9703ca914f609b628672f051773add641a9c8689035c024f90960397404ab23c9d0a7cb03608b4e3d2092249720a724bd672dea01e0fd92a2f03f4ab798218a87304398a37680ddc074106ff81c240e7407450ab22e5780f90852572a9395a441d020f871ece4ee0828891f024e212040a1c360a6f6d0a1e03e42e40425e239434342abc140d0c0f7f4352813a1139e89a604dd026ec5f9838f81eb73938024e22168110c883a041f0e4e509d8305705db2c159c7a0f5b8200232d9107604144212010b0085c08175c8c03d6d724407b657de8142819ae85da0315029dc367c134c026c825a84f7426d8139e86a546a721a180d1206a906ad81ae009d2bbe60cb48cb6427608ab9089804d4182b81a991a9c8d0f034481ab00d70101b0332a33a814fc0cd742a82176814cc0a6709a60f7f86e521b990d0c0689035281a21baa4196914ce09a771e5053802408516841d020ec176c0a76097305504a5c94cd82f5219690c7c0c7e063f819000cc00661033103c7c0f500fcf05ed02f780cb8065e0775a1424716c8a47054d815386f6438b7029301f116f6284005c5c2a6206f5838c61c5321a241a8c06be02c422c3d0acc081744d78215c4e741a151a1c868843430343c0d120d2606bd01b781b74069c046d211b171601622457a3f9a10cce2ce71628866052b821dc3c583f6e14aee252127caa6202270164412ac8c76422f06308200223696eb411b208008692034a01a701b6e0dbb06df8236908d890f815340b188189e0c764bd7018c1102e9d426ea3382d03e22e1247110a6e745ab816b01bbe0fe647eda37e857644b0e70ee8a9f093ba34d91a6e869c43430343c0d1206a506bd01b781b74063c5bd8ad8246b5818c270ccb87043542dfc00d180fe646bfa2b88200213a1139eb869434a21a240d7c8602080088da576b846c87edae18d6fe0baea080084e844e7a269870ac081742148215810ae046c469321a181b2c2dee09a80f66429c0193009080518470fa1c411bb406ee037601bf03bde127a0800893e4342a34390d108686068781a241a4c06a1035281a901ad6069c02742273d24ee37b2046d211b10832042904d7a52c8589284e044bd012f851dc1001143e22b21c0321a151a1c868843430343c0d12068e069301a580d4a06b206bd01b781b74069c02742273d24ee09ab1bd90236908d884291c07828997014dec615340534031e26cd809f818c2127c84b2047f2d82c453424f96f6437ed454d02a7c6f62b7f14352a1a991a9c8686068781a241acc069402892289911b4846c44d5812c8a6d4dfb8da441a956e84353a6f8c10026fac854c093ba13141a6c8686069301a580d4a06b2036401b680dbc04e856368289918f489ab046b223f9189e859202c88b5f9bd8a86246f941b5043532353953100d0f0344836d81b7e0c4f18f5040042008df09531009cf56368215c239411b2080088174a97018f118f48c4f436d236d90d0c0d0f036e0349ceabc10512060891f042d852082d60a8bc7edc327c332c293858262ac24dbf373c25850685468ba1a180d180d7a036f01b50d2ac19694cf637994343034980dbc2a68463d234ed419e062523e70d3606e53745868ba59d14d22c5d26cb85f2e24ee8d36434e234ed0d0c0689034601b781b4c0dcf2c732ed90c7907d054e807d2829c01571150c0a1e02430a2f8735839f8f63417a917cca7c7460d912382f52182818341d590c7932fb0fd514401475083b67cb0672552907160399045e90bd08cb65073a33ecab3c1001127c85ac1352247704c721fae09cea2369127e10af02590c0ec2dc48428040ba118936aa343a08349b1e1a6c869c434301a240d4a0da66cd3127754d12a5c1c75093e44ab2225c215e846a42d504628200224f910ac0817420c8a6242354196954d0a63b26a506860344834d80d28a9a2192e064a42c106de4370a1a180d180d2b589105aa045f0474423642f590ac0056102c50fba82c62d9a058bc319828142d5c0f3c90c5493c21cc11bbe0dda03888389c0e824fc6119e361c1b3ca209c1dde079903d001e940f50081e079d2dc55148e04425afb05080493011084fde8400455582abc142c0a17079523c9d6d2c36f1454b04bc51b948dcb43732373925de8686068781a241a2c06a5035901ab80d1006b006d3035586d0889b60ad1213502cc6a8d6080085ea5b4ba269c14ce36a410c82db246dbe8686068d81a941aae15a24274226dc09b836ce10f5040042f521a141abe15aa1b66a35991ace8d0f034481a981ab415a24274226dc09b808175a228be68288a11f0093c94102a0f05ea453d826d82b4486a54353235390d0c0d0f034481a401ab60daf06e5037580d580dab035c0363c0aa0b6ab462f818e92f7089fb43120495d166e0be6464f067987ff82d6968ce8c4e1b13218e90c8a43ee0da28da7436a21a181a2c068c035281ac80d620d170ad1213a1136cda1229cc3cae0dbc8dbe46dfa1a181a1e068903428357c0da20d6606a704f516d088a7b04db0568909a809a728c104004797256a86cf689a70533856890a2289b73ab113e91e5704655f350bd65b35215800ac20fba42210162925b88e3a471da2abc1bbe06f108bd237eca274295db07c83502f542f590af075ce139e84e844dd026ecd93c2f595edc9d6102bc015e43c4e16320ca8b0a20d4a068806d313d48342a1a211a2e942b434301a240d180548053f813e81aae069c037301b50a3bc1b791b7e8686034481b441a9c4f5208008425042785a090cfa2a18200220bc10562cae1bbc8ddf1073a1518ab6c1b196c6a363e0dbc8dbf434301a240d0a06d106a7075809ea417a90cb48c4e03128311c09d2066545f321370a9dc1969189c063a462f043ed0cca9d9d44d5014d8163e279a1ffe0afa1affa31ec1d9c079103d403ed81f9e07fa07ff03fe9132ecc52513c827a236e927844551b5485ab26aa82a220f78200234d90d388686034481a941af406880c3a0bcc440bc17a90cb48fff1ad2230dc18740c3b030f03318198e0762076383c680f1c07a507d783f281fdc07fe02f6017b81fee899702840d7742840d7860ab2100c43a0a3769429c1a1014ae05cc144f32fe9adea33f8152c054e1ae28d7480b9835cd45ab01fc56514c9220a520f9744db0273d283a27ee18ec86de46dfa1a180d12141e46a701af8c3a4219814ae05cc0a7ea448516ac32fe594507f18934a1b791b7c8dbf43430343c0d12068503560353829fa35aa03d8a285c0d0805cc052bb5ab8c3a11e0944f160f9ad3847810a92507a09a82f2f454b84e887ff8cc840ff80ffb03b001d841e2e078c07a303ea81f560fc603fa03fa80a10344642ad02ad8154c0aab055782858142e343c43dca1ec10b1c34d51a68a2198459e887b196101bb11bb68dde4379237680ddc0ddf06f3039ec0e880706071303a3c1d0c0736049f217a90cb4b4f61aa684bbc0b9422a11aa98273d0d4a8d4e434301a240d2006d106d7837580d7010fb05f3218e90c1206260c1f219952b1a8c9b02a00483c0cf2a09d425e055082f521370136e0be657e6048cc368c17a90cb48cb647ff81524152e0525029303e590f84b5231a992137017cc86d146d321a180d1206de0373018e90c4406260332a33a819ae85dc269934ff04e7213506a1886de4343036bc283ca7c7030481839138c0c9b052321260c1f432d918ae0c5e062d843ed244cb2664369236990cd80d0f03448335d1b2e06e4034e0329c0cfc865105df012c015d415e0219905ea432d218e90c7886261a6321ab91abc8d0f034481b481b9606d966bf05ea4352a35390d0c068906ad81b441b5e0dbf69970bd647ff82ff80c4809aa02ff2d3ad0a4c07c242e501930d984196925de04e850d0a17280d4c86890d982343c1a3e0d5a06cf036fc0dd4064406d5818e9180c8c5e02b402b382cbc19960a9c12f1437325a2d85ec3ffc69888525029303e59698a1f0a21f60be6431d227ed66ba495e18d67ec20b94d26e0cb4b4a34a7ea10d80d0a8d0e43442345d21de8686068781a240d1805a902c081a941aae0daa036f01a440d5c06e6036a0c6010c4809aa0ecea18e92b448c5e027c819950cdc13c225de32c207ff81728691607c25a4a03e5909081f8f432605bc1093c8ade06559ff1853d826d8139e94400352a1a181abe0a1a0b788a3a8200224f91ffe0a6704d3813a10d4a86a646a721a181a1e068903480357c0da20daf068f01ab01acc06b806df8d1681f2c8a7b04db0154168ce8626080da18e9096210fb4229215a00c8a041834830400449f217a90cb4958d4adc2199512ee046144fb010a80c74a851278f0bd6428c856a8456485114322011f0093c8df7437f237681bcc073403a006cc0195e865942ff232ac0c0a7fc66848d10e105640660904692668580a571a1d81328684aac1c58da03ffda14c3ffc149e2f78021e0bf080fe084c8090f2cd715f860fff03dca119466aa33400f610aaa02ab02ab9a1341fc15e988b565399092602e51d4a87ff821985f8407f059b281ee5670e33e4026508b3d0dd88ddb46ef21bc10de48dda03770377c0de20de606f7038ac0e420e56039c839ec1d1e0e86039501cd858380a57065b2157167ea85ca19fea32980a78335e17ac8b5b10b206cc00bfc8ade05b5a12d85b7c172817ac8cb64c1f21961195e8be706730335d23448456053b012e011ce91bd02d10598820f0518853d015440aa40aa702aa0c2f425e204561167a1bb11bb68dde437821bc91bb406ee06ef81bc41bcc0dee06ff01c841cf607440713038a81d0c0e1e039b0239d12ae04b0045b02f59196cb39002ff21824676a0cd74547a1778097284990240824b80a1c6cf20800893e42f5219691ffe0cea02a2019951f2c89b604e7a1a950d4c8d4e43430343c0d120d3603548356c0da214f1468f01ab01b5606b804ab2a8d417cc8626029b0406d2b4e0452420d050c50c8a301a17ac8cb645f38ce2419ae8cf702e5183e82ef2fba86138b4f85238cdc90aa20aa7065b23ffc459e86ec46ef214980a4a0dda06ef81f091f2c8dfe07430151019ae845602409a5187ff8cd9111bc052603e128b3d0dd88dde46ed0377c1c560e86160e128c823281328459e86ec46ed037b9799c2f990cca85742ce50dee437ca37680de2074107170b0702ae424f91ffe0a7a054303e5941cc11ee19a1a122012ac8a6b02a8235bd0d708686034481a141a9c8aba2872092b49fe22ae865b222b811ce8dee46f7a1be51bb406ee037881d041bfe0704038481c880e8a0e2e1991a15440aa80546066ba17780c540674425cabee813dc8421051584d9960e029d82ae4265c65ea32f8197d8c03c5f7e07de07f381e781f4c07f207ef83ae866188aaf02ac8cc382b6005c85e3322cf449b289d9983a2ad8661005cc413d05c8513d330165ff15d5196d074146ed01cc00bb217a6459e85c854e1068465fb092653d30b8f5edf06f82a6f0ebb07ef22d59485c3a580f142fbf1e1f058e19232291c65aa84120413011e408f408f604ad812b81e3c0792065b214941dfc868402e6012711bee8dfa437f237681bbe0de6038901d0422f487400d9e0176825fe611665808eae03cd03e7c659486841167a1bb11bb4073002e610568342014980a4a0f7b43e32173020488ddf5db505a9134732b385eb2cab917ec0bf703b20cac40d080526029283e1d0f9885cc0caf1024989ca2b98587c1a100b982e48459f32ab434201730cb041a10196cb29b42e8817481d7e07a103f082f3d0e608dda037608b3c0a4c052502e612828293014946524326702e4049e11bbe0dfa19449564820803a990b980baf02420193022dc8ade243b0aab6155087b043f82f59196c86341939a17d80bf20f2b47972173024f08ddf0737839f8186c0659432c21928194e0cd756658741820a21bb11bbc9e8046ed0377c09320dfe039803a185fd084705fb905cc5ed30c5b0913243ed5f9806d1434301a941aae09ce427c94b98ece8be683740670892e8472842d0216c523432ac41d4820e10bc467e110e0e96074d03aac0eb0075e076301d980d0832484555817318554c0343d00c046647a8887074b03a681d56075803af03b180eccc73664543205423c811e812b604ae078f01e49919c3bd9115cc8ba0b982ec246ef837e814ae127208ca321911cf049c57618dfa820801044111e044802250257812be076407678be6064188aaf050b82e3c5d848ddf073f321386f721be51bb406f103a083998abe4c8410ddc073120ad0722039d0c15c175e166211ce8dee437ca37680de20741073331bc828431fc86ed01bb80e480734039102d390b3086322c0d0cb658e9a17440ba40ba703d081f841fde0cce06678c764179e87304398a37680ddc06ec0392039d80e44073a18f288b3d8dd42f590c680a16050b8c774165c859846070c56831a022a808dc2f6508290ab618eb0c6e98eacc7500b90179a604a1cc26376852c03cc81f381f5c07da18e331c485eb22f18194c0b7f432c21840bca48b3d0b907a02637e8ab6055582abc0b90c2aa5e7031b4080601720abe41a118d8c1cc11ccc8dda037881bb00df2bf3a0e828dda06f7121e98d421e800fa807e003fb01fe40b901e8018a1b01198a0221980b90317c477f81e681f3e07d807db8c5fc086c14fd4342a34390d108d1743430343c0d12068c0352836a80dbc0691035701b980da812f1052b8c0a1142c0a1707b523d5d2242858118c022ff83b3a864422f72fda0bd505a913470c5ec2f54bda58bcc53f54d28c5da17ac8cb658563172868ba59d10d180c5a278905ea45eb218d06282314743d4817d80bf2127846ef839bc1cfc14fd461b01a151a1c8d1743430343c0d180daa036c01b50218a8a570733219650cb086f103220326c0df2121e585a8285c1e548f274890a2bf80b021d9d05f3243ec8934c51160208aaf32c13010455582abd85543bbd81a4c4ed1dde0eff07830173181a424986152c4ce0bd48c5f089085a754d0c152225e305c817240bda417ac8634185a2267c09a207a603d4820780bec05f916f3049e1218a8a5706ef81cc10e628e664733a4b5c1c6c0e6f073f037680ddc06f106f3030d80e820709037c838bc0cb2865843220326c616a0f2a585e84bc461e48a170793ac1e9196c86a64687835980c982c3410ab819241e56857c066ba299c134e0514433d011f0169e88df093d0cb65862a1a950d4c8d4e43430343c0d1206a906ad835a80da206ac035001ae061c0055c467b9a30849f21969196c8fff05330339819ae8cea05e3819e8194c0ca70332a15f01e5c8b4f44db029ec116c051e42a8253c5546a048c04c7212c40c4c279a139e84e84886013705f981b270793abcb0795c37290dcc8686034481a941af40da617aa11e0850b2f4a9808a2f59196c8aab05578657c2c5430aa461f01881810411588dbc1e681f3e05cc052b8c0a1142c0a1707b523d5d20ac87304399239991bb40ddf037881bb01bf406f91167824ed093c890e02420241c1ef69030020a2299c134e07c64463813a1136c0a7b023921a950d4c9440028f222580d0c0d0f064f8bf210d58125713cd09cf42742443009b8bf32609cc0423d0012784862ab7981bbe07304398a39991cfc0dda037701bc41cec0dff039d01be4175e2f625830a22a982ac58a860ae2f624455011c9118e041445db012e50844b066222c11bd22ef162a17b1220f810762c15491aa44588dec2ebc17ac863417a0a22a815be083b160aa239d165c9235536c818180b440b4610b20568518ac85513495040042f5216a44d1c2fb8134909970587c1001127c84760477023bc08f00f1b03c802018080a04a004a39f1d9372ac0911c569028459f26e54715a1c594dfe38ba175e05e94398a1bb80e4404560b310bd642b001588158c0beb02cb22cb916d688ae237b22cf05db1689932da2d583ae42f59196cafe8090f257382b600dee46f7a1be51bb406ee037881bb00de80714039a037fc0e440745071702ed8179eafd405e3817900bfc8cd7429e011585fb8892f024d012002b82055c420a2555c547c8b3d093206ec46ef237681bbe0dee06ff01cc01d0c2f33446d82ed85f6c12e617cc90fb026e018e9240089da2b450cb645e7a2f1c19ae845617db2fba823a25604475410010bd484d404d5104c85338269c09d0933513bf053a36712f835f69058e5e990a96063709ff85ab28528543052185e3831985a7c1bb839f447940c5016660b52268e5e630bb604b59291849f217a923c09401034481a700d700dbf08f7024ad092c8489136ba25590d0a8d1744b301a180d180550435281b50139e84e8426e027dcadbc140522debe46156c100c537708e797c8a37680e4815e242590dee0398040a4473c119408e88dee437ca37680de2071e039201d041ccc0b1b4e012f4942a60131042684f8e1bdc86f846ed0377c0dd80734071d1f0b854f84bc51b9486e6434301a240d3006a503442a438aff2f1985cb1d758eb0abfa97b415e38eb78758561cc11588c2c1c89221617a60c9828be169c85a5457b8c6790d121051118e2f5917ad82d3d178e83de085c045608e50bd6465b218d0183c2f4b2f29040042f52486009d089cf45f3220dc18362c3a16aca71a0cf4319e08cabcce0800893e4a00824ad092c8489041b023e962a42ebc171e1e8002f4a10511ccc88c75e6b0c1e18cf05e9473321bc40df2487a0de206f9022b08e797920bd682d482b9c587c100109e4841909e108ae029c09e782e290c6865b21714ad2c1051205037aa184c15f2133e04d1079523c9d115c264246f7a1bb80e120a7613cf05d855292f0a196d0cb644478112012bc095f0767811c90b900dee437ca37680de20741073315d68b44a574cb3ac16b016ae1fa614f682ba0bd48685468ba1a180d1806a5036a013a1139e84d62c5f0a6704d38514853d826d82a68544627a65ebe0b188b1742b6178c834301a240da20dca06df8998031e41001136c04e64bdc220b8826c273d13746d2224eeb1f623a2111d175e8b174a9044bbc25e2219f42fd195d46ef8377900dc1cc882b41b441b9458d608320429102f0d36434e234ed0d0c0689034601a940dbc068806d30373d764c30e8a4344bc40c788c7a42f525301299e5ebe1bbe0732074304030abe4162924f238ea29d28d174a729121865b21a105a842e7742960297c0a600eab075701e040f340f9e07cf81f501f5e07d807db03edc132c0a571520015715d2694e94342a1a211a2e8686034481a300dbc06e6036a04bc4278c1112063d23da95c98ba165abc8a9b02a70ba111a4c8d2b434301a300da206e109e3047445bbc0f6a42850f57846d211b15b6e0f6a428503d5d5890ac77165401a18278c06de17260c7a973a23f9d132cb3b617ac8cb6570ba2fd817ee0c37061f018800c420ec603b203c781f5c07e403fb03ff80fe48996052b8b92d10cc14e94433821b80d0a8688468ba1a180d12068c036f01b980da812f109e3049102d008f7657260b2b43d94b60032d4b8dc5c8e9def566586ec972103e1d5c86052659d90a9b5abd2d5e429282a6c0f9888da4812222581bbe0e4605db059886152c3e8693234ad0d0c068c069b01b441b9406e1093b84bc459d893c608e883dd95bbc07b24285014985c428f87443f05859651414940a4c07cc47c3a2a180a702ca242ae21164221238ae127c8bd656eea2ae80ac0056102b101d600f9c07e007e503f3c0fbc8996052b849e11bbe0dfa071d016290b12886606150b5791536054e02a4814981efcacf14693234ad0d0c068c069b01a780dc2063c462b8b7980b4c85a4445b02ef80960048104ab21271121c25fa0e48872546ed01bb80e6007422af911d116db846c96562d6a84cb02f595a582d7b42680134409a40e9a03a701e641e6e07a003d281ea00f3c927856660295c1bbe071107138b6705abc8a9b02a7014940a4c0f2e4795ab6b808d888b616db83ca9150c050156d882aac9f4c24f92162045c162984f18223ab15e150c050156cf05208693234ad0d0c068c0368837280dc213c6031e2444818ae0f2a4543014090a40ad7d4555824b897ac196929d2886e0342a1a211a2e8686034481a300d1c0d26036f01a700dcc06d4093b84bc4278c11210b40259d11e548c5716bfa22d811ae84b004532b2b0929c2819154c14160a4c18e21e572c99444381d580eb20eba475f03b1c1d9c0a5716b82219968c4b5790a4a052603aa23a9942d8b5960cb48d2649a921a180c4c562a17ac8e6b073f05eed3ac20caa09fa065982f52b4e5153e1277469b234dd0d388d3b4a6021a181a1e0689034601a940dbc0dba0344036981b9e13c609f005ebd18f4863c4300058d4182e20900c610cb642e8817481d7e0f1603d081f841fde0ff65493099616960b491110e0e9a075581d601d8c0766132da1d7157640c2a587304120413011e408f4095b078f01e4814aea8c259e6841002088223c089004490225025781d74876407678295d68bc85b155a4b22859182c5e074fa1d450a142d0d43150176814ee464617acaa9446ef839ac1cfc17bb4eb08196559f805fe4607818200c5209ea4597a38591bcc391e17ac8cb64329018480af00cd742d321d090ddc1c9659deac8c046d222588c2cb3b11fce8a5732c12ce143cd01f6014ae2a401372ab39059143d5e0a140f6a56462c5e852b82f595992899f0268013440f4c079e56450b23058bc0f27446d211b11e548896045b014285998050142a32c71870ba37680e60431617ac8cb65517a30f8187e062105f70b2c93bde887e06eda1bb859142c8c162f01c180e1807b2423623dd9116c050a0e100a0796460b2280f64ac5e07bb21428b0ec17a90c788c7a431613c783732373d0d12068c0344034ed631414e013d687084384a37680ddc06ec037e077bd602c295d517c37291b9686e643430343c0d1206a1035281a900d100da609e32a4486932978d2724b1f525e28dca43732373d0d0c06890346034980d100d3b046d2b1882364939011b4846c563b84f18433e88c61b4c86d4434481a300d380d1758c50bb61095017a5231e279e080089cf42149b4886e521b990d0c0689035281a201b4c13c639770400449f2226c0898535a08d8893e48588117058a613c609f004911215e255a09f015422980255a0800893e46d321b510d12068c034e0345c12ac90af102f044c297108da42362226c0898536a0800ac300bd50bd6465b232580c924caa175e0ad602f4a163125b41cca3b5c12784f400377c1c74afea196c8659432c2192495c42aec0abc0abe055f8201c080c0bdf57e70ade16d706ec46ef21bc9307c8dda06ef837981cf60e86039b217685d782b585b5c32d91a0c068119af0599560aa1c8524b040320bd291300b330400424b224ad4dba84280ac18d3685338550829419aa856b0162515de057908bf125c96022bfa829512c385eb22ebc15ac058a4a8a02bbc0bfc8b5b03020b6b84d384f085eb21631162e8ad702b607c0c2ff4a9c0ef7cafc5552449de5768858e15d901f7157a2854e030c053091af48d7b435f235fd2cd48686068781a240d180690069b0351c1adc0d9606e3834780d440694035c036fc0d5008da42362ae2863d4aee00c3014c246bd235ed0d7c8d7f4b3521a181a1e0689034601a401a6c0d47068f01a881acc0694035c036fc0d5008da42362aecc63d44bc51b94868606bd14c295948fbb95cb2b7a8f401def83ee216191af48d7b435f235fd2cd48686068781a240d180690069b0351c1b940d1e0351035980d2806b806df81aa025e208da4236231e956fa893e432d247c008bc2ad744ab229b819b4062602590a6c056ca273e127cab7d48f8018b808bc2ad744ab229b80c4c2b7354d8019452c5c273e56f48526115e87be849f2273d09d084fc04ef01189127e229a127c91f003170117816762ad744ab229b80c4c29b002a82273d0a848a3616fd05504274213810a340a26135f08cf15a52219856a82ae048f7234d90d0c0d7a127381f71170c1616142e07ac46270aba818f48dbf434481af80b0c04420fb92aea159d8ab8123dc84c4069b21a180d1c0d86036f031e9189c04510ae70a8c4593c24f9142e07ac46270695118f48896025881b791b7c86860687834d81b0e095650b4a12e80ba8abde127c8fff1571aab94562a86800978a37290d0c0d8606cd8ac59142e07ac4627085a50b2884b402d705d6955c0ede849f2aba1142e07ac46270aba818f49a54436f236f91b7e8896022801a181a1e0689069b0361c0d7c095650b4a12e80ba8117a46ef8377855ee88660eb7816183ee417a522f496e507332377c0de20df606fd01be4127699aa02392231c2494186054be1f721dbcaab1100f07dc82e08ab60af5cab0c1dbcaadb02e60939c0fb88618144f1d4a956681f71170c06185427065a430c053091af4966a4343018b8ac5432d90e640e862a630afa065b2ab1c2b6015ce0af595d58220010f8082895eb54e105c85571093e469b234dd0d0c0d0f069301a600d22046c54c4892b95592aacc4dce8ddf071d1dcc84332aaf83ee221dd557c2ea83384aa4d0a9c0525029303e390f7caa9603ee218602984a0bf06bd235ed0d7c8d7f43430343c0d12068c069b0351c0d44069403540a9894d847fa8f1645fa8961c4c0865b4aa3d1a6c868606bd2a8a82cd0aa210d288689035f05308545e1f72127c865a42362236954c4089e022702559097c2a2f03ee253dd0c30058646bd259a90d0c0d47036e0372809c086304978832dd089c377924848ddf42f10a5704cb2a2f83992377c1bf49bbe0800893e4236223691134044e29ad093e4858844b046d453303ae01dcc46efa6e78200217a9549a04e84a7482138102e882f04158a93d09b82a394e0504ea04ef944582720a85c27a62a24288b0996052b82f390e60aa3e0e652a2409d11d6004e7aa870274438ad0e2c8dda06ef81bb01c741def3b9905ea426e0317c206a2f9a13fe89fa487da26a8274c17502f4c539024e47b150dd88dde4379237681bbe0de60398039ec1d0c073627f7040042f5223693aac1cbb10512106417ae26be0800892b424b22158106c205e0bd48c4e04d50533863b410010bd4a9c644330a80d0a9c0a9e0978a37290d0c06a506bd0a8142c0aa42e0800a09c0bd5040042f52a784521684cc04cd0266c099c0e9b03bc01e601e6c0f3f03d203d3c0a100877021e01da9132e29e8452382a5c2b1214fb034201730ea5413991a9c868906df831e9189c14fb2c23040042f5219691576055e055f816110a100d7a435f259a90d0c068906cb037281b7e29b418f50fff079783e6c52163eaa1ffe0f1703d101f8829fa85084cf7040042f52a6b51576055e055f83e6c1f7c058846bd21a181b2c0dca0978814200cb4925f4b35218940cca8cee06758b7782928149809c0a212080085ea47ff8a5150998099a04cd813381d360eee03bc03cbc0f300f36079f03cfc0f4487a407a7817c0531c850614c9a153852f4157b414909ce46a72a6200d1212c029f7296203b52142452f42988139d097a08c506a546a721aa10d0c06890346034d80d280dbf06bf849dc11b48c7a42c88588849f233fc153e12f146e52372d1b9e8686068781a301a4c0d7a036f036e81a7608da423621621089c059104ab231d908bc10b10c610997052b8a575153c112f25e3065a4284027390d4a8d4e434301a241b940dbf063d218f1189c06250793282680cca87944675033bc423c068405c7882554e088b3e1ffe290b078b83ea80fe8293842b2816211af4868606e504bc40a109c26525e0508148fa99a80d0c0588549601b783484a46619fe0680054f277f82f521621161ea681148e22c78163486860360a1b780d12063946d3137286e504bc44cd405884587a15993e3c10010a1028f2533d815380a4c266a02c422c3d0acc27c7440ba1a1810ae9ae6127c865a542922e6c0b9c0b9e05cf817400cc80ebe03c401e280f4007d403f001fd80ff2094602530a32119fc054e054f0a33051c0040042f52862417cca78746bd235ed1afe8686068781a300d0a0d8703540273d09d084de10d2881784330a374132ca33e10ee0772450b828581ebc8f6f4a7ea31380d0a8d17434301a300dbc06d44ebb043c02e60295cea541594245c90484b310d8684cb01420517e8c4702b2848b918f494fd48fe06de82f52a2b510cc219d0a7ea1a151a1c8d174d0e81a181a1e068c036f0365c0da8063c45f3230585bbca16850ca8a47054d814940a4c07c943420173050da84ec14418a2600ee495b65167a1bb11bbc8dda06ef81cc10bcc100150fc8d7a46bda1af91afea87a03430343c0d12068c034801a880d2806a81043a11b1113404624214826bc4e74285c0a14077247b7aa1e82ca205884587a159142bc35e91af686be43430343c0d120685069b01b441b6c069406df84310852c3d7936888c4e044f831e924be86de434327c782f52142043120be653c3a1af91afe86890346036fc0d507a6e0bd4a18d0b30268193e3a1a180dbc165918f50df74ddf050850a10c9e3a9b0400449f2a09d11d604760477023bc08f0094f074b83bbc1dfe0f0603c483c6c0f200806020281280128e0996141422198506a8cfe02a70295d359c9c244cd42580032d231e90c7886250b4405971210e86d24677033ac9d2c295d381c24f90cb4a7ed44330a03450188c4702b2853f510ee043a133821a150d108d17452d029780d0c0689034601a381aae0d86036081b5028f09be22cc435ea127c85ea432d29fb90a580a5b052f03e9c1f5c07da0252853f510ee043606872345d1db68d0f03460265c0d2206ae036a02f994fe08a1603da21370914c173014ae57164cf653f60800a7a1138489c204fc6267b133501621161e8566274d0400449f217a90cb48a5b052f01294197e27c302c422c3d0acc27c7434301b7818f4863c4b2e230580da486d4468781a300d5c0dba068b818c1242c205e080085ea434281b45369c10010bd48fff06bd235ed0d7c8d7f43430343c0d12068c0697836581b3e06d10351036fc0d5005e105f3231e90c788c4e060b01828182e09cf44e72293c0a4a052604d7a1004123616fa080085ea467f81a000a9c0a9f13a089dfd43120be653c3a35e90d7c8d7f434301a240d180685034a01aa0139e84e8426f0205d083208da4ee5040042f521621161e856605758306c2968205e080085ea432d219954cf60dca437321a180d120d7a06d3016214da82c3e0bd4852c03ab01e000f3207ce07d383eb80fb40edb50c48265c0b980a5705f329d71142c14eb43da23138439610fb18ed166b42f5235e90d7c8d7f434301a240d18068506df81aa03a5209cf47bd24f4c182e09bb03da231d90f8a8c4e07ab214e0202e8ddf06ef08b3c812410010bd48bd70623815944e34058846bd235ed0d7c8d7f43430343c0d12068c03428351c1b2c06d1036e0371c1a3c0d8706df81aa018ec89cf5069013a1243013d3032881381135426a943182215810ae059c0b7d04005384a1621153e0d7a435f21a180d120685036e01a501b7e08da4236231d9113417ae102f0565246505ea5340a35e92be61afa08ca9bb20b907f761634262f17cd26e8196d0dda06ef81bc40dd80dfa037c8582424f416110bd4857202ba02c684d522f9a1bb40ddf037626ed82e41564892c0dee86fd105a8376237681bdc08ab11cf15e22b21073242f326e20f650cb6452f814c02ae41c2814ec08ab13d7092b424b21001127c88fb023f11f982ec019242dc41001127c848a23ed056605f322bac40bc10010a12267b088709b184cd426a442c422c3d0acc042a102f0a9f0978a37291b9e86860346034981af40d3b046d22c3d089c089a22b906a1035281b78139c8c7a462709af8200224f908ec08ee0477811e0080a04a004a3a69b82b20588849f2311c20909140425a0451934aa49dd1a6c869c434301a241af406de06d31a5582e607ebc3f1224524b440189511e498e423649a4429fa9a1a4d1e9b144623168088f5a68686bd21af92cd48686034481b441b940dbf2c6b040042c422c3d0ad04b8648d299e6080085ea42c422c3d0aca05664cbb16804312a67682f52917443122f9a0cb486884dac259d10d12062c2d3d05ea42c42161129fa9b58460b167482f5219691af486be4b3521a180d1206d106e5036fc18f48c470312964c857382b9882641001127c8fff04070203c08100887022201114088c088e025483a581d340eab03ac01d780ec08ec603b301008080804a1025201421316c22b9317417a90cb48be6460b018b0249a161a0c4a20ab0ccb0d26434a234ad26a48686034481a300da206be0370968186238594823288e792e7a21984c04099602e60984d19fc0a96054d02a7c25e28dca46e5a1a181a1e0d2606ab81ab811ae074952f0a53e5142c09df43a8213904fd4295c4c1c887703a4a9834ae2c807875b4233c142c14f943a829814414c708e1c740e6b3e1705360eba21898ab3497e40e928877075b22658172e25fa42aca0ad852b9e2c84678265c0b9825dd12f5831e91b7c8d0f0356097b029f225e14ad8100c84d504f1867f02a6825e2a5e146e5253e50d0c0d5709e5068606e512f1852b8977849ce3ada0878752a0c480c47074f253e40eb888ae0475237b90df28dda037881d041ccc100c218b05ea52baa291c0a9c0549054b814940a4c07524342026580b9825a245eb896b8226e074952d803a7929f2053812dc2311d2d8c31e91b7c8d0f06c3895101d6c91400b46075c8312026a8ac2c17a91a4c869449a921a180d12060006230351c1a9c09ce4aee04e082f5219694b100749489ba34991a4e86944695a4d490d0c0d0f034481a300da20dca0351035380dc20be6431e218b0182e066544e7218984d7c233c4af294f9450b01d4127841222487d958782f521b791b7e8686034481b440d7c59c624c292be46ef83779167c17a94a648cfe0978a37290dcc86860344834980d4206a5035d035e81b0c06de06d3044dc139e84e843a4a1368134c099712a182f9909b80c17060d826ec0ea08c764753a2858150c052912a203ad90b0c8b0f42e0895281d3c8c4e439904ec04d7a287c42588ca70acd926185cb24e782f5226a80c000602026b03a7929f2059403a921d710a700a560457093110b820b9602c40eb6924d83ad949c8113703a4a265c4a3aa19f074f253e4171c06841259831e91b7e868906a7013a109ac0752452b24e782f52196949aa0684128321a951a9ca4d1034301a241d3c86d106e5036fc172c0be650bf031e90c78862c03a8219954992936e0bd489cf427421368172c24e742a9029580a5207524753a269c136c09bb074f21d4117cc86d1434301b780c788c570232814111c2e870c46ed01bb81bdc0ddb0eb7959e8eb8053303b9a40b21a4c86944695a1a180d12068c0368835380dc2535608ca062503ae222b82af892e011cf14f9450b01d41278485fa0bd486a546a721a180d1206d106df888e85f343a192bd48ddf0220010f890d42ed80bd287304398a39991cce8dda037701bc41bcc0e0e038481be41c5e09e74473a69582ae417a9188c06000623813a10eb886a546a721a180d1215dc034a01d41226e050a03a4a265c115c04650473a1a100df286f105db11b882f522be848bea19f074f291a50b82248646230180009d086a546a721a180d1215dc034a01d4130e0050a11f38749863d24d481b7c8dbf4c380343c0d1207494a7c8361c1a9c099708a0013a10eb884d6045701d490a70052a08dba40310e828e8646ed0377c1bdc0dde116788ea82f52918c18f4923046dfa1808924c17a917fe06000901858891f202e3d223c17a948b28c16060b918c82f5218f12cd40dbf4587a1a24183646e60bd48c7a492fa1b791b7e8686034481b441a9c0be6460d89cf82f5219690d0823ef5202818f12cd406de46df236fd0dc086e143430343c0d120d1603460357c1adc06d106e5034b80d440d6606bb0361c1a9c06b90695885f8139e84e84c3801d41183609bb04d7a1d2529f205864587a56a81d4e89970543014a0481e212c4675019952414054208a5a154116bc092711fd065a52058199519d484b20cb48cdf066d01894144c8b5e0ad505ea432d23058182e062c04e7a1a950d4c8d4e435421a181a1e06890346037281aec0dbf06bf8199518f485864312a1cc82f522f990da286860693061c00e9294f904cb8498c459e584609d805cc11dca1550156c100c43a123a1d0ddc06f103860383c13ac23c6436f236fd0dc28686034481a300da20d4e0695885f8139e987003a8213680e9284650a0305ea463d218f144740626062b8489817cc87504368a14090d0c04da224505ea432d28e4947600c7a431e288e80c4c0cee2a4705ea432d23ffc0dbc8dbe46dfa1a181a1e068903620367c0da20dd606bb0361c0d9c0d4e035f02f99139e8c1b060b82c3d0b0c8b3f02f0a32dc0cf021cc46271147910d88dd447188eab076301d991a7c8998470a22a1063d218f10c4c0c4e47050c7b07db03ff9182c8be546f6a23a429601e641f5c07da45bf040042f522f990da286d4513aa1898200217a9196c8fff02e881748174e075e03c483e9c1fd487fa1150831e90c78a23a031101898189c122605f3252941fbe86d1436921a181a1e06a506bd01a90139ea2ae02702215c0b0c8ac705e5a44c02cb41001127c85ea432d23ffc460a880e02220223809520765020101010094204a4118e031e90c78a23a03130489817cc86d14369236991b4e8686068781a241a2c0d26069f81a941ade06a406b581b980d62187004e7a13a10cca84e044d3813b819d60cef050d0154114768916131d05ea47ff81b791b7c8dbf43430343c0d1206d106bb01b381a9c06be05f32273d1836058650e62163834b2856410a6214d82eb43ffc44cc230107fd22ff917fa1ea116fc8a8418f4863c43130313845ea040042f523ffc1f548bc6080085ea516fa1e64447412260a5282f990da286d250c4a1a181a1e06a5035d035e80d4809cf427428ab809a8226b09c105ea432d2265844cc22aa431f031f818fe0640115901f11458809cf427421350459c8afe10f68ace08008c4e063d21b790d0c068506cb0205d10ac085716fd0d4e4344836fc18f48c4e07f3229580c980baf0242045b915bc48d60b108ac7032602ebc090848d610fe1052134e0a6702742752c28941001139e84e844dd13b982f528a8418f4863c514f0862417cc965c460b918b82f521b7943964722127c85ea432d231e90c788c4e113d288e9182e0c16052d02978094404a504e7a1a950d4c8d4e435421a181a1e0689034601b440d580d760350035fc4462858647ff82e18131c85c202b521350bd4c10010bd48be64368a1b510d0c068c035281ae81af40d1704e7a13a109a80817442b816190b8415aa0a520a560f790400449f2196911dc08ef023c0253c1e3e0405112421b450da48da649e101a181a1e0689035281b780d480d6b03730273d18f4863c511d0189809c090874675a03882f522f99447486de46dfa1a180d120d9606a70273d18340c1b16fd10874675208282f52196918f4863c43130305c0c584cce0c22064c2b3505ea45f32872c18f4863c4313024f90bd4865a45f3218b0182e09cf4352a35390d0c068906e501ae00cca8a5a052d8550849f217a90cb48fff05cd817380ba00664075d83af80f10078a03d001f500fc007f443fb01fe00ff204a6065d032f84382217e05f323dbd43960c7a431e2313818ae0c17062d030581fbc89cf4352a1a991a9c86a843430343c0d12068c034801aa40d580d7606db01a501afe04ea02c3226583b5c1056439821cc51bb406ee0376038381c2e074103a282758439884004200820a82f44041a0231010510f8088d6023301dc9142c554a0b5c15aa080086de46dfa1a180d12068506a70273d09d084de2773040042f521b450da486d443430343c0d1806a506c301b680dbc06c506dd0345c139e84e8463d218f1182e21a9040ba1350434a313e08008429042b826dcad1c1001106e0419164f1dae42eb0d4e090c11e08312026a88ccc21dc29fa87724342a345d142e0a16034301a301ebc8f6f436f01b5018f4863c431210fb857307065161e92600d8904004368a1b510d0c068c0352835e81a2e09cf4587a61d09fec17a921f60be6431e21370eacc17a1178e839e0cb0a1680cb310564930a1cc11bbe0dda073f01d040cb0a1640cb30ddf039903a18abe4313859342f59196c8ca6032a1d5d85eb232d9192c064902ff2194866bc19248ddc2f591cd60e7e032c219650ca8429a196c92614ae4a377c0e608e7e06ed019610cb2874106531a308200224f908100444022301d880eca0e9e43ae2313809e48d57435621a181a1e06d106df04d6863d41b791b7e8686034481b441a9c74a6127c86d146d321a180d120d6f034e047b89234849c0ab88cb6429e012e092dc32d91c568e2f46ed037980e820e67066ba2edc2f4c84640a100796506482a183ca410010bd4899a04cd826780a10832e127c865a443b816191af48d7b435f235fd2cd48686068781a240d180ceb069b035a80d6c0694035c01aa012ac927702362154109d0897a0537a144101c432d90bb205e9439821cc51bb406ee03a081d1419ae853c032486cf88bbc178815ec2dfe29823b7a2a0032da1a6c869c434301a240d4a068806d320d68324817605b5c39ed0e808dda06f301bb00dfc619a1054205e0bd49d6004e7a58bd080089cf490c1d71869b282410d0c0c472add0525106384e68840a487d04d419690d4a8d4e434301a241ad40dbf0ac70a3a844f03138d2a41eb90a143dba10bc58ae0bd486de46dfa1a180d12068503688353829fa0be644dd89cf86a71cbb84db051e8d96100c89310dfa8695a52310d18062c0370863c8840a487caee41da9142c1e52080097af4a7485484270467b0930c8224200426681336139a080085ea44cd81338ac6c37e8cd5432d92b9c15b00b01a46502f4c17a91a6c869c434301a240dbc0da62c6f060e490915b882002236911ae842508c50cab2f290400449f21024081404760477023bc08f0094e077783c18100c040502500251c40de8c9f032718378263049482f52196940aa063c4840818b819dc062c05f321b450da48686068781a940d480d6b035e0365c407004e0102ca21984e7c7f7116fc8aee457f89cf82f521b791b7c8dbf4370a1a181a1e0689034601a401ad40d960368836bc1acc0dc606a701af81b340d2b05f3218240c582038407712614a661dcd8493080dc3e987f7214fc28ee0efca005077d280690b5c202403c2a15d0191c060e45132299814ce077a426e03bdd150c050a0acb855c89319def865b21cc81d0c0cd742ec131e8930a498c1bbe0dfa3da305ae07ff83238170e8a274513215d00a980a6705bf218390ef48bbe05df8137009c80ef742310142808d816750ed11fde443307f8c3fd4078542ba012100c980b7e42c322ef8158e1ff546ef81ca40e587fae196c8732074304a345e7437dd0df88dda03770393c1cae0b5b16df1f7b4ef7a325c0c3406ec432ca376873dc1244195618450240849c8d1e8670829c931d828401a103f5e1f890f8ea14980a4a0efa43bf240911bbe0e860fe727ee83c581e160bd4865a465b22f99306e06d14369236990d0c0d0f034481b781b2e06e6031e25c500cca866c066ba329cb78418243ee8868606cb015d03edc18450c1f024ed27e6554e13b427ee17fc7e960d308699434d21a180d120d160368836fc1afc69563f309f1d4293014941df4877e4fce01e153ef678b23d0e0b560812249e478747e243e3a8526029283be90efc9f8a3f1f0dda03890a4685eb212102de0849e46551b5984331f8882a71f698f8ea14980a4a0efa43bf27dec0f0a9f7f09191f7e82b283c39175e064c22db0bd64ef7a1bc92f968de60655147c8bf5156482f521b780c78978b060b07db43c2c326c5bdc35e80dbc0b0f4f1816e682f523ffc19fe0680054b02a6825e28dca46e5a1b990d0c0d0f034481a940d640d7a0371035ac1b2e06d006d307d2817cc9f4c02d7032383a8296f0464d979c82f522198f1242ff83e5a1f37028883be9090816f0424f2326c1bee86fe451d837681bcc077e439a01d00265c9a8b267f09a6026b026a81df4877a4242019300a70049e4981851882f52219809d089a603010135813540588077d21de90f0a84840326014e03bde92b10a3105ea4f5d87b64132c126146ef837781bf41f0c4978a1b9914ae06890ab22369810cc1ee117cd0a573e050bd64eb087c1c382e16322a289d61056d82c5d0af410520bd4865a4f6281e152ac888660f4387b8417cc86d14369236990d0c0d0f034481a940d740d7a036f01a901ad606e604e7a162118f4863c42b521894210e92260675833bc1476138217fc11774322019301df484d60513a752c27441824132c1ec40930a377c1bbc0dfa052b9ed08ef795648f6281e153c9c8686035281b782ac885ea443307a1cf4dc758432cc77bcf16417a91ffe0cff0978a372d14ae0d0f06cb81b40f55417a91ffe1e2104cb07a9d19fe12f146e5a1b9914ae0d0f03448365c0da00da605f3218243c989d780306172182f5279fd10cc0a570f4d218243be29e870f2721a180d4a06de0a5309cf82f522f990da28686035281ae81af406c806cd81b680dbc06e20274277c53d0e0c7a42c425c4c0ac878e20b580b5603b423c3910fe087b020a249e46ef417a90cb48fff052b878b00f0a9e5105f321b450da48da643430343c0d120d26035901b201b3606de06cb81b400dcc1e5f42d482d583cc88afb2795065a47ff82ded0b7886760bc3065a4baaa18f118f4971309130421d1dee8ceb050b014282e3a876849ab077a83048792d0d0c0d9602ba075d85bdc17a90d4a06ba06bd01b201b3606da036f01b883c6e09cf42742305c1836063a431e22c392e260b560f1296d7832d23ffc10ee07684f182160416ac4f2a2eaa863c450b0316c77bc539029981dcc424f2377cbccc17f90adc10522bc8323e139e8c1a060d8b7b82f522f5c17fc05ea45eb27758132c1e03430102b380c020569027421e151e1c86a64ed70343c0bfc8d6603648289c0b628efa42ea014a822f4930f46ef81948bddc17a93b300a570ef4a764d0d928d0f0353036f809d084d60300026a81df48c7a43bd214e03bda07854a41021f80882105216ac05ac078725a303b4417a914ae1d934364a343c0d4c0dbe0274213580c0009aa077d231e93bae078542d601da129da584629c84b0e10cc09960ed6a2be83b5e1db5052b876603b948ddf0735839f8eb4c1cc822f485e842ea02ef80b609d81436421b253b5c0686068783c391aee0d9606df0311c0b78863a463d22cd857742f59158e05690a8a03c393b5c17fa14ae533224f239ae0f0a8877056701da13b301d9b46ef8295c3b2691774365219101a2c0dae0ece853b4b07c26a80c48301a20589d8f431214ed8978a372914ae06860364016c10b6485d4032211878399045e90bd085d405df016c10d9086c943430343c1b2c0dbe02de22bf863d42f590bfc9d610a8a22c5d158e057102d826ca42de415d82f368c9b2f311d61162f062609e505fe42b7178c84dd08178a41010f808801052135604d6040ba13785f342f593ac217bb432ca2c5d0b188c27060785fe89fb0bd68200221a80870205e0bfc864819af077045ab077188dd0dbf820b08178bd7046c820025ebd29d209ba290f0686034481a940d100da6397709bf0c1d1674322515480d4d0957025807231152c054e054f073c8346c74f6221c4d2e1e340efa4ae925618843c3ffc1fee0ffa03b003c5c0f440faa03f101fd025e28dca437321a180d1206a50344036983a0607c242411d2782002744c2f5410010bd48fff024f237dd1bf486fe46ed0377c1bcc06ec038a01cd00df0071603a0072ec1dce9d0d07eba577c29fa0be644e7a13a109bc57762fd48cb644752551012dc08a702ae26bf119ee1a8b151f0481029c812791bee86fc46fd21bf91bb406ee06ef837981c360741038801c580e801a700ab90cb647ff868d81fee0ffa03b003c5c0f440faa03f101fd025e28dca437321a180d1206a503440369839360fd74e63a12040a72049e46fba1bf11bf486fe4bf5237680ddc0ddf06f30386c0e820710038b01d000ab88cf70d2da192866bc3ffc0f849cb4024f237dd1bf48dda06ef81be034a007f04d21a17a9369097af4a748137809d084d617cd0fff0240012d812d6096a0e50823a81dce9ca602ae26c090e6c8de603791ca38715a37680dd8041442121b4886f721be51bb406f1039a038b8e46c691d1bdc86f8437ca37681bbe06f1039a037e81c5c049e4240012d812d61b020ab90cb64e0b2154412d604b8053b014f012dc1a3c024f237dd0df88dfa46fda1bf91bb406ee06ef81bc41bcc06ec070b8393c0e68074106f38395c0df00732071d81d0019ae8cea0e3022f592fd4865202ff218680cb28c0f030402c59108e5e320b720fff05ad870b01fee0ffa03b003c5c0f440faa03f101fd00f608fd745078691c17ac8fff0e20a170816dc8c9602ff219480cb08611060f014080f729c2b04750ee782f522f591ffe05b645b723258158e05fe4304819480c6206584308814080f72912109e1053f417cc8624246106050cb30bc7179d0fff0e14047505c3c1b3134ea366a127c9244445f8956832d21995244c5622150c09c7140d07414bdba376809200df712770c5a0573059e856d05fe85eb232d91ffe1a3507fb83fe80ec00f1703d103ea80fc407f4028406e2437281be04df306fc037ee8ca6032c232bd0c0805fe4cf6818400ab88cfb0bd60105109205baa17ac9b2e4df501961195e86040dab05fe873da1d011bb40de6037601bf881a42f590ca81b0d0dd605fe839a21cd91bb40de606fb81bc8c3346ea0365c9b5737b90b1b0b510bd6465b23ffc37541bac02ff21cd11cd4873646ed01bb81bcc0dee06fb8381c0e10073c03790127912768414423e0120412d40424042f0247c0f848471032b03e590a480ee74657a19100ce204d904f701ec1134e0a67028a21ac91acc8686068781a140d4c6d220c901b23195f1b0d0c2295648da983ffc374286520dcda19610c326bfe2ac88cb646fd261151bbe0cf7231b0fff0329067b40ab884820b7806e2824f412d8093c8df746fd237681bbe0741037c01c5836d01572350c1f0a10540480024f237dd0df88dfa46ed01bb81bbe074106ff81be00e2c055c47ff86da009728896022c0229c115e07f04773a1ec134a00c4e063d24d482d0006de4a7481a1829b4235a196c8fff04b7823a81dce9b5d467b815182fd407b948ee0fd7865b22eec66bc147928d0372e2f1c37de292c17aa36a61b3736610d0f0d230ddf2061074046f301bf8ab2410010bd494e9040ba6d20243007c407c30be68200253a4102e89ab09d1093e432d217380ba00fde4d2c8f5e83240445833a42f5919540658430885228325051883249b2e869301a9409d089ab0888a261c9a5c45cc5eb444a0376432d919ae848203a0a5b9c24f436590d0c1b22080085ea426b026ac82646c34222c0674499301d110e8a874646ed01bb81bbe0e77037e066a8361e127a19ee195a0cb486884b3a21a240c5c5a7a127698100cad0e7b43a0237681bcc06ec073b81bf80828893b42480247c32b43ffc35ae1afc07eba691d33d81be217ac8cb64d79a186435c08cf706138335d262a2c5e17ac8cb642ff2186835c08cf7066ba1d050e848e8646ed01bb81bbe0df7039e037782060093b4bcd06568bf5019612f96093b473fa1051086006f1071d8b1785eb232d91ffe06660d6383f5d355c874443a2a37680ddc06ec039f0105135101a9d0bfd0fff02d60691d1dce8dee437c237681bbe06ec038a01c900e5c0e7706fd040c00828893b4547a231c0920043005e502d3d0c6406562f290bd64d51817f90c321a9d020a21bb12f968dda0613838dc58bc1868351091e5073fa16310de238ee17ac857a030c82c5d1c6e8e3b46ed01bc40e48072e06fd839fc127686584248021780c240bca169f0bd64bf524f390c90061a0cb30cb647ff833a80a880546067b83e590f7297ea0292043bc1fae94fd04db0273d0d4a8d4e434301a240da20dca06df9107849f232d91ffe0a1f0d2da192819ae854402a3033dc1f2c87b94bf50447421de0fd744ab2149429fa09b6024614338517a4b9450f4313818f49a521655050013af168118f50c7a42ca248a86df4177825cc3ffc16ae0ee74475211d1118e4ace08b40bba097305e00cf30fff05ab016b00fe0921e1dcf059018f50c06428a236b91a2c1ad21a1e1ba612d60a76024f227591bee8dda1c1d1a1f0d1281571345e5592186c19620a8c233a0c92335e345832da093c9303145f0df746fd242b51bb40ddf067d81d04a7fc1c591c5e8ddf06f3037e81cce542612d604b82a0f05ea45eb21969196c8fff064d8295c2fa819af45fb830f80c420ec603fb01ff1305819cc03e62327c0cca85cc0342067b433dc99fd429c01ec90c4c0c7a436f21a180da260061f0e893e4258029d80f648626063d21b790dc08686068b034d80d720956429f19ce8cf5055c838b2377c1bf455920bd48a7a032802f990da28da64c0c01a180d120d2606b781b780d380c7a431301ec933b019ce1f0f19cf46ef81c2813d6889608c983ba924ee14e911b50dfa25871026493b99b482f5214640b9806840c1ba18281834063c436f21a181a6c0d5b0cd9a377c0e2c19b102ae229e8150c0f764258027fd219e88bb0b078eea86fd0545481841cc8097017a61ffe19744cbb066a50d081fd2331e127a1ffe182c0cd2a1a107f543ffc334486841e8d05ca034203ffc0ec00cb647ff834180d020cd743a0a3a191bb40ddf06f7037dc093c998e432803e59090040c20bd4865a47ff82f99306e86d146d32327c303006860344819950fe086a506b781b780d380c7a466f818980f6085250a9d06440773c3ffc0d083fee0bd48bd6432d23ffc32a28bfa03fc83fed0b98195c05f321b450d0c06de063d218f119d60665431283f9d2c548e7e46ef82ed8b1c458a91cf6874046ed037980dd806fe024f224ed0ca018e11f3505ca065b23ffc32568b9b02e8817480ebc07a107f5260b0179c87304399237681bbe06ec06fd0127932761837430497948200217a92f2897bb030483f5917cc89070368a10510a4a0686021201a941af41874102f05ea45eb23ffc31a084d0026903a680f400f46440f060b032100f2e464f8643812768dfa46ef8149420640ed64bee02f990c140c1a031e2465cbd7c49dc2c5c5ebe12ae05b90c0c012490f3c92791bed093e42f5219690a3218374305030680c9c063c4332a1b790dc0866c0343034581a6c0d5b035c863a00a428a7a02a882a18260c0f2a425803cad13fe89564535025dc0a4c15420e248e2746ed0377c1bee18e0093d0539260d091f2f610cb6438b03a1831a4335e080097af4a748149811b489ce42362106429b4889b135f054404b5855c849f217a90cb48fff0c13862850b9c0b9e05cf817401d7607f4465d01fa9316e8609030501830308a063c449da1b79121c068606cb05bc82f522f990da28da6434301a241aae0d7a06c301b680dbc06aa0b78041fd18f487c04bd4213a909d2904704ed041dc3b943ffc3058185e464f861bc313287604b08874982f523ffc310e049e4c22a182417cc86d14c0c01a180d4a0d7a036f018f1311218781faf1881095b07708c42262082c101dc21ffe0fd74328017a917cc86d14c0c01a180d4a0d7a036f018f10a4a14fd0c3a04e8cb254100108740588441b84e88c338eb682f5261911d6c865005f321b450d0c0d26043b9137824f2604049dc55910bd49845430482f990a4a5f720bd498374304818280c1817944b350377c0df0183e0c22812791276984a424001051123e07c8475384438587c555110bc091f076d225a8238c2f591bee86fe46ed037980e6807402f230bd6437621bc91bb40de6073d81cd8bc8c17a90cb48be64368a1b490d0c0d0f036f01b900c788ceb0ca305ea468ba59d10d18060a27890fff0bdda5f2c1bbe06f8038b01cc81d0c17ea024f224ed2f9807600c0785504773c17a90cb48c9f03280199517cc8625094586d1824817b08bf6060242f608fff048f85f307cb417a90cb48cb6464f819950cd80cd74c00019405f3424f9196c8fff0368a36990d0c068906b781a7024ee04b00240812d812d6095642ae214f819f6102605e707c287ff85f303fa41bf92fca8de6030c81d0032c42f591bee86fe46ed037980e68074002ff2186832c41b451b4c86860344835bc0dbc069c0be18c7a82f5237290dcc8686034481b781b4c152f0c7914e4289f0bd6437621bc91bb40de6073d81cd827ec1962127c865a4332a49dc19be0550429f012c04ab439f82f2886190cb10a7b13ff07414743237681bbe0df706ef012790900105229d2273e1174045c0c6106ec46ed037dcab2411304efc10012f4405884415820b8164e5e7a0800841a041b81598189e8a6713bf172142bb0b7b82480414825b117a82de22ef82f28917c0bd10bd64735839f80bfc865843020caf82ff2376839a415e420a417a92f060c7a436f21a181b2c06d10b830be682f525d882eee177946e5a1b991a1e068906cb83698bb3c19692ee219960bd4865a4316033b817cc93a50da50625078722ebc2a0e917a46ef837781bf40e3a0bb3093b8b518be6856b0241c0b148430082905ea432d2182819d60be646d321a240dcc0665431283c39175e04822a0f05ea432d21a102e200be64368a1b491b4c8686068781a240d1c0d26035901ae81af406c8036f0365c0da006e40373031e90c788a5705c785cc519360ceb0328a199519be0cda0b7803be90a48289a0cb48fff0b9022a6c2e2806654312818982e2608a602b5016112b8a0768446ba2ce80bc22dea0cb4971d431296a1832d23c392e280665466f83368144c0efa45d796708b50065a832d2337819b416c614ae16e0063d21b791b7c86860687836581b940d662e0b0c162cbb065a42e6015d00b7896d505bda2ef80cca8c9b0b7803be914d416f50657a19100a4c289a1cfc8ddf0399017645e74326c0c9804840657a12790e808de60dfd05c0449da39691bb437de10ee1da20bc4127342481563843b01318495419692d9416d3031e21b790d0c0d9606e505b54332c3ffc175c5a8a0c9c057416f705ea432d218b0182c060a0332a372d1a1e0d9716f7065a43360189419bc0cda078725aec2cd4063c46df2343c1aec06c902d8815a8b4fc315c18b60ef7465b21730176c145408bd2541d0bd28ddf024001cc11bf4041446ed024ed08cc0e17039201d042a8e843008be8b4f860b0b7b82d8856a8332a33b85bd415d02c241b98332c10010bd4966a0b3a018f10b108b0f436f22b9c0d0c08174368815a05f34100124ee152e420d08da845711b7834481a20a7ec57382f4c37290dcc86860344835e80dbc0da60b2e063c8342a1a210d0c0689036f16768887221bc0d10952e0344852c063d457382f441a152cde1a220c9c183a26b62c3e0908541e0d0c0689036f01b98b32415d0587c35e90d7c86860344837281b7e12f10c790425102f0686034294fd85f32471c6bd4455880dc18285bdc17a90b109373161f05ea469301ae81af408da42c422ffc0b2215aa080085884b222106826601b4617cc862c0ccb05ea42c422c3d0ad48c1608e406ba8200217a90b108b0f482a8106817cc88da460b034ad246818f22c6a18f20e6417a617cc862c0c7905ea432d218b818b4066548418be684dd8be6851b855085d782b7c2db410c02d342f592c4232da17ac8cb6432ca32bd183e0642067b0656832081908657c581c332c1958657c29d82c2c09eb4384a1bb80df807312a13096a04b7812790bd2917c1bf50a572c1f0422165d068402e6040b11bbe0dfa0b04049e8aa0893b84b515c483128c7a831485fe855d815782c24157127608e2e446301bc4ae541d051bb40dee0398102a865b215180cf40cf60281217a12250385e0d0c06890368836fc18f4863c462394b385c70fdb85c707dc83a0a3a191bb40ddf06f703778aa24269c627c2b58971c2f1c18cc2d3a122e16fa29fa04d609d109ab102f065a46ad837280cca8c5e02a009fe8806017a50bd085d8232b0400449f211d811de289a1ccc95c743788231c0df211d20bc405c40bd1073049d68e66824112b6825b054e447544a2832d423a9254c8dee448f8231c1bb406f42555073446ed0e6e897c065a89d8863a895b240c91bbe10304206020fc95341d051d0c8dda06ef837b81bbc54de127c865a42970a1b849f225d88fd417a1285a17a6167c18c20a10139a196c87410747157d881624810ac0415044ab4377c0e1c0e2702870521865b238ad1c5e8dda06f301d041cce0cd742ec05e98675863c832d2356c1b9454f21b941996189c56161b94921f0c79153d1b950c7a492904f08343034982364231c92ec11d12a1008c60829067e19af12c1196d065a4a7da13990d4a86a643430343c1ab60dca0356054ec0cca8536297306de18f506ec46ef237681bbe0e2b08bd212e02ae41ab1209c31ea0904127a196c85c60a82810510900049e4a83a37dd215a8bb706ed02f18983c2bdc09c20466086515150829091f08290bd6465b2281d140c855102a30138419ae85fe42ed12a886878d66842f8217828241ae02a8411d111d488c625650474447522178107e10520d0c1aca0cca8c5e222708ae11d506f9492f05e9823a223a9118e4aca0cb485504a7789fb866ba17605e7418285f3410010dbc8dbf4370a1a180d12068c0342834d80d7c0d2b2a3d066548958be68214846c893b846c85ff8be6840ba443824ee0b0f4215046c86b5a51011a1e0d0e29d30907093d0bd642c5218402c6424f91a6c14f1445d89568376237681bee0730081b049e822a08ea824f2468c8bd432d91bbc924246ef82f181d0c128d22f510fb0c750400421d146683b52285c79341d25142e3a7a080085ea455d815780fb8887728f706a906ad923c862f029b8332c1da1142e1dea1db68a171ead04004433821b840bc4fa4a33c4f0c9e3437dd1bf486fe46ed0377c1bcc073403a081cc80e804fee0800893e4342834d826ae205e0bd493c6027424d490c7889cf43000305c5f3429f8332c38dd1c748e3b46ed0377c0de2073403a081cc81cfe4fee0c30161a0b581f721a6c869c434301a240d4a0da609e304e8831304f082002205d222293ff0d0b11230d0b0c5a17cd08da444d9364837312f18693234a90d0c0d1606e501ae425e215420c600c460c750c170c7905ea4342a1a211a2e8686034481a300d4a06de037301b5009d092f105f32180063d41a150d108d17434301a240d1806de037301b5025e2466e0bd48d2649a921a18188e476e2190205e187631da09a8044c09a084e885eb21bc9289a8de6030d018640e6c17fa0c3005ac08c5858684d504f0849f217a90cb48fff0332a25590c4c04f0463d218e909e489aa022802f9918b42d6a1a1e35ae28ca5192086c205e0b984c1a28ac85cc0a05a50409f9c10010d0a14314213081782f521a94285813c605f3226a8273410510b9806ec46ef237681bbe0df708bd212d824f41bb11bbc924246ed0377c1cf60e86095e117a8a2103b5d0a141db2142c0a170f550d6a46b5a1a181a1e06a5036904f184e7c1a150d108686034481a600d3847ee139e921906af835a814341472135443ee178c4a36283810020cb48685434421a180d120d6f036f01a700dcc11ee097893e883ba228583dd44f94200447c4352c1b491b4e86d44687834580d180d6b03588345c14340817448d051c865b237dd215a8dda03a092f288bd217a51bbe0731438701bb8143c0dff09578121425cc1a61238e4f6a0d0c089b265f0857102f12e21a9f0bd645cb017a50bd092bc430c818682ff4325c2ff41730120c127a17ac8cb644cf8134009a40a2e4290a192897fc2e3c98ec15410c74853623cf068509390817849f24f6827528d36434e21a180d1206a5034413d4834c21a690d0c0d1603428353c139e840042f5213702218126517cd0caa0bfd0be6487d826f84ffc16c10b648cdb175d062417cd05ea430b1314836a0be6834606d4832d21b451b4c8686034481b780dcc108109299133826a081782f524d6825e205884587a31e917fe4d6e0c002f9a0ab88e2b4717237680de212b3037c88ea84ab247b8091224ae15d4205e1a1e0d9716f5040042c422c3d26be8acf0575104b8200224f9098c13864343034980d2c069806bd0470511b485884587a10a8083408174888a345d12f4068c049521b5026be23fe127c85ea4342834d80da20dca04ab24bc426e286944695a4d490d12068c035f01b840b108b0f431e22ffc182c2f9a0800893e48e0a2369116e097a040ba10680830058848f1892a88ea24d289ad411b111b490b1022e01130888c17a90b108b0f4567015d05f3417a9185c0c2b17cd08b712ad089e043b82369153e4ba21a4c8d2b434301a301b9406e12623064a0ce9045e08d906d146d321b510d0c06890346034980d380d1721f10d4e48df08da85eb218d01954132e42ff219280e68865946ed039b861b41a991a1e1ab2139e866548fb86a583430349846d42f59196c8ca706550335d0bfc8e8646ef8e6b865b21bb11bbc8dda06ef81d101d0c491e12d413da0bc42f3a260c0bd64989215800ac20beb02fc1313896d117a892c0e3786178be6896412d982ec931089788c7a893a117a865b245e90bd28ddf0398245dd1bb4064a03a08cd782408127925ea910a0df90e86066ba1cc892cc329c66bc19692506863a426e01b790d0c0d5b06e504074332c2f59133e04d20a2d0bb7232b065a467f90fc86e521b990d0c068903528478109a813a216ac0c4e02b212308657a28f8517c2ebc2cb4345834d42b9c40bc497837cc18d00e44073a2569103242c52377c71d417302586863406fba37e91bf686fe4856a37681bbe06f106f301d0422f4873803a0030d895e42e5c0b148e3b4378837ec0902127a189c31ea234a17a2189c0dbf18f50484256f043a24890cb6432ca19610ce40cf619af05c8024f2468c819431582cb41bb0114e10520dd88dda1c3f0ddb0388010510840083f0a2d04e2057b8432864d018a033a423a91bdc8def437ca37680ddc06f1037601d041bfe0e2e07330105120180cb6424004a4509700bb702ae2151066bc32d909728bcf429e119585db8cd7829c855c890f8c7a8603236a91b5686860687837281b7c47a224a217aa196c85d102e901f840f9487c142f3214a022f840921bbe0bb622f5093e42628261c4ab4377c812442b449dc10010bd4865a46ad81b4417cc90fb030f0484c4ff417a90cb48c3a061d863a890c081783448d4e86ef2377c0bb245ea0d0c35ea233c31ea0de2399a11541052175e492e0bd2912919af0bc70bd10dda0e83065a43548372809d286260ccb104e0d59122605f3218e9243e1b460cca86250ad50b8e056b123b834483538274419d066bc255914fe154208009121102f06ec46ef237681bbe0730074310a78274901e8264845e91bbe0729039602d6c2db4132490ec1a30370c1a1890bc2d58188e058848ce8c7a85ab0162120908d7b46878d8784fd227ed18be11860cb48c5e087da44ac332c356c0da210fb13fd06860dbd045611d5117a42dc2377c3964377820a41a18352c26b827441a94274410010854085713f5042913f7042a08c311ee027d055084ed813a5189e86a9434306da832d21a881b960665429b029a84d7c377c6ef435fd0d1806a809d1093e427f227ed097c11860d0c1a1623dc24ae12f61542102e890f12ad06861b9508174244823e84ab419950d18373e0d0c356e18be05a90c79093e4262026184ab4100110d60439102f063a462f066583448da685eb230388f0c1a691a2c35fa181e19d20800868806a70443040bc16b08ea41b445f342f590ad8058c42c5247180c2017fa21c010ef087c234991a568686034601b441b9406e12225069448ce0b0f85f321a18368c2f590b18858a460381684597c131810ec05ac08d906890d290cb6431a1127831506748344835384e7c39982f4c2ed822f485e946ef81cc51ccc8dde06fd01bb80de20dff037c812e509000414443d811c910bc24ee0bd285da232b0ddf1bf50bd6460f8307833f4216823a42c3d1b7e86890d7d0be646238c7a8274231e91a9c86891b7f0bc719af0ce719af07b2445707f284f5a17a522161c261bbe07160ab90b0f44e7a35fd0d181aa209d227fa22ee8ddf22f50bd642b0015880fbc8bb602f4a44c0597420ec20a433ec66bc377c39942ebc8b741cc81d0c100c0bd30bd64735839f80bfc8caf460f8659828121c211bb4385e0d080bd642f4a1cc10e62873246ed01bb81bbe0734072b839f80cb28caf460f817f90ac00ac616d70400449f2205d12ac842a04c3846c82f523ffc0c02056508a702eac114c85360ce1093e44b3812d033841969144c8646066d913882f5244fd22840586430104e885bb016e833cc15942ca417a91ffe0be6460d816190b8405d60595056a8200224f90888044511ad065a4840843f063d4442c391437290d0c06a5139d044e12ad0da6434486e683a0a3768398419c462b4137030742f1c0c622d3e0d0c06a5139f05ea432d21a15223243be0bd4865a469b243810d0c0c3a061d902785eb2301c0c0c19660a8027ee2102441e08009005127d06890d110400421a105384db89cf837707318377071086ed01bb020a417a90cb49101461d843ed210619960bd4865a463b218f1187406800ccb05ea432d230ec86841001127c90e4040ba11700868046c4858813144ab417a90cb4868543442345d0d0c0689034601b780dcc06d421ab093e4437842bc2162255a0bd4865a469b21a711a768686034481a300dbc0da606e7842040cca86800841818f118b62f9a127c8fae03fb0956849f23ffc1f5407f412ad08da420c84e882f105e885db05e9849f217a90cb490bd04ab23fac197442e60bd4865a43eb032ec17cc8c5b063b218f1153e08da422602268627c261c117611b2098a089711b50df746fd237681bbe07410399040302f4432582ff41001127c85ea432d24248102e845c021a011b1130e04c5054f831e90c78861c062d82f990cc2066212ad0400449f217a90888044503b101d9411ae8be6454f8316c31e424f90cb4894f0254066583400311863d433fc18bc18f2080086d2436a2343c0d180d97068b8414840bc17a910de044c08330415417cc86d14343034981aae06de046b22369153e054c031e227d880c417a91af486be434301a240da2069406df82f9911b48624054f8c7a849da12790920090708290baf0bd3086f02b4058884378817820022ba80b788426161f0d0f1b7d0460102f0be6440ba1b510d18345e188e2c9a1054103246ef837781bf40414449da127910bc047446f721be51bb406f103a083998201804b60bd30c4718ed04144248093b874304030816437781bf40414448f893b837c01cc811d4896f0bd30dda0dd906de18ed0a6a0292055086ef037e81276849e448f8241820a428384fd4150018bc27fe0c4c053613cd062413cd0a0f13bf0cb6438001c581d0c100c02ae2151819ae88ab024082edc25cc400465b437780e1c0711020a22878120c145a102e8956434421a2434e41a081a0e335e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17389 21484 == neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| neg 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| neg 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17389 21484 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| neg 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b65 : f 65 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b78 : f 78 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 113, 120, 131, 153, 155, 157, 168, 193, 207, 208, 213, 249] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| neg 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 157/2=78 by decide, show 157%2=1 by decide] at ek; simp [b78] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b78 : CertH5.Sinz.extAssign p w 78 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (13, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 13 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b56 b60 b65 b76 b77 b78 b84 b96 b103 b104 b106 b124

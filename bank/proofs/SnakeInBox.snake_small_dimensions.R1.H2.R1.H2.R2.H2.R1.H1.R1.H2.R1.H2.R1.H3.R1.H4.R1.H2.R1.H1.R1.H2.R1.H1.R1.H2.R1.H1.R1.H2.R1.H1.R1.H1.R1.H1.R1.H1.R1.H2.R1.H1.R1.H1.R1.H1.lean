import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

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
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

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

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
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
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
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
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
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
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))))) (.fork (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 31337759301641) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 14698127515) (leaf 10671579283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671579275) (leaf 14698143899)) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528088969221) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))))) (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 31338833158153) (leaf 57728185999369))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723179))))) (.fork (.fork (.fork (leaf 59926403964941) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))) (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 1482805) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680279) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983))))) (.fork (.fork (.fork (leaf 135801968418967) (leaf 135802505322663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 94300641405253634983526424) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 35738221912093)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128107132035269)))) (.fork (.fork (leaf 114912455598217) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59929625468997))))) (.fork (.fork (.fork (leaf 59928551661581) (leaf 59929625468941)) (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029271330887) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 122609573945543) (.fork (leaf 114912858267791) (leaf 139639713815582235803861190))))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510599237781) (leaf 134705007206549)))) (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 65426915254343) (leaf 48934106488855)))) (.fork (.fork (leaf 65426915254295) (.fork (leaf 65427317907527) (leaf 52232641372183))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804116164807)))) (.fork (.fork (leaf 118211661586583) (leaf 142057860575698924233867414)) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (leaf 69825498701855)) (.fork (leaf 140202699579599) (.fork (leaf 144476007398866557538582686) (leaf 1843297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332555800657)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 55531981545509)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147497805479605312215908520)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463)))))) (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 149311710749391465442230478)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (leaf 112434676557187077582389332)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 2023543)))) (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383)))) (.fork (.fork (leaf 136905775554793) (leaf 141303956299993)) (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 152334099125940578825339096)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833403)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816731)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 139105067180253)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243663423)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889919) (leaf 154147487882384119948886206)) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4227341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4358443) (.fork (leaf 4227373) (leaf 4243757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227385) (leaf 4276537)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))))) (.fork (.fork (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4473223) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4424085) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4456865) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4555189)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4440509)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4424133) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4538833) (leaf 4407763)) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4538835) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837)))) (.fork (.fork (leaf 4407767) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 13825957966) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 113263388508236)) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 14698528846)) (.fork (leaf 15772270670) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e5511648b1443d722ef10ba58232c19620ab1047987bcc17a237f105c587eac1b920aa90f2885b546da208950b0f89aa6148a09849d54c300414921e550f228216416ca17f9194887d04186a3fd10b94482a618020a490f2a8fb2412de1e450fcc821642ff2329104cf87d042fca1ed50b948319416421fa91a14823cc2c160cb105e8826142c3e163117e882bfa685308010fb982e2c2c56098106e4859c43ca20ab10f058242c1a160af30f79827cc1a56098b0435823142d1216d50b12835127d930a6511648b1443d72174b047982e2c741122c984008226c15361e9b047987bcc3be6160b0ba587e2c2be60cb10558822e46fe20aa111a4c37243ca2098096a4c30043caa176105f48cdc42bde2e8904798582c19620ab105e88594470e20bc70fe38209c1876093b0b9d820ec184e0bfb05438a62414421f410b888318416b20cad0b0a82bfc2ff2163105228587a53133dd10f2a4c62618020891058887d025d130c010524879541716089b1478825bc58a23a0904278224416221f41041d878ec1876093b043d82f1c16f63bd10b2887b4415621729177885fa41b4a08650bd28267c3cbe1e090f4e833c42f113a0985328bbc419620ab10b288ef44178e0827061d85cec12f60a871bf885aa41b9137f18524879543f520c310b948587c148a329096f8c58f41636171b0f79827cc11960d5b1e784fbc610d20dc89778c58f412160b0b0f79877cc11960b5b1e78c5ae43d720963068185bf4137928f1860085c4419221f41041d830ec178e3b71853a8adc618ba1ecc99b8c30042ef234b11038825bc2e220c910fa0820ec187609bb05e3889c477a12671865882ac42fa2327184a88260244e30a4904e882ea414ea1ecc9238c37743da538718b0582ac42ca23bd09038c200458a235b1047987dcc17160adb18a882d6c3be62db185858ecc26b63163d0b0585d2c2cb60ab104b187f0c15f209bd068182ae275633d3104798582c2e960ab1057c87ae269630801044d82a6c3d3608f30f79877cc2c161f8b0af98ecc619620ab104a882d447b213d318400858f43ee6089b056d8c54412b61ef3046587ae42d720a990b4c8260413b209bc9118c246c2e3608f304f98226c15b60d5b1818cb14462a120318f8e82e227fa3160913e84bf4617ea0cac9be8c79743da527d1854e8212277a30a7506e64af463e3a0d8899e8c7ca41b9123d1869a8794a7ba31ff9041a82fe26ba308590b3c497463dc239d18b7a87c3253a309630fe18308c49a13ed184798bb462c160ab09b68c20042e9608cb047987bcc3ee6090b04c087f44196124d18b1e8254c2d4609a31068c26f43da60a9b0f7987b6a4ea309e90af48372256a30b8b0fc58312c11e61ef30ef98596c15360ddb18a8c58f412a609630fe18308c4ca309bd065187b4a54a30da114c04c94611e60baa9128c7f2c15e61e0a9628c58f43f062f609228c200411361e9b0479877cc2c1615f30458820c413013b918f2a859e418f21645069c4f6461b9217d104c04d646123621610b8d4e6463caa1e150bd44c64616ba172890c8c79543f2a1ea50b49830342e5a0b2d0b744ca4649221e549148c27cc2e353c918f7982c6a59230cb90f9087ae249230d150bfc4e246146a1e529448c5c6c147930918526830ec198d3f118600829243c7a0d53067182b8c3dc60b9f06af8e444109226e106244e44618021e55043d831ec3cf60c3b0b1d85cec10761f8705f387d0418a61f71051a8209248233aa11ac04e0463ee609809408c354c7d421e530b2982f8c11260b3293f0c228c12c53be1843d879ec1876173b0bf382f9c60c135e18f4d897863be615f29cf0c24ec102e3ea098f0c78f4167632e10b9d8799c2ef926e18f0482dc43ee233009970c354c10761e3b1e30830ec127608930f738205c16660be30f294bd86188609bc9bb0c31244ec308f10fa04ed86149208490624878241ae2172896b0c23cc2cb53561866e834b24ac30ae10bf08260252c3093b04434c58611e6091a90b0c23cc13e6089b06ad8b0824cc31659052c8a9862efa16390fa0489863e823c61841d878ec1876093b0f738205c60c33ea10b29481862efa1e6104338f884109127a19f508794a7743163d06158226c137a080316d0c580c3e0935a18b7087f84130139a19f5085cd253430d5b0b6a827cc10d53ea18f2a8354c2ee60b7305994ea865a020a669550c29642cb228a09150c24ec14cd3ca184788348259430c010f1e8216418b228a18fa08c2862efa20a1859d85cec3ccd2f218b0482d826e430c3b043349c8618aa17289d90c26f4564308f3044d4cc86100e0a789190c30ec100d3d2185798796a5a430a490f2a825ec2d0e1729062a82a12424308671f10c30ec10f52e218b518258c3e0a165b0479830aa64430c3b04bd4888610923c218b0485ca258433d410b1e4d0864042163c9210c58e42ef938218f1e87d0c1a86177c9010c22343e1a08751be0c2bd4137927c184008226c3d3608f30ef985f2c1ad6179b0af98223413021fc10fda821d41b821ef90b1149b061002163d044687c344982090304c0821d4137924c18b1e87dcc2be608f30ef9835ac2cb61e9b0f868258c12060afd04de48d062cb609629ea0c258c154635418be1826f24a831fd9053c4e5061b3a095294a0c2124189209090bb885ca25c83163d04b18a10415fa09bd048185c743e193c418b1e8211412c63041057e8a1062e3a088c9820c58f4137a0d03055c85ae410ca17989dc0c254c15a616d306e448e0618fe0cdf06e44b60611e60d6a9ac0c78f416861e430bbe4a606175a0a430b86486062e8609430bbe4ba061802087b0403821242cf217b904a18798471021f409a40c59ec49030d3b0b034e2063c7a083b059d830ec2e7608070f33859e42e86177c9580c2bd43e1933018fa088c062e521e3b1680c24ec16f53501840085f7c3d7e09ff11004c4063c7a0d5305618270c3bf215ee9300c20041b5e17af0b378880613020dc90b798d0063de61f8a9200c20043ee60b8b04c0822fc1b91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc30b79857bc5db21ed104b78d9d63fb22d210f42830ec3d0e09870403858ec12760a7906bd82aec2d1a2f210b944fed63caa33b5175a8ac54156230f904584ced63caa089b0f4d823cc3be6160b0af982ac411622ed90b188e3e25d6b1e550b1e8b14412de16450b0f858c41b4608b10b05823cc11d61eeb0b26882d63c5a0a03179ac23f41379373586008a5946f2a08c10b1085b4415a21e211228857bc47aa084f181a82e0c58a2096f0b3c8201c2c0e1e07061d834ec2e76097b0b4387d1c2cf609c715724c0d610023665158a82ac4116239f90b90823cc2fe6091091eace754562a0ab11cfc8b1947eb139d58400829243caa0b831628825bc2cf2080706038581c3c0e0c3b0b1d834ec2e760bbb04bd85bec2d0e0d87052387d1c1a4e0aa70ef38271c2e520b6d06768213414da161d0509823d4123a361505a285f54166a21911a5285ba43cbe08b10f988582c2d0a08f30fac87dcc17e63f5904c0877c4174137958600829243e82083b051d878ec1876163b049d826ec10f615fb04038331c194e1e87046382dec55ca084f110a857bc13a21f2906d4833b4542a271505c18b14412de1679050985d624e2b251505588ac562c160b0b0479877cc15b60b5b1f724945613c239f90fb08d40411e60a31170ac582c1161361585c1821343c3a1652950acd2c413c22450910ac29243caa1ed10b9487ea4402a16311a628d292402b08b10b0582c2c11e61df3047587bac11360adb05ad859347dca0b830426823d42c5a1edd14524fb962c7a095304b182a8c3d4623d89572c29243caa2d650b9485fa410921f690484823a4130a0c0d1a528587c109a08b106d182e0c161609630ef982d6a5acb0a490f2a87fa41b520c4894b2c795413aa1fd51832881625ccb391904584d996118216d11228857bc40e22ed91cfc8b1962de608f30f798596c3db631509832c7954574a08c10b68891442bde3f9917124ae9618021e550fa0820ec14760c3b0b1d857ec2e0e1e871a52822c42c1608f30fb98226c7eb22e250f2a8db1462012ca5865482e22694b0bd10b18826142c3d28a584a982e2c15b63f259be8837225e4b0b1d169c4dc965a9221390b288cb14758a084f0ef48a8943caa0a751b1285b442bde3f991a588b89640e237989b12c30043e823005041d4a8964f8a0b1d1de2828f418ba08dd053a87b34178e0cdd061d82bfc184e0bf50f9649f164b8a3bc5848d85c6c11e609f30fb98342c7eb20ab092e2cbb1414ea178d05fa82bfc7d8b1f1d169c4bb16670a0ac69b62c5d941aca0b589d62c7d943ca92ac585ac877e2658b2e79042782fa449892cc592fc82ac2698b0c550b0f4931618020a490f2a82a74610a15ef0b6887b445f0a0bd5049a85fa42e52097b06bd82dec1876163b049d8331c3d0e1e3b0fa088214180208f50b3082fd4130a0aff0b0f833742c620da30458834b42c1608f30f754be167e0a35851ec28212418f633858b1d85f1c76e13d85860082584410935858600829243e82083b051d878ec1876163b049d821ec118e0a2705bd821242e521f690484833a4155a0c0d10424c2162ef225049042c29d42f193f05860082924198e1ec7061d834ec1076097b0b3d888843e8135058b04821224a0b0a490f2a8e8146df209a90bf4827442e52322104dd4e81618020a490f2a879d42c420ad11ffc85fa42e52097b1802c30ec178e2b709ffcc31244e720c7a9bfcc7dcc2de615f3047987bcc3be6165b0f6d87a6c62a125f98b90822c273f308010fb982b6c130231510b908b7626df30a75054e8b3e42c760c7b056389de42f192cf9959c8292269f316dd056e8d4e271f3161f0b22825ba61f316310b0f8591412de2639176c49de618020a4904248312412c20da90fa08274410760c3b04dd4a5e6149a0c490f638f9e61a76167a973cc77a449720a75193c4e9e613e60d0b05584c9e64d7215ef05588582c11e60b8b044d8fce4741220b904b74fee62c7a095305328f4c411e6174b05d58596c3d7216b904b185bf41a060c23067c826f42daa0a9b063989e624d730ab11a588582c161608f30ef982b6c16b630b8925cc304412de0a75105c4c2e67e723150905cc230c5e713f3985c18bce671d20ac7139cc58ec2f8e2b70959cc36ec2f8e09d105d487b325a730cdd051e4d4e61b921ed30625877cc1bb5313992b08200242730be919cc8a1644eb136399a0082a6a4c731e550b1e8254c3ee616f30af9823cc3de61df30b2d87b6c3d362c5118a88258c2bde0a450b0f8af662d4609a311ecc26f417861ed296ecc22c416b61df305854e7662dba0a3c94ecc254c17160adb1238837225db3080104708378413013ad985e385f1c104e0c3b0b1d85cec1076097b063d82a1c75522988906ccf0843e813f598400827843ec2098093acc29d41b9a0bc70be3830ec2c76083b04bd831ec158e2e5904278304449d2096e972cc29243caa0a9d0bc68a96678b232598bf487fa42e513c598600821241892096113b04e16618e616d4942cc79547f3220598fb28213a7f331e5506088de662eca096e93ccc7bcc3db61ed295ccc21cc3da53399984c8ef424733163b063d4f6663e0e163b06034d666123608f3044d8b1445be1319986c4886663de6098a9f4cc20041236171b0479827cc3ee60d0b133848a661236171b0479827cc11360adb06ad8c54261330bc70be38209c1876163b0b9d820ec12f61687061387e9c18f60ac70543898627233160b0585823cc3be6089b056d82d6c606126199eb4857bc6962207104b78e7a45dd21e550fee832c415620bd104a882d446a0208310fe882bfc2c3e0cad0556857d42c8a17dd062a8261273d31fdd0fd48bba419620bd113b44bba62c160b0b0479877cc15b60b5b18a882e0c71d12ce986c4829a4147924e984618e3a614ea0c9d05264c3a618021679053c8296418721f4093b4c28c415fe0cad0556857d42fb93d698600879545312089910548213c7552096f14348369410ca17a504cf8797c12b216150f4e87d042ff20d09049a8212250d3) (ReplayFast.packedGroup 6 0xb329489c794c1a761de69089c30043c7a0d53067182b8c17de0a530f738779c18760d3b041d8581c702735d10fa04a04e1876093b0403878ec14ce167913f1c7d043cb2177c95f1c219c2ef933e3861d87b9a47c7163b04f34f78e3caa16450f2285dba4bc70953048d823cc15b62f9c90f1c898c146232e30f6e89b8e12a60a5d0b2e8d4e265c7163d0b2e837241716178b047982bcc133609eb047e82d342c860a03051649d8e2c7a1eeb044d8a8741459236386898797a7ac71fd90fa04b58e18022d830bfc87d042e0e1fd9061d85a1c3d092e638faa82554124926638b2e82d341b921e6905164898e12a61ea3052e859743da60ddb0ef98312c40c70a3106e44fe8e2c7a17830421826f411360c9b054d823cc15e61ef3048d827ac3db621a30f51883f243470953041187b4c3dba0b4d15914ea8e2c7a177f18418da0c724617830421826f411360a9b0f4d823cc3de61df30b0587e2c2be623229591c28f42c1a0a2c9191c2004106226cd04c082f84156139238400879542cfe37251792820c42c620a310b0f859144786089b054d87a6c11e61ef30ef98582c3f1615f31366826041562176104f0890b416ca084e91e1c200418021e550b1e85d945c06376d047985fcc2c1617cb05d585e6c4bfa08fd04de8280c52861edb04ed8376c3de609f30ef985bcc1b960c4b04c0825e41b9226cd046082ac43e8216c116c1857bc182a1ef894a1c254c7b0616230f6987b7418ba384306e485e2c10960af304f9827ac15d6164d05164e10e3d520b51055885d8414ea3d7d18fe8797c11821695048887e942da93d8386598254a5b071e55041d828ec1876163b0b8387a1c2ff21ed504c24da0e2c7a091b0479823ac3dd6089b0b26823f4137a0a03051687b7453b930838f2a858f41b460aa30f51830b42c3e16451b018246c11e6089b04de8210c2eca167f0418828c46eda2e038b888d8326c0708010f2a828f418ba0b1d0b8e859fc6e4a083105188a29411e6160b12fe8aff43db61ef30b798f7f413012bfd8f2a8f9346a023dfd8460829d42eca31fc92fec59445c9a176105584c7f618020bcd05e3830ec10761f410b888ffb255fb0cb30f694cbf62c7a08eb0f758226c2c9a09bd0501878b251fb080906b44c3f611e628a4907ec58f412a6084304de82a6c3de61edb1fce4cdf64aba095291bec300c2ce53d7d8f2a85f642f2a0a791e0685a1252fb1edd051e834b42cba0dc906ca87bb41ad13a7d98ee859fc40fa08b10b05823cc3dd6089b056d8cd743cc630bc903ec795412a61651066685dfc6e4a373d185e823cc2c160cb10bb08a374453a16450f228326c1536161f0af782bcc3de60c2305a8823e414561f8b0f6d87b4c1b920d9504424c2f611d61eeb044d859347439373d8600829243caa0da30f518587c2c8a28dd0bb085c441922098d065887d042c16083b0f1d823cc1876093b05e382dec514a0bcd0fd48c642487b0801048d85c6c11e609f30fb9823ac3dd6089b06858593419623a1d066087a8c130208a10b168a77613ba28a498eec20042c7a17830421826f411361e9b0479877cc2c1615f30458832c4198238dd86708260251bb359d0bbf833341162160b047987bac11360adb19aecf574169a3a1c9eaec254c5abb1ea31fce4d57611e6255d856d8fe7272bb080104a985fcc2c160cb104888228468ba0a5d0ba687b4c2c5a16db0579827aa68bb095304ee8372418961df306ed8fe7614ba1ed297cec208c3da5379d847989e762c160cb09dcec2b6c3db608f30f798582c2de6329c9acec79541a9a229d044d87a6c485a08f30ef982d942c1615f304278ca767eb20cb0914eca4743cc6163d047e826f414060c03184ec254c6ac209eb0af582bcc13e6178b0b6d87f6c19ba0cb30b5487b4c1b92391d86ca859ca523b08b10b05823cc11d61eeb0b268798c743b20b50b1e4a876140609bc990ec2004562a2ded05908ffb411620cb106608260477ea3aac9ff6c2f442c62360d0b0f87f643d0a1687061d82f1c58592ded8b1e8e5b4156208b10418858c41462161f1bb6823cc2cb609631f7282a8c3db609bd0f7987f0c18ba16f30af78fd64109e3ad9053a82f326edb08010600829243caa1f7305c5826041b9208c10f948f53272db3c6d0518899b42cb608f30fb982e2c4d99266d9f728376c3be616a906258372278db08010600858f419620cc1155687d04755a08f30b2d8258c7dca0aa30f6d826f43de61fc30b79857bc7eb20859042782fe475b21f070b1d8301c585a16789d56cfcb410012aad8400820ec1876080705e38b0b42cf20a79044c8acb411e63f2d8fb9823ac3dd6272d84c0859345d992b2d8b1e87fcc1256165b04b18368c1546161f04de85f643f860cfd0f2f857bc11a21f99045482aa4133e0ba504e24b0b63d1a0c5d05e6490b61002089b064d82a6c3d3608f3057987bcc3be6160b0b2d827ac3f160ceb0f6d857cc2c9a32cd1366832c4198209811766c228419ba162c9366c200410620a3111a44cb3618020a490f2a89144156208b10460837842c620a3104b78587c1b921f291f268258c1706360d1ea6c7d0414761e3b0b1d824ec3d0e0b7b13908d2927c9b2a8d04a94b93618021e5504a985944159a16cd1fda8dcd416420d8119468226c15361e9b047987bcc3be6160b0b2d87e2c3db615f30558822c45db23f590b18828c412de084f0b0f8372416ca230d05c18258c551b1ea31be84ca363caa2c0d05c18b14412de17651b06822c42c1608f3047587bac2c9a230d0b0f8ac361b460cdd049648c3618021fd9053c8201c3c0e0c3b0b9d85a1c138e1e850b30821326c1b0bd10b188587c3fb21e85053c8f036464216869606cac54156208b105e8858c41462161f16fa8213c7eb21f731dfac5bcc11e61ef30b2d87b6c7dc92df58f2a8d3d413aa1fd505b282594694a096f0b43837841876350104dd857ec2e0e1f2915628274269eb0a491dba8596c11e61f7305c58bb641b92096f0f948d9d276eb0a490b1e8258c7dca0aa30f6d826f43de6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1de704e3836142faa16530b418c92a520f0cdd12a5823cc14ea08eb0f7585934145a2763047a87df4109a27ab04e3820e42e761e07053c4c01e14920d530f728279417ca327b05d78f7ec4f5608391ad54f7ee1a460c590b3c8f6643bf139fb984d8beec64f6086f1555828c41062080105248952c11e61f7305c5823ac3dd6089b056d826041b9226cd0b26823043e52172911bd8343c3d3a2e7a91bdc254c13c20ab10f0582c2c15e61df30fcd82d6c19662c32973dc79542fd23f05066e8cb6c1459327b96288d2ac11360a9b0f4d823cc3de61df30b0587e2c2be6352a97ddc228c3d460aa310dd8b1446956089b054d823cc3de6160b0fc587b6c71360cb090ddc200414921e550b1e878f412a6086f134d826f43efa2fdb0f6982b6c3db60ddb047987bcc3be6160b048d895cc2de60c4b0518830b4106226cd06e4828f413020ab10f9482c7411823f590b948343c18aa0a750bf48fc14109a245b0bbe8219c40b60c3b058a85dcc128e173497edc5ccc5eb608f305c5823ac3dd60adb0b268fb6c2e3609f306858876c146228a490edc90f411613edb9c4582c74713622db066e858b465b708f5192548b6e3c7a0d53066387b1c18760d3b043385f9c3bce3c5b0bbe4bd6e3c7a0d53048d895cc14620c2d0418828f43cba0b1d13008230414ea205b0bbe8916c109a0cc70f63830ec1a7617e70ef38f16e16663ea10b898594a48b70c010f1e820342d062260902dc30043caa0d5304338319c14ce1e67061d858ec1276173b066387a1c102e0b3b042682ccc3e820a5506b0836124d37089b054d823cc3de61ff30b0587e2c3db629731c4dc28c47c9a0dc8984dc2ce42c7a095314758b3ac4a9608f30fb9823ac15b6164d148d87b4c3dba08fd13b14a46e2c7a1e3d04a98354c16a617331c0d824f43efa356b13d582a0c3f460a791ed582cca703708010600858f41aa6166304de8cbf43ffa083113d58260418b208c10b3c8e2043e8208070b0387f6418760d3b183982b9c2fce1de70631879cc7d42081304294b3ae2c7a0953044d823cc589528eb84a98228c3d460aa31ab58226c153608f30f798266c3db61643163987b4a6ad70a490f2a858f412a609bd0fbe89eac10720a7918398201c2e660c3b0f6985a1c15b60ddb06c2823cc3be60c5512b98312c2e520a3119e849eae3c7a177d12c988bcc10cd23ab8ff48cb4a7b57080716d5c30ec2fcd35ab853c8f034150939ab975588aac4a561fee90d5c210c2f0609bc9755c287c1b46212b1d55c58c45557257304798c2f24557288b1c858a8ac715534ab96288d7845db138ab929587abc58a2089b054d87a6c11e61ef30ef98582c3f1615f313a88bb646a5731f30658494ae4a9608f3047587bac7815212b8b1e85d544ea20b8b0bc5888ac10952a2b982582fa44055222b847982bcc13e6165b05158372c6f261e7916d0480ae2c7a34cb048d85c6c11e609f30fb982e2c11d6089b06858593463960da3047e8f52a6397163d136682ac47eb2170f0f4e8d52c2c7a394b0fbe826f415463d4a9a65c28c45e4a254b047982e2c11d6089b056d837242c9a3e4d16a58e52c3efa3d4b866e89d8a5a97163d1aa5c7ff45e69254b8bcd8892a72970c010f1e85df44b260867061d8201c198e0a7906b08c92e14ea084c9125c58f4689609529625c5e6c689708fd14854912e3dba388a9c25c5bb42ce5284b92c58354a60970be912b9823cc617a0da30f518b62c2e36243d04f98342c11612d8b97928ba2c7115258b84338299c1876093b0f738205c62152e8b8524879543e3a170f062e8a2943f521729068a87fa43da232d29c45ca7741479288b8b1e8210c2f0609bd044d82a6c3d3608f30f79877cc2c161f8b0af989d44464631dc9c85cb82c183d290b86598588a62173ea1059987c4c2ca52e0b9a058326c15360af30f79827ac19d63c0b8b26858c45619340b8b1889dca48171e3d04bd82dec6ea60c3b049d8201c14ce1679053c83164484133f385f4828c443e6165b047987dcc17162ed918f9c9b34156121f39f7287b6c3de616f313368bb6415612af384bd8dd4c45e70c3b0fec8cc8259e71e531a79c204c2ef924f38b898914a71e70da304b18596c11e608eb0f7585934561927738f2a82e0c58a2086f0bb282fa462e608f312b9c7fcc2c16297398598200262e7163d04a982b6c617a08a306d187a8c15460c1f0f69826f458e717330fbe8c1cc3fb2083912c94c1ce3caa0d53053c8201c187616870bf38361414aa0b3291d9c58f412a632e3047e82d34137a3a1d0601827ac2bd60af304f985b6c3fb6391d0f694cace792617310403830ec177534b3861d834ec2fce1de718304c2ce196208b1066085aa411a13733840082fa4196208b10660833344c663ee50b6d87b6c13b60af30f79827cc13d616f3057589cb24c67165b04798eab254670d5d04d94c8ce147a1edd04ee8eb4a5867163d1f72823f42c45383386038a0ce2ffa163b06b3480ce109209a51569821ea6fa70c590b3c49f4e12a608eb0f7582b6c2c9a1ed30f51824b26ba70a1b04ae4974e3cb639d385798586c12b931d385238591c1876163b04a387f9c73413ad3987e8596a55a70c3b05234cb4e3caa1f650bb8831242f520c7b0b1d823ea51a71edd0f694c34e2be20d689069c268c132a088497a9cd3e412a537538600825ec16f60c3b049d8201c3c76381296a9c2b6c3da5355393a8828f24aa708f31ca9c246c73b129538439828f262a7163d048d823cc113635409b29c5b2c18561e7904424a94e67c6097a9929c2b544ea2285304b14b14e147a0add13714914e2fc60b329c29c23cc2d15285396b082e2a60a73161051e4814e4bc63f93851e827744dc537938b1e82b544ea209630fc5823f43de60a9b04de4d64e166a1e5292c9c78f45942177d0b3c88c8410cd3e9384a985b2c18560adb0f3c87b4c13461f049149c268c3da53c938b3c829e410722ca09249c20ec3c760b3b061d824ec2e761ee7040b8799c3c7a0d531e308fa8419261f130f2985df417c6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175105584847e199a0ab09f0fc987c2f321e7105624987e592208009d0fc23cc17152a1f84de85c0c3e060a1c9e0fc86ac2c792c1f9e488262a683f08f3048d8fb12703f09530f7582b6c3da61ea30f6e824b26fdf0c010f2a878f42c8a1679053c820e43fb227e29af7c795410ce284b061d85dcc5a4d21ef848d8ff3c3fd92eef8600832442e221f409d77c59741b912aef84038581c18760d3b04bd859ec51de38ef9d3385ca251df0a49192c8795241df3189059d8ecbc455d376f9a9788abc78de398f1ab785cec17ce0a1713d04d5be18020a490f2a85dec114e1ea70536835b42eda0d750bb887d042e5217e91a824f1be14921e550f1e8204c2fc622db1ed785df410ce0a67061d824ec10f6162705bd8a9646d5d3daf9d5785cec124e08a70f53829b46d5e245b0478835d416d936af8b3187f74716d3aaf86a982f9c142e3c5a9157c7954695e1e3c9657c3544156134af841d82cec7e6e3c61061d85cec16e617130f738799c59e53b2f8b9d8799c6b01332f8f7582b6c56ce0a2c9697c3374485d352f8f2a878f45f9e17e904848953c109208130bf1821ec3cf6284b061d85cec2efa17e705f38f91a485f171d067a8f33c17da202f848d8ff3e11e61fea97e7c29243caa1e3d10e78204c2fc621a7142585ca42efa1fe90bb88324c77c20c4890e7c29243caa254f059a87fa46b1d3acf854c87a64142932cf85d287f942da93ccf8b8e8b4e2599f1e3d041d878ec16760c3b049d85cec3dce08170f338fa84629e16531f9b8794c2e2634f296a7ca95c2f11354f850a85b524a9f398f17c782c241091314f90c0878f2429f1e3d043d8e63c1876174304a18af8a549f08010b2d82d6c11e61df30fb982c2c1302083106584c13e3c160ab09027c5b6419b20b9497c7c30044926398f1bb04ee3e4a823c9295c7c79543eca0c4e91c7c284c19e2398f06244d63e3ca62a530b944e63e10f61e7b061d85cec2fce0be713d04da3e5db20cb09347c8e643f0d3a8f84e385cec3c0d328f84a98339415ca16d49647c7b6415b20b949247c20042c7a2ae7058e8a75c17062567060c8286412321697055b87b3c179e092f0b97832bc120217010b9e832f47d8a1e0f0f2a8254c3eca0aed0b8e833743f9e0c5d052e8597472ee1ed3137182b6c2db61fa9047982bcc2c16170b04958266c2eb609eb0f388590c1bc63ef70bb0828c419613ef78f2a893dc10ca1f4f06788284c5d6e0c3b043d87b9c6b260c48927bc29243caa16c50fa7828c4116216510ba687d442c5a094f047a85854796e0c3b04bd88eac2e51397786d987a8c5a6e3f3718c48e9dc516e32371c1b4e9de12a60d950b4a87ecc1b920b8b0bc587e2c11e60af30f7985c2c1256175b06458206c17d61e7106f18282418da16c5050e87d3c11ea0cf105098f2dc7d6f0c3b175bc349c2fce0a6d1f508aade2eda1e5311f182a9a796f16630fee8331c2c4e38b7843683132516f16d505d5823cc5c6d3f3786a9820ec3c760c3b049d87b9c102e0b331f508a49a5a6f0ccd171b823cc2c16099b0b2187ce415613e37853685db25c6f0b8b052587bac15b60bdb18234c8de11e60b8b052587bac1b920a3114be4e0de2e16092b055585d6c3ce20de30b628288c14293bd79ceb8301a57af29c719ebc79542c8a27a69eebc30043e220d110fa04975e13ce39d78b1d87e1a53af08010b1e8d05c70ae2f5713f383064143216190f0c824642d2e0ab70f6782f3c125e172f0657824042e7a285697abc35542cba095306e48277414ba31570f6982b6c11e6160b051883334116131578f518258c2cb608f3052582f6c7dcd3a5786f187b1254af087b0f3d830ec2e7617e705f38915e7d420c529c2bc208c7f2d2857865c8593c14ba23969fcbc254c17160c4b0479877cc2cb60ddb1db348e5e3caa1765158b87a8c3dba09630b2d8597411e60b8b061582f6c1b920d950b3987c143c260b4f0b2285c743f9e08c31e308a71c1a260ccf0bec87c7414f231890f074ac5e12a61ed3056d823cc2c16170b049582aac1756175b0511859744dc60ccd06f18f05c142a16c51f62879c2782f16d50b34822c2682f09530ba58232c11e61ef3056d8256c12c61ea317ce49f9e57ce0a5d11734af9e3d461edd04b18596c2cba08f305c58292c17b60dc906ca8fb9e2ce609ed0518835a24dcf1e390684880ca55cf0a3d0f6e8fe4a45cf0953147387b4c58422d61056d4e39e2d2a16729473c254c11360a9b047987bcc2cb61edb1db3c258c56cf1ea30f694cd9e10021eb9065c87c846acf081104c04959e12a63fa313338b14415361ef30f6d8288c528d26679fa38c49a74cf177106244a99e18020a490bd887ec43f121f369a33c78f410f6167b061d834ec10ce16070bbe820e414f127a78bec829e2774f0a4906a982f947afa1f9e9ed3c795414f230730b0385dcc2fc6291298d3c7a0c2ef921a78f1e825ec16f6177b061d824ec2e761ee705338285c428d2ca78b1e826f42c86089b04798266a614f1f1d051e4829e3c7a08070f03830ec2e76086704e385df412ea084c9e93c204c1ad92d278bf187b9c3ca525278b3c8f6642bf129278bf18794a624f163d04a982974144636471fe38814c3da6083d0b6d8376c47660af30ef9827ac189608fd150e8998a7f8f1edd10f188eca6f8f0c010f2a878f41a320b1906e782cbc3e5e16af043c85d94538f08071a598581a438f0d0904244fb1e3c7a0d5306718844c123e0a530fec8779c49020a789663c58f4123625e3047987b7411fa0b4d13b14fd1e3d46095319be823cc2c160a5d0b2e89b8c3da60a3104588ee741aa2395c94a3cb5746c8d31478f8e8343a428f177d1f23cfa84192616529b23c226c19360a9b047982bcc3de623870b25827ac2fb61f8b0f6d8c11e12a608230f6987b7452fa165d1331837241b2a384a91c3c952c147a1edd10294d61e1a9a39ab144582fa43caa163d0f1e8c01c73f60a7f193d879bc193a2907045182a8c4d3609bd0fbe89eac10720a7904038581c3c0e0c3b069d85cec2d0e) (ReplayFast.packedGroup 6 0x45118b1e87c0c13b25110b488c212476c20d090fa05444610025e1104d882ec414395e1185049b84618da0a1ca708c2e5412d20c6d0589828728c231ef304858847ab42308010b1e82864137a089b064d82a6c3d36165d047982bcc3de61df30ba582aac1756164b0fc5857cc2d7216d506e48eb3c13020aa10f50835a29fc308010b1e8596c12b608f30f798226c119609bd050c87ae2a7c31fab31f0c5b5487c31ea904ae5f78611a20ab0aef0c254c3f560ab30b6a5d7862c7a0953056d87b4c651e1fab0b7e87bcc11961eb8a8f0c58f4764264a0a0f0c23cc15b57ee18b1e8254c157a16bd06b185d8c3ec616d3069b828fc2f7e0bff0fff834f43e7a175304699ae84dec23b8105c585e2c11e60af30ba582aac1756165b21b087ae42d7209630b6a8acfcc9416f61a230825542cba20ef0f3f9f684fac17b618f5c87be4119609790f798581412b60962a1b0c296c82c17d61840085aa492c20c5b047985d2c14d60d6b0f5c822343f820c74a4b0d058415e61f9b2f308588a82c31f4b0f2d96002bcc31fcb0b359198412c6095b0f7993e828cc30ba30b02824143df216b9054c82b2c18ea1df30fb582232b8c3097b05bd830ec12760ca70b938f8da88c37ba13ed087aa47f3e16d50bd587eac41de0af30f79879fc2cd64fa1846585dac3d72088d054c831d2f7433b5f0ba88fb42d74316490b6e9f684e5420a3d36d094682fb43171d1077879fadb4308013f10828f43fe2091b3500823cc3ee632bf04c05268619321fe50662546861a36329f1ecf506863caa0b3505ea8a3bc12f60d7b05bd830ec2c76093b0f738591c170e52a0b950df004b94152a18b4987a9418a60a1305a25728612d20a3cb650d5e043efe714105c19c282c943174b05d585e6c3d7216d5067c8588ae1430c01052482bb4fa422d2f0f3f8d60410ce0a670f33830ec1276173b043d82dec16760c49042498c8611e21771106c5f4862dfe5e210f3f87eb46b02086705338799c1876093b0b9d821ec198e0b7b059d829d45cb17e2190f7828f2bc4308010b8e9bf042dba0a3d048d8346c2e361f1b047982bcc13e61df306a5830ac3fd60c5b0fcd8356c18d61fed05f68258c18d2080904d0821a42c460ba30b6a8ca7c3ef20dd90b825bf06100275c1047985d2c12560a6b06b58286c111a0c750be0825743d521fc1056287ae41b3e345f06b75d70618020a490fb982e2c2e561feb062d8ee043e5240c1043d831ec1876163b041d825ec2df60d27043382a9c2e520a6d18a7835bcf18244c1051e8237418ba54c10fa0823c42eea0b6caa60c5824126216e8a260df0046b3d78c18f2a8225418aa1f950f0f8257c11b21e24a060c2004189208490538833c413e20d9f040e820542dea0ac504c0834ac16560af30f7985eac16d61e5b04158216c2daa088d04b187f041b82162305d1858143df171418600829243c7a22af3c4083124109208f10bb887d042c126a80a320c5bd413017a418f1e821ec3cf60c3b0b9d8219c2fce0be71f508594c50224c41854985df2e8831735058a82ccac8830da30b18832c42c1608f31b295210617161f8b047987bcc2c1616f3040082ac419620831193855e061a9a7e810fe6831742cba0ccd29c08ddbc54bd5381bec08ee047da20b8abec0c29243f522d2f0f3f8d60410ce0a67061d824ec10f60b7b1c775260612362d1f0b8d5460614e20cf105628367afd03770105c1829243c7a165d378087ea4f1020c490bb89aa062e52097b05bd85dec1876093b0b9d87b9c14ce0a173a40cfa843ca608130bf197c02f1031e3d043d879ec731e0c3b0b9d8204c2fc608672f80ceabc2ef96f019dc08eefc17157701b80085974fa0220bf1dc082e2c2f1608f3057985d2c2cb60a5b2c005f4063f527a0104aa87a54152a166905118de7410020d4b062d82e8c12c61e5b04ad82bcc3de61f0b04a5834ac119616b905ec828047c3d7a0185118bdfc3bdd6a018f8d9f0043be60c6b0b6a5880619b2205ea100c2a8413017c01848d82c6c2e3608f30f79827cc18b608cb06ad960062d720963048282e8ae0030d6f1cff882fc12aa08010b2e8ee0468be0b8b06cf823cc2e16092b066282b1417821e709cffc7ea47e7e0a490f2a8791456be3aff0b9449bfe11e61f729d7fc78f42ee20c49043d879ec429e0c3b0b9d8204c2fc608670bbe8c53c755d2f7f8600829243caa1e3d062e8c1fc1ade2ccf0f228ad7c7bae1729068a85dc465a60c490668821ec2cf6214f0fa0830ec1a76081304338581c2efa314f0b1c829e260ff27bf0b6a821ac13e637bf86858847a4f7f33bf1ddfc23cc2c16211e99dfc20043ee60c5b195f826042fa2368f048582c2c3de61df3046582d6c2d720963066c82e8a657f30bf057985aac759e1eb9046587bcc12162cae985fc782c595d20bf979f8fcfe14461dee979fc5de47c7d373f8f708d59a4e7f1f4d04464ecfe2e3a1e7e959fc20042f161f8b057987bcc14b616f305d1833641302165d1d674f8fe100237df06b78ed7c11e6160b0ba58596c19622caf0b5c8258c1a0a0aa105d18260414b60af306794df7e167221df047982e2c7702175105588342c13e6086b0b6a8205468be0d9e90efc582c2e161e4b049582aac17560ab1165785b542ea20d99050a879c42d8938df8b058596c4ebe0cb0906fc5b541562086b04f98342a4ebf0c2d04b14ed7e1716295e95afc2dec12761e3b05338f75c629e240a92afc20042d820d9894afc59747701315f90908d60242bf1f4b046582bcc3de616ab0fd58d53a54bf2d2f0f3f4c97e19e20a130b8485a4c5a9d345f86788284c599e214f1eeb8312240bf3acf04c04fe7e473e16d50f548ee0417162b9f84798ce7e2f36162291cfc5eac7b3f0af30fcd8588a6b3f091b068d87c6c11e60af30ef982e2c3f360c6b1dc085b54182a1622994fc2c6c3e361ef30ef98232c18d61eb9067c85b52613f0c670533858ec12761e870683835e42d092b1f86b587d341a19231f8fa2828527a3f1ea104c04b47e11e609f305c58342c7702)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40c90f1f826f4f8530ab12e14c226cd85308f30b05530a618020a490f2a835042f621fb10fb29e2042f11482985f482bb4af91502986e485acc12d216d4bfe4d0324f9915fc98b1e878fc4702363904de55f2614927ac924e4830ec3ef61ee7212485ca416f6177b049d85cec14ce0a1722e49d7263caa1e3d0fb29d2028b930c010f1e834642e3266c8a4e4c292412f60d270b94829b42ee20b5d212482db419f6093b0b5359b262e0e0dc314c45eb262c7a1fa9296485f3ce5932ceb04de54b26d9927cc8b164c582c3f1647d0be64c79543eca7140b664c5d84e9914cc9840a83722e99340c90b1e878fc137a089b054d823cc3de6160b0fc592a44470140c9a5a487952fe931e5533388e504f6120a753044921243eee17cf0f5f9cd2496931f6510775cd263caa3ac52f2482cd451de097b05bd830ec12760cc70f738299cd291794984ee828c42c5969498f1e8d604109a1e530b298204c2d06177caf24c29249c6271411ac08219c14ce0c3b049d821ec16f60c490424949262ee23c20b124c5954166542498f2a834542ee26848b624c20f4514a1ea305165512612a61ed30b1182b6c11e6179ab424c2d742f51484985f494e22e093604904b15412611320804b024c58f412a60cb30b5493dc412ba16fd0b0d92dc43d7147898b2d8256c11e61ef30fb9923c2e71335813c4054e2612a67e89047985d2c1756165b04b1996249311558999108a3bacb132ed90b7987bcc3db60cb32984526262c7a60f10f5c8f60c2dfa6170bf44c7dcc17162ed927988da3c156208010b54837242fa2166904c0827043d7208cb0f7997784e1115c898600878f43f5a178d0526877d417ea177d0fa0877f42da23ca0b844c7eac3c3663e0b044c254c16be1f53066982fa4651e0bab11cf823cc8a6275e0bd84d8024d1e2500904b185c748611530984a9968243da54309866f82fa4a4127e0905e1914245db155098f7987e2c1b9145098b1e87dcc2be608f30ef985d2c3d360cb90681826f2fc1309532298823cc17565a090f6987b6c3de616f3176c5682612a60c730b6a87aa46ba552098b1e8254c2dfa3d830b1185e6c981308f3044d82b6c4ca164098600829241076097b0b7d87d04a9821728a804d94c42cb56009b478858f412a64f3124f88258ce7e2093d068185ae43e960af30fcd8a42a97e308a905585cfc62c7a3d8330b885bf43d72174b0fa5823cc15e60b8b0b0d973c413d215e90b8e88e0293e3165b04ad823cc3de61f7305c58232c3d7216b920c8827a42bd2238139b893f842cb6095b047987bcc3ee608cb0bb59c5c2b9e3163d04a98258c2dfa52310f5c831cc11961ef329f05a3c62e3a1e3ea478c232ce1e31eb920c885ae2c1e3163d0ba58596cbee316b906818258a9ee3095311cf985c42c46328f065185e6cd6e341e10f6952dc615e61f4ab9b8c20042c7a165b04ad823cc3de61f7305c58232c2ed6238119b385ae43e0609d93b588a602e2e333672f3885ae2c2e3163d04de8ae7c11355e718400858f413321efd152882602cce3095306ce969c2f4e33d9f068d569c67b0649b13138857a4fe622750b138c58f412a66bb1047985d2c17560a1b048d85e6c2cb60a3d04b1825742c4608730f54824f42dfa1ed30b6a832e42db6090505798296c986147b186768219c18760ca6b5d8c254c15b61ed32d58828f41a36171b0f8d82bcc13e61df30b0d8356c18d6095d04b187aa470b149b184a98339415ca0d4905f499ac42da95eb1844687c341b4276b18fe082602ad63373f040059ac612ba17ab05798586ab56309530f698a76410e60a730f548a68412c57cb1863a83432b9630a3d056e85b74ae6174b184a982b742dba28a5047985e6c521568b18f1e942c41aa570b18f3483722a1630ce30b7187db2816308f312a55fcc617165f3184ae823cc14354f318b058ac845de1573184a98a29411e60cb329188ce7ad6634e310fd6829d441de28ef120882932fa6322a11ac0574c6123665311acc534c62c760c66ba98cc3f41ad5553186618294aca6308f32298c7dcc5db1793186008212418421788a498c7eb4149971318fd68dc92a2631e3d05938319c14da177d040987db29c630c0110779c5046b0208670f33830ec2e76087b059d8dd82a463163d0b7e82f0c3d7275e1047985d2a98630cdd05d15d0c61002163d04a9832ccc0620a19045787ae43da641e10ba5580c6b7a216b90ba58232c11e61ef305c58242cf7a247d1a54883722f7a31669065856f461002163d04a98340c120a6ad10f5c85d2c3e9608f3057982e2c1a9616cb047587bac18b60adb0fe587e6c17461ed3069e91b4477020a9504b4859a417b20da13ea851b462cba16a93db08588ad5a308010b1e85bf4aea25f512468837242cba16a91768823cc3ee60981054c8588c3f360af318275234617161f8b047987bcc2c1616f320c857d46152a166905ec8de741a95575184008368415426d5104b489e7411e608eb0f758316c17467d518b1682d342c996d5190278de7413557551840082e2c2f161f8b047982bcc3de6168b06d585bcc409e098105e0880c2bca3163d10688254a9ca31ef3054d5d9461b122c1f051e599461002163d0b2d8796c12b60d5b05ad823cc15e61ef304f9877cc3ee6088b05c58352c13561deb0ff58226c11b60adb04058262c1196171b058587ae42d723941050c96244a922080104a995a44fd226d910f00879242e921ed31647932449fc16d91841e820042c7a28a50f4a82a5418d20c6d30c8824f417b20da1270858646543e163ca0c8dba4410017e9184008203cdd230ab106588270484015691851e825a4591e729104078ee04952316a905585ca46100209531452878043c924fe10f69932462d320a5d3ef05524610020d910558512462fce09e7122b5624612a608d30fd9829cc1b2a09950b4a828f4fa227b112788c58f4a62209bd0f8182764e6217b11840087ac4136216890b9b5cc463e3a5e10a988c20042c7a093d26885f44610020c8922889344617b20b0106d087a84dc21) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5d04b185f0c199a0ab126048582a850b1e550f9b9d2143c8a4c85a242930a2e90b09b73f74956a43ded44858f2a82cd417aa59f8b442c254c2d520ccd3d1c542163caa7805057b9941412360b1b0b8d974c411e61ef304f9826dc1716098b06858791419620ab1268282e241b1208a91f78534163e6e7199053a99862ca0b1e55051e8f60cc20a1f37261482cd4126a5598b082da814bc0a08f32d585781610021ff30b0585a2c15620b891652833343d8208d0b502c2b6c1bb63b9d0479877cc3cd2168b06258b2941b914c058f34832c2e80b0b1d3c028327415ed44058f6082602f00b64b93b5c960e2d00b5d313f74972c2e00b0bfd18d35401618761786b002d36e4136e08650bd2821dc14ee5df9153390fe43d22358104338319c1876163b0bc38591c8bf143f98b5d937e43d755df9843d831ec9bf30c3b0b1d8291c3f0e45f98f528264c104959f9a43c82edcadf217611533821ec18760867367c9e204e7127bb8bb7cc29d4926156f984008d2c4d6f23151056d87b6c1bb608f30f79877cc2c1616f306258ecc2d9f308010b1e975e4136e79793c408a99c2ec20a911a5882bdcd6f2096305118c5443f860adb04de823cc1206160b0535835acd672170cb5bcc20042cb60b5b0479877cc3ee60b8b16d8575e67562176126bcc584454ce0af7043d8dc84e711797998a78219c18ce0c3b0b1d821ec2f0e1647153385d841b720bb9055285f1414ee08770ff2989e412c629d104518c27c2f6d62798b2d8356c16b608f304f9877cc1716086b058585b5415620a9505a88372290f317792acc82bdcd5726eb90f7b9eee4ab5209b718a78219c1876087b265c5eee69b7209b70432821dc142608250fc3858ec3d760c7b0f488a99a9b73314f04338319c1876163b043d85e1c2c8e2a6706dc82ee4154a17c53f5cc29dc174a0876b75cddae42e3a5838bb5cc20042cb64cd9047982f8419c23810b55cd2364f97209b72ad485844fdd21ef6be5cde0e41a9a7881265cca99c2ec254b98b8e992e62c7a4339049e902e412c67339048182b6c5b021f0ca05cc20043cb6095b05ad82bcc3de61df30b3585dac1616088d359cc2ac41b820c74b99cc254c12c60ca3157e50ce610027e390b2d8256c16b608f30f79877cc3ee6176b0585822343e1a0cb10558837042d420980bf1cc254c12c65a3904798582c14360ab10b549e8e61966095cad1cc58f412a6089b056d826f415fa0bc3044687b4c2ed60c730f799c222a8730be11c6e590e654ce34810b3c5e0e6b7b21ef6ac1cc58f412a609630be18208c9fb20ca3048187b4c83c22b1ea7ecc58f412a609bd2f288226c10e63052adecc58f43c7a7881153385d8499b209630be18370c104608a3126885edce5b209b9062c93b64187616870433836142efa0bd10ffe832c4b85209bca76cc7f742e8e0ca706d387b9c3eea1e5305b685f8c3eb972d9a70c858ec94b20867061d826ec2e0e5618a66cc20042cb60b5b0479877cc3ee60b8b058593ea291b349e904db9d564f1022a6733cc9b1641876090705238219c94b2163b06dd87c1c3f0e0dd10be2857e410ee0b7905d2829dc2fb20aa4a6acc2de42bf175598f1e9e20454ce6799362c830ec148e0867252c858ec3f0e0d670be2821dc174a0a77055287a943d06177d069182dd4102617fca52cc78f4180e09e70fdc909663ca616530f418d3cad8b31e3d06a98201c2f0e1ee70fdc85f143ca616530f41821dc2fc608130bbe82e9414ce0a77049d8224c102e0b32b3ccc78f43f3209b9062c821dc174a0a7705528291c2c8e0c3b0b1d87b9c18ce4c410b295566681321ef7053a90a64e33209b724f4956a2e3331e3d05488a99c10f60c7b0b3d830ec2c760d3b043382a9c2c0e1ec70fb6859e414f2084d05fe8260c2ef94299b24c956a4136e382105488219c7c422a66b24ccd6041186086704db830ec10ca0ca7043b8284c3ed9409986a6957a49632358104618219c136e0c3b043285e1c10ee0a13041252c66fa322a670bb082a44fdd209b6be8cc21ec18f60c3b0b1d8219c1b761f071c1083744136e60693f74823cc5db2165b04b18370c2f8650492284538661b761f072b0cc3744100966198f1e8354c2cc61fdd05488a99c10f60c7b053d859ec1876163b049d834ec1776090706e38309c134e1fa70433836ec3e0e0ce70f138581c3d8e1e4d06e8859e414f20c590bbe8d19c3d060983054182cc416f20d1d062685fe410da17230b568274c2fb975e9934785f12abd37881153385d84152209b73f74927a610ca08770509820944bae1e52bf74d3cc4423d5ee98600878f41a320b190b8c85adc139e17cf0517834bc3e5e178137b49d3a458a20a9b0f7995ea43f162750ba74c58f412a6736913a88c94c3f160c4b0f79877cc15360ddb2074c5f0c10462650afb4c59745ea56f698f2a830d4126a1fe91477825ec187609bb0b83837442bf173698b1e8254c82d216513034823cc2c16165b05588258c5db217c3041185bcc2be61ef30ef987b6c3d362650a0b4db9a42cb608f330345b9a614921e5506a98258c1b8617c304118228c49a229890ba785c1c190e0a45061d834ec12f616870bf382bec2d0a1ed5062a829542e520b330bb885d742f516069840087dcc17162ed9279893ea615624da9065855ea658a2089b054d87a6cb75308f30f79877cc2c161f8b0af990ea6100234ab1b4782ac49b532caf0ba88f642ab530c010f2a858f43c7a0d4d0b4e9fd2417060a43062187e0ca65268a9068c85c642d6e17cf0417826f414ea089b0f4d9f8a411e61df30f74830d4126a28ef0b05857cc12f62ed9061d82ac42e0e16510afc5a2a62c7a60a90fbb9cb22a15331892e44582a6fe5228ef2d945fca612f60b7b0bbd830ec1276173b0f738299c142e75c8ad94c58f4fc520a750f1f9cb22a6531e3d06a9825f4158616c30f618270c3fee17df0f5f827fc1b7a087d0419859fc6e4a1fad05f48c9ec15fd7e298b1e930a417d248290b289a8a42f9e09bd044d8d2ac7da16a298b1e9f3242ec2) (ReplayFast.packedGroup 6 0xd270553972d614da0d6cb65ac246c1636171b047987bcc13e61f7305c587fac13160d0b065882ac484ca3b810af8879a43fd94f358b6a85acc12b957358f2a85d94599d473584a98f07c153671e50f7987e2c3db663358b6e82b747e497d35a29a821bc1ade166f0b2785ebc175a4434a29ac7954c26a0aaf051f87ffc189e0b65251a584d62f5a7e34a09adf0a4783d7e35ab1a85e3c3c1e168f221a8263aac6b1e5505b29c8d418321ecf0b97928d6455e3dd6b91ace504f86a17cf221a820baf86b3dd73a1a859fc15be22aeba1ad10d43ebe1ebf1157510d6783e57a5044d560d618861f830521879fc2dae1fcf067b97f22ffab1e3d06a9835f416fa0d63067182b8c3dc6093706078583c195e0c3f05df877fcacaa48d50bd68311417d275d5b96a825fc14863c1f05b78226c15361e9b0529823cc3de61df30f738582c2d161f8b0af9830ec10763dd7052782274e3ca52d518ee5cb5685aa4f54a96ac2ac484ca70b0a16acb14411360a9b0f4d823cc3de61df30b0587e2c2be658d59a5890ea44a9548d585f485eb4c6aa0a4f062296d54eeaa0a6527aad5d5416dd7755b3aa95d56aaaa2eeeb3aac2dbc7f721f1d340256d5612fe089d3a3252d563caa16150fcc87f12c6ab0c452eaa9555463115d5584bf9e55416de3dd72aaac20ec18761ee705295e5563caa7655043282e7c14a609e70b1d87e1cadf20bef0b0a833c410497655bf74952e2acab0da52d2a599561b122ca5053483722b4ab1e550fb287994149e0d5f0ef485eb4f8ab1f1d0bf892d12d8ab0c1306ac8348c2ff9545594779cf92c8ab0d530699828dc2c6e6054b42ac354c12660d33051b981562fee53290bbf5fe563caa61950f1e5be5618020a490f2a8214414a20d97052b85e5c3c8a1f990b0a8949aa72b0be9250a58e563caa1e3d059a824d451de097b05bd830ec127608070f738299c2cf20a790b299c0143ca56195ad4a82cd451de097b05bd85dec1876093b0b9d87b9c14ce59e4ad4ad00547d426de53df2878f410f61ee739f28794c16f6177b060987f8c1276173b053397c02b12b1e3b1cf09b792912b093f0fdf87ebc15220c010524878f43d6a09b5056b823dc11be093f0b5f826fc14820a7d0fd78227cbaca084d066387b1c138e0c3b069d85cec12f617fb0bf3859ec3bce1e0714778fa8410920c490f2982dc4178a17290f048ee42ac2b0a7f0548879ba8c2b09b7054882bdab42b0b6f0548825fa942b1e3d06a982b0c2d861ec304e1834cc1b7a087d041985dfcb02a096ea20ac30ec2fce3ea0ac0ac59fc6e4a1fad057f8e9f417a23aa2a00ac5f9c102e0a17061d824ec2e76087b0f1d85dece7c97be5861d825ec10ce69e539f2c300414920849062487dc416e220d8b6f2c78f410760b3b061d85cec3dce1e672cf2df0943ca569e58f3d85cecc44971e5844d82a6c11e61ef3048d87e2c6aa56ee58b1e8200c46f976e58b3285b52adcb08fd0b1e59b9613be76f90f6f5eb9611e217711f825ab96b9ca0dc8a572c5f2c3f9608f305798346cd4c97ce58f93829b2b9cb0c1505a887be299cb4b450af883724182a7f65068d82c6c15e61ef30fe58262c3df208a905c45fd96147a0add14525bd9670a6089aa7b2c305416a20ab1112887be28ecb168b048d8b29418467744a5b2c30ec1a76083b0b038c3a286cb1e03048182072bacb1e9d0f475b5963d3a0d0ea6b2c7a743e2d75658f4e85cdaaacb0aa30f7a828b28acb08011b478bb64d98a5d30a4b2c79541aa608070503830ec127617e705a38fa84e88176659dd387fbaaccb165b06ad823cc13e6171b3532c28f415ba16dd1452549962d3a0c9d04c75099610021e5104548260419421e88ba32d6694147a091b058d85c6c11e61ef304f98226c2ed60d5b3ad28258aff4b7ba5051e82b742dba28a52bd2c23cccf4b160b050d98e92f74b0d1b0b8d9ae9615e609f30b0d8342cc74b6885055850e9610021e5104548260417e21e88bad2ce7444d8155a59a10919043e1945a584818780c17d959a58b1e8254c15ba16dd3a988eb4c3e1a088d04b18240c15fa0cb327ec55a9645420816b352c300414920d4105a085ec43f6208710638828a42c521e290ffb8583c17020c4105e487f24bf8a0a3d062e96494ae4a169d0f9b8319410ee1e552b7c9b5142c2a0bb6bb92c2bf4111957258f2a85a74172617930f9b87e9418ca0a65053b821dc136e314f04338319c1876163b0bc38591c104a1ed50f5256496a44a0c650532821dc136e762518a78219c18760ca7050985db2ec4b6a2505099c894104a3ea116d585e1ad44b1e55051a9c89614262ab6a912db0943e6d62258f1e8e63cf84b1fe3060997c02d84b7425221285e22e84b1e55061a824d489094425863d858ec154e6e8505b682bdc2f6a088d056e85b74ea615fc58b1e8246c1636171b114c823cc3de609f305db8352c11360adb046585dac1a160d5b04b1957141786733904de557163caa163d04a987b4c13460ca30bdb93f64148a16fd057e8223415ee4ac50b4e87cdc18ca0a65043b826dc2c2a08c336a252b16100248c50f9b832c4a98a08c304db9b316157217a5055082f62a98b1e5536a29fe142c2a09b70432821da918b1e5506328299410ee09b70b0a8230caf096f45856d96ac29e8b09030f865dd165ea60a3caba2c254c15b63e9304ca87b4ab68b1f990be25ad1663a61e54a5a2c3624eca2168b0b6e82b7461f97d45847982e2c1b916d458f2a878f43fba56f905db90614c88a169d0f9b87e9418ca0a65053b821dc136e1e450fcc85f142f0e1f87061d858ec10ce17e704fd8301c1a8e09e71f50820643f721735051c832942efa0c130429591163caa57850f9b93214126a1e450bc4826dc2f4a7a41053b5fe1615222a67321c9e9043f327eb8abc2c79543fba0c890fd28319414ca0a77043b826dc3f321e450be285e1c3f0e0c3b0b1d85f9c13f60c0706a38279c7d4208190fdc8594c194a1734a0c2dd014a10a1f1d21425ba1618ba668505b6829d43ded66858b1e8254c99b2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b06b687bcc2f6a176b044652e76f6da706d05098367ac73b1e550b1e8354c172617933db69beb4e0da0a3d069e8367c18ba165d046e902e412c608a306e1835ccd7d95e9d8400829243caa163d06a99edb4df5a706d051e8358c1a6e0a0f0bdf82ffc3ffe1f3d06b78367c12be0c5d0b54832a42cba08dd34b68284c15621f7f0b058782c121608f3057987bcc3ee60d4b0b65830ac3f96098b0bb587a2413e20bf10ef6826041bb20b0d0f86823042f6a1fc12576877bcb9ca0dc30f31825e4190a0bd13a0e824d41a6a0dd5041a9f07418761ee70b0b8214c13660893059987f9c142e163b0b9d87bec2ef64c1cbe0ec292412f616fb260ec5ba42e51741d8f1e917b4e7da089306c990074187608670bbe85964706678eca00ec79543c7a0d5304038585cf1da16590bbe8299c1276081735f6c2ccc122a09b2b9f6c78f48dda78ed0b2c85df410ce0a67061d824ec3dce08172276517b63caa0a93051c97bb418761ee7042985f54146a0b35298657bb614921e5504bd8291c2e521f9504d251bb6100e1607061d834eca9d94aed8f2a879143f3278ed04038581cfeda0c3b069d82a4ca9db17e70ef3913b67d420852bc76c30043f721679061c87d042d22083b061d85aeafedb1e3d04038301c1876163b04338359cd8aa177cbdb6c20042c7a09530457824042e7a7531367a92bd412360d1b0446823cc15e60adb0b3587b4c10460c74b4b6c58f412a6706d0bb187d8c141e0bff0ba991ed2dcdb1ecf051f971b2ecdb5a6d0f67828fce0d9466d8fe28975c14a55a6d8b1e96eb43e7a0cbd3836549b6562a2a4f0f2882ac2f8db1ff729ca571b612a616a90f2e8a2943da608f30f6d8582c3de60ab12436c5bcc7eb1706d84a987c74df5a6cf50f2e918b47eb16fad848d85c6c11e609f30fb98342c7eb24a90add6c2bb43e3a7ead31d68c3f4123563ad84a98fb14d9ea1e5d0fb082a243da616db0f6d82bcc3de6096b040d8336c17d609f50589831b410397ead8b1e8254c2d7a0d630bb187d8c1a6e0a0f0bdf82ffc3ffe1e7f06b78367c118660ad1f62831742cba16ff0509832743efe58950fd6829d45dde24e9255a99034198d60ad848d970b4d9697f2d8400858f4a25a0a190f0c822bc2e7a5b2ca396c266c2cb6792cad96c7c7495ca5ce521965ccb613160d0b25f882e22865b095324968246c1a3608f3057987e6c514a0b532c965e4b62c860962ac96c59742c45692d8fec8c1ca925b0a3d0b2e9d2c2a25b09533de6908b4f45a1f1d3e66828f47eb21e5d056e918b64f3216f2bd16c58f412a60d3d0f9e8234c985a622d860895732845b091b3f66970b611e61f731fac530b6cf9a164322168fd64ab99442d8fb9833cc11e60af30b0582eac2cb60a5b04b18fb14174616a90f54822c4160a16d4b3e6c227414227cccbde6c266c1b360b9b047987bcc13e61f7304858362c7eb279ccb6e6c254c147a1e5d15cc557363e3a7cccb2e6c7aa470b228a4bce6c2ac4939a08a90b445273610020ab120468794419420980bf66c200412360b1b0b8d823cc3de609f30fb98262c1a160ab120468794411520981065085a22f99b2ca50b548262c15621ef304855533610022c51044d823cc2c1617ad204682ac4172216a937a65033614ea0b8cbfa6c5cdc14ca7b10b7a6c2004a29a091b058d85c6c11e61ef304f987dcc1716089b04c58342c1b922c510bd690234156208690be8826043d82494d20649c5341a1d494d91578bbbae29b1f1d0f4454536889a524d06e482e2c11e6160b050d9d9362f5a63a4ab26c20041b120b89065091012b49b09530f3483774773a2afca926c8abc5dde3189068785eb4c8996c4da046836244332090aaa26c23f4594d644d8b6e8c29a889b2c51044d82a6c3d3608f30f79877cc2c161f8b0af985eb4b1a96f8d8600829243caa0be931868290c3cfe16d7066f878fc2cfe082f063f82b7c3f9e0cf716288226c19360a9b0f4d823cc15e61ef30ef987fcc2c16168b048d8592c3f1615f33f868263c3eca688d043285e94193e0a5f2c4a9e9042f5a34b121d482ac4fe520cf1147785e243f421e090fa085ca411821f2904685a2362f5a34b121d487bbcab52087ea046c5eb419617f0d853295c34b06a5b0d04348af42ae1b470d041e8b2928e1b30a7061e8b292b61b58350b6e8c34c18d22bd0a986dad141349630dbe9a85eb4bbea1e7f0b6b8337c3c7e0c7f0fe7833dc3e3a490d0b2498bd2921b09533b068582c1a1608f304f985c6cdc1b0a3d06598a762ec1b0cb1055896834123626ff210656836147a1e6911c09c836171608f3050d9a212841b0801048d82c6c11e61ef305c58262ca7e9640da20a8794a881b1f7305c5879ac3bd61feb3532831b41636171b0f79827cc13160d0b065882ac4874a26cd11c085b7410d217d104fa85fb2a7eb238131fac21a42fa244050f44577d61002089d3cfa8220419020d910f1b904d2f3eb08013c3a8e504ddea0a810b4087ac413621e8937b28f07addeb6175257a53bd63dce09e7061d858ec120e1f0726ac56bd63d4609a30f1852bd689ea164906a498bd6d9ea171b04f98342c95216cf5851e82b742d520ab1187e8582a89eb0953287a85b3c3ea648f59e0f90ed4113550f5840090dd412360d1b058d85c6c11e60af30f79827cc17161f0b04c58342c1b920cb1055885b74d8e943758400828f42dba0add06e482e2c11e61ff30b0582ac48e6a2f53137182404184608d0b0bac20042c7a08b5065a87af416be0d010f8082c341ad6176b047987bcc12160b1b065882ac4147a1e690b5489002d8eb08693b2887a2418ca1ec104b8511d6980a0a3cbc3ac79542c7a0953055e85af42ec61f6305698203c147e1fff0ba9835bc2eca47b4b3dac28e43f7147b585769b2d4147a16dd062e936d4770263b585c590ed611e6160b050d9b6d6423e095ca6dac32a42d520ab1048587bcc1316176b165287a2418ca1ded06cf82c34142617b5255a8794c7d4217e7040b830ec12760ca70b93972d2956b1ee704f3830ec2c76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163d2b3282b7412c60a3d04d185bf412360b1b047987bcc1a961deb0465831b415727e210f5082f62c0c7163d058d87bcc2ed67724b7d1c58f49fb209bd04b18b584113547a3b7a298b74b74708f3043988d029747163d04a982af42d7a0d6305b185d8c3ec608e3056985b4c1a6e080f050782abc147e17bf05ff87ffc1a7a1f3d0ba98234cc7fa40432f619b28c163a4aa3395185a7494060c4ea551d4a8ce5470a652e5154a8ef946169d2c118313af94768832e51c5a74189d6ca3a2e19928c1b4a442315c75928ed8460a65043285e94189e0d9f04af98c8c1b920b8b0bc587e2c11e60af30f798582c1236179b0b2d8296c2de6096330e19dcf4147963238f949d70c14921e5505769870c147a0c5d0b548597411ba0cdd055887dfc2dfe1e0b0485833c414260af30f799e90cb8c2166b0bb5879fc51de17290446878243f2a0c750bc48230410f60c3b32045b08e87863b810f549670c2d5220dea211c7c749406582384008372417161f8b3ffe823cc3de664a10b4585d2c15560bab0b798288c3d7216b90b6a8eb3c142a09810fa287a842d1143c385c587e2c11e61ef30b799070aeb87171b24c09d6f4f4e145c3b4c19c70ca7f959c384aa99944e8620962b8e1c79543eca61c3bed091b0a8387160b0ba59c3c2bd8717613a6182c74a7fa1e550fb291b0e767e0a492d61cd60410ce0a67061d824ec10f60b7b1477821241892524927185d30ef1066a433aa18313c62721e110fb985bcc3cfe08f30f79824ac3f160dc9062e87aa41952165d056287dfc6b020c9d06cf829d410ce166705768284c18760d3b065387c9cb96975438b4e831745db21f730b79823cc3de6092b0fc5837243d520ca90b2e94604158a1f7f06cf8284cf48616110f3f5e90e6b020a7523d85a90e3eaa1739176c87dcc2de608f30f798582c2f96179b0b2d87e2c1396096306e485aa42cba16230f7c825e4c0871e0504585010ed006658306d28299410ca17a506278367c12be4b830bb085a74aff94b83b4c185a74f482733d052487ca4fe520cf126c1ca3bc2e521e090bc45960eb1060c4f2a419fa0cd30716dd051e85c6c7d3209f31bdf9e9c2fd072b8f0b4e9ea0c11e6091b051e96ff471be7ee0bd41c7dcc17160dc92a0187bcc1196176b0f5c85ae4e9061e7f206496ff2e9075eb104005520e2ec2169d2241d2ff4f9917883b2988e54ab107463d38815a20e10025a3d3481823cc3ee60c5b368187bcc3d561fab058d8256c2daa0a3d04b18277414d20ba306c48362c13e60ccb0f5c988042d716d0384008262c11960b8906c487ae42d720bc11e8f5a40e2d16091b16745c40e18224a031dc082e2cfffa08f30b4585d2c15560bab325082e243d7216d5051188c7a940708012a0187bcc2de6098b046582e241b1216b90b388f47aa8071fab04ad8258c3d5274310b6a5a00e163a50030f8e8ae3aa00773fd29fe9000e97fa7140bffec2e2c11e6174b0f5c9d5442d7157fd853282194189e7f9506cf56ff6189e6ca125fedfca451dd73fdbed094ff63e3a0c4eb1fec79541ade72bd062782d94fdfa3dd7041d878ec16760c3b049d85cec3dce08170f338c53c2d3a75c8bf7ed5bf4163a76fd04618ecfaedfb63953e6455bf6e1fa58fcb37ec21ec6e421e3d043d859ec3cf6398f061d834ec2e7617e70b0382f9c7d421679053c9c0142ca544fd8600899843c7958fda47e85a74f99148fd8b4e98e52e1fb4e7d29be93df451de7f7d85bd824ec14ce314ea7becc53c10ce0a670f33830ec1276173b043d82dec1676687ca9bec230c3cfe51bd12a987dcabafb0c0105248e084153a086705338799c1876093b0b9d821ec16f60b3b1477905f62e5208490624858244ec14e7d8f2a8230c629e1e7f04338319c14ce1e67061d858ec1276173b043d87bec16f60b3b14779b6f41baa16450f0f901f4a37a687d8b4e9cf94e37a6ca124de8367a80fb0c01052487dcc2de608f30f798246c2cb61f8b051e8258c770208dd06d187ca42dfe17292a6085a746ec16dbdaade85a74e7c975bd85a88e9e2ab7b0d9f30de946f42d3a6ca138de926f6174a095eb8deda444180151bdaa1c82002c37b1f730b79823cc3de6092b0fc58ee043d520ca90f6285a7411320c4904788ba02e57b0c890f8e9d2f48c7a723d06e487e2c3de6486cba5ed18f4a67a723d06e482e2c2f161f8b047982bcc3de6160b0bcd8596c14b616f304b19dcf619ba0ba3040082ac4811a211f0fe88c9c42c45733db1da83722a67b0a3d048d823cc1716723d1dc05b4f6a27a0dc905c587e2c11e61ef30b0585a2c2de6493d8558959348119513dbb1e828f4eca2171b0434827cc1a16408cbb1ec29a43cd26c4cb31ec228413e9463d8b6e857c4fc415a3d84b4831a4eca14a3d9ad082002e47b1f293c6e548f684b20a78b11ec298c2d59423d8f2a878f41aa6166304bd835ec16f6177b061d858ec1276173b0bb387b9c2c8e0b87050b8fa8418a60a1304fe85f8c168a0cc305998220c10aa16a4b5eec230c136d4bdd84618365ae7bb0a75047f54f763caa17650b2750f763caa17650f375777618b2085915305377615ba1ed2baeec923c185d55dd8fd690332cbbb49dd06a9517763c7a0d53067182b8c14a549dd866387b1c18760d3b0bf38779c7d4216530f2987c4c48a556dd850987f12cdbb08f30ef551b7617660962bd6ec29e414720c3913f152b763dce4b650ef354b761ac21f40b16ec254c3da60adb0f6d823cc3de60a9b1628983c4a4625e50bc6ec254cfe5a0da506aa829943f4a0c652aae8234c16a6775cb7aec29fc11861e6ebbaec20042c7a1f1d257282b74147a6fad050c878642e7a5ce50b2e9e9c2fabb1e231519575763c7a1e7d04be858dcf8d9555dbcae83064155e706cbcaec2924ecda0a0d044e82844dcda0aed2f4e82e0cf6da706d06b1834dc141e17bf05ff87ffc1ade314f25ce8219c18ce0a670b33830ec2c76093b069d8329c2c2e0d1705bd8205c3e4e17291f50829b43caa7b6d38368257c18ba16a90fca82ac4c73a) (ReplayFast.packedGroup 6 0xa490f2a878f4bb1608510528858dc14ae179706788585494962a572e599692c3dce09e7061d858ec1a4e086705b387e1c154e0a250412835642efa6a4b0f219992c64be0c490bc4829b42e4a1f6d053a82a341bae0d83266c89f82cc971e55049a8370c2ff15a4ba3599a92e2e3a1ed6a525c79543c7a1693044982a4c2e3a1ed72bc5830ec10f61787065387b9c8ae60a25041282cd41ab208a50f2985df43f12166706c6834ecf9ca1f6cabc5c78f41aa608670bf39c04c2efa358105998279c1ab2092304ba8a0cabb17430b0f2a8354c2d260a933185833c4b9160dd30af7858542e3a167f2b458a3bc12f67ad3061d822942f0e0824ab45c7f74cee64573063d830ec2c760d27055382e9c14da176d3df187db2b9170a490f2a878f48b266f0b2339858548ae60c3b04bd8219c2e52177d0f04835642f12268f05125bc2e3caa1e3d0b31830d451de097b3f94830ec2f0e1767051294c2e3bfa0cc2b185c267c92e5430b8f2a9242c3ede099f152b9df8cfbe67e73061d9f1cc3dce0d3506295242e14921e550f1e8354c8fe616c304e1836f410fa15ef3bf1833c42c2a6ff3061d825ecfbe61729063d879ec3f2a1e090b1d85cecbdda1f8705f387d64144a0c53044c825641a6a0ab936b985d2c2c3e08f30f2e8fa4adfe71663043d85d9c3dce67732a9851fce3caa45933bf18a95cfbe60c3b0f738314c1a6a57b2bef9c300414921e55041d825ec148e71bd0b9487e543c1209a53c98975cae3e70c010524879543c7a0d5305ce87e74186e0bf7059785afc2bfe17ff0fc787a7c2cbe09ef05098585419e2176d065382a9c3d4e0c3b0b1d85cec10760a4704338279c188e0a2506ac825642efa1f4105498342412726152bbb9c5c7414ea0adeb3b9c29242f120c490f0488c0463114b738f1e8354c10ce17e70bbe87a4c16655d73843087d02dae70c01041d85a1c3e821e390b42515ce10f617870bc48229410494973a1399f9cc51de0b7b3e989fca2fce77fc918af9e9cadce70c5f068f833c4adc6171d052f519ce2e3a1eeebd39d0324438e4e30b539c30043c7a0bb5044f833c43ed942738b8e8327af8e70a490f2a8a95cefc657b30f738579c1876093b04bd8361c148e17e705a385ca47d421f950f0485cd43d4a161505a255ece14921e5505298314c847a17d5051a8fa842e526b45040b87824127617890f5282e1c19e20b44b2d9c78f412ce1ee70b0b91acc11260a933b598205c12760a670bbe8d6041ab217fcbb59c354c7d422a33059951ace18a60a531f5095a946b014ab3848382c1c18760d3b0f738305c48ad5cb38b8387c1c1876163b2248552ce2e3a098eb259d1ccc3de60a8b05a58232c17d60c1b054d87ae42d72163d0b7e826f42e060ad90f6c820f49e2147338fd58256c3db6096334e998ccc11e64932b199c58f412a6174b307887ae42dfa593305a9831cc10e65a1127b8564ce55fa0952b499c21cc55f94933b2e68254ae26708010b1e8306414321619048c85a5c156e1ecf05e7878bc125e172f0657824042e7a0ab90ba587d2c119608f3057987bcc15b61f0b06958586c3f361f5b0fd58256c12c660332819c7c743c1d60338f2a832243eca5dd30f3896f4c10ca17a50fa78333c8b266dd2ade9c254c1966095d0f698378c14460c730b628857abba74dd336e9c5c743f9d4dd3bce9821942f4a1f4f22c98333af3a769d30f2e964b2d3a7095306118305470b21ed2b0e9c20042c7a42d3050c858642d9e1e2f055c99b4ebec67e52a369c7b4484917ad384bd82dec1876093b043d878ec63121f88a169c7954f02664d306d287d94728258d32a895934eeaa660d30b4e92c4ab1a709530fa98334c191e0a6530495834efea616bf3da95fd4e18024f530ba09ed4a9ea7675322a98237cf6a567538f1e835f4f6a74b5304ce8377c92254b53b1a9830fc3bfe4912b1a9d754c139e0d2f24895754ed2a608e505ef9244aeaa709770efb99a94aa254553b4a985d7c157e4912b4a9d2c4c1912394138299244ac2a70c530bea82692fca709530ba58232c11e61ef3058d9b832cca70c0105248284c19e20ced065382a9c2d4e0c3b0b1d824ec12f61ebb063d833ec51de1729062485e24732208210fd087a42e0a7080104a9833942dca0b570bef87d243ea60cd33049821942f4a0b1f0bcf9164c19be65930b2d8256c11e61ef30fb98226c2ed625d11a1082602cb27769304b15164edd2631893fca8d60410ce0a67061d824ec10f60b7b2f49ca3bce3796e93859d8ecbcb1297693867895b8c19be72930479835aceb4a25d113e05ca4e1002163d0445877ac3fd6089b06369d69416d61f6b0579877cc1296161b056582574144617c334f15824e2c7a328f05d587eac10d608f30f79827cc113675e104658356cbee209bca589ce50492260c8f05328ca3c17561fab047987bcc3ee66d02aa89cd664147a09531ec198b74b74629d8a489c254cbc260a651acc828f47b0647a2af09c58f4acca09632a098246c16363599047987bcc2f4a1deb0ff58226c15b608cb3f7192f8c18da09bd0b6e91692a8270953051e832cc5ea578138b248352416925f6333715c04e10ce17e71ac089e8280270ced3d218fadc194d6fe3863d93f8e2c760aa6bbf1c7954166a28ef15298314af7c70a750fae56f8e2d2617090f5252f8e1002163d048d8346c446208f305798222c3bd61feb044d82b6c12960c6d3f719a78e137a30410f018240c14020a09040e5fb8e2c7a0953049e82f0ccac61ed2ab71c83bc96c566e3ab7c820042c7a5665367a8258c12360d1b0b8d823cc15e609f30fb98352c1136094b068582ac4811a1e51182082604127a16fd0fe89159281c7089b056d8fb92bec7174b0465823cc3de60adb058d8256cf6c76dcd04b156d8e41de0cf125b1dfe546b0208670533830ec1276087b05bd8a3bc189175638b849068464bd656384a9959948dba4a62acb1c300414921e3d068c87c643d2e0dcf05678233c14260cf1061285e1c3f0e4663861d858ec12f60c7b26c15298e1002))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010b1e822d4196a0b0cb57dc5e542e694afb85bd8902c12760a671c1050beec89a0dc8be7dd5ac4a9f55cfb9b478bb643cd247d0ba7dc3274455d54fb85d6993ee1486545aa27dc29e489fa1678ac7dc30ec10ce314ea47dd46f4952170fba51e8b292a1f70cc10468583ee1002163d064083644172209bd2e14822c2aef70b0505ca59dee11e61ef3058d9a992b6f7160b048d911d296f70b8b047987fcc2c16091b0558828f411a20a5d17a95d5ee11360a9b047987bcc2c160bab0fc5902342daa166906e4585eef99a6d3ca0bdc22748e697e7b852e85974bca20ddd06e45d9ee2f5a4a7aab3dcc4e4da05667b847987bcc3ee6089b0bb59256a94f70be919479916cca620baaa13dce08441422eeeae3dd46f492b56c7b8600878f499b64fdb066f82eb4ad761f59061c828e42fb217ef0bc2966ecf3760c8f0ef497b6c100e0c070b03830ec2c760d3b041d8219c3f0e1de70fa085df43efa1e5929ad823cc1756328f06329faec163d79bb9477946eab3770c010f1e85f9c50260816a8ddcfa842d3a31e136ad5faee7d420c13042987c942de20c24ab5dc79543c7a0d53053c8201c180e0a070b03830ec2c76093b069d820ec1b0e0a47043385f9c3f0e1e1705a3859ec3bce453b05f483114ce763ea13ced8224c15260b330bbe92bacebb5673b858f9acec191e169d38de5acee113a0a1106328ca3c17561fab0435823cc3de609f30fb98262c1a16493ca29dc79543dd20b3505ea830d451de0c8f06228227414225a3b058f82d1418ca0aa51947827c463321faaad1dc78f41aa6443b0fcc960ec11260a93059985df495d609231408828942cda09b2a21dc23bcd076583b850991bb2d0771e3d06a98224c15260b330bbe92bacfaba6fdb851185b7a9fb76cdb0647877a42f5a5edb04038581c18760d3b0bf38779c7d420c9d14088794c538e17e325b95d76e122a16590fe282c942e6979db8f2a8354c8dda1fe30599821542e6a0dc50b525fb6e193a5a5aaf6dc59e467ae0a7926ad85fbc3eb20c39051c82c7c2f0a2ca106328ca3c11de0bab047987f0ca6b56cdb94779436a99b70c010f1e825ec16f60c3b049d8201c3c760a673d6e859e2a1b71e3d2ead820ec3c760b3b061d824ec2e7608070f738205c3cce0a79051c85df43d3a2810a9adc58f411363ba11710826f2bab71e9d36adde904e3794d5b8f1e859e414f230e90b2c828e46141595b8bf392dcc89d9495baad282002e2b7089b13e0823cc2dea0d6b0f865796e3caa163d0b22879142fde08ef0b519e96e3f8609bcad2ddba4c5dde30e9256e8201c538e0c3b044982a4c95d67012a62dce504ff49745b8af687c32a8b70b39322dc254cc3a60b1d29cd8272411ca0b5704bb85b3c139e175f06ef85f7c187e1f5306699634cc1260da5043282c7cb6c6171d066f54e6ee266394120f59886c2f4a6685274d5366e1a761f26bacdca584108d559b8f1e8598c18f6167b152b9e9042c760d3b054982a9c3ece51310afe8330add3735913e0d53a6eadf2771b06e482e2c2f161f8b0625823cc15e61ef30ef987fcc2c16174b0b2d8282c15360ddb04b18fb94b135449b8b1e8af6412a5589b840090234156208d10500827043c620d05055c57c6e3d4e173b062353c6e2e3a0adebb8dc254cb6361e0b05798586cf4715b1ba04682ac42fa20c3104008254cd10a0cb3050d8974c11e609630fb99a46c13820980bc8dd6d8cc6160d1eb48dc254c1966095d1ae98586c11e60af306a582b6c3c161f4b0f699023415720ca30be882f62d4370a3120468582c56422b14b10dd3cc4afd5421b86518258af8371fcd12475706e3d460962b60dd9774abb94c1b8beb9d06e1462408caa0dc2bc41049641b86008cc041491781b8f8e87cdab0371f1d05475a06e12a6756b1e9887ae411e616990b2d983c412c60a230611977aaafd765eb04a99d5ac7a621eb9047985a642cb660f104b18288c7b065debaf28831cca3c14debaad497ba2ebd70c993ab587ae2cbd747893f749c124156159eb8f8e8243ad3d71e55061a8a3bc2f8a500504bd507ae2c921f293259836941aaa0a65043285e94b9d546eb8f2a82f54186a600536a252bae3c7a0d53043385f9c2efa16130599573aeadf2496ab675c79543c7a166323f9833c4adc6169305499bc2c8ed60c3b043d85e1c2ece1ee722b985e24146a08a50f2994c2c1849476b8524878f412f608670b9485df43c121789063d9e9042c7615fd0553944c2ead7174b0465823cc3de6089b056d8256c62a1496bb8f99d9acd556606b044787e7c1abe1e5f0f2b9b9caecd70c010524879541a820b410bd8821c42c521ff70b0782e041882087705db85854142608250bc387e1c1876163b0f5d831ec13ce2a67380987a42c0d70a4906a987f74d55651ab0f72827941bca08df0b1f85f4c151e171f06788284c104a178704238311c1876093b0b9d8291c1a4e17a70f5396f8c14da1f6d0bb69ddcc3eb951ab8600829243c7a4aab0f5a82b5c113e1e8f0509833c4d4e60ca7233182a9ad5575963048752aae3caa6ecb05278213c112e0b0f0f878284c2c2a652b0b498224c1526171d04c795e2c18760ca706d38259c2c2e4f2b049d8205cba554f2b8f1e8354c3fba17270533829b42efa358106ac825d47a4e6c550bfe87acc3eb95d2b86a982cccaa56165d06c7554ae164676b2b295c300414921e550f1e92accb966642b059a824d418a61ee704f3830ec2c76083b04bd8219c3f0e172905b49a72cbdda0a250b78859743e820d8f0f1c824e416f2177d0691877e2c85754b30600829243caa6e93235987b9c13ce15e70ef3830ec2c76093b069d825ec10ce17e70fc382d1c3d8e17291ac08fa843f2a1735052285c3cc8820b8f34e5828942de2165d0fa08363c17ea55dcb4e5c30043c7a0d5904ac85df43e821f09049c97bb2dd971e550f1e8354c89960ce3057187b8c166e0bbd063e82e7c17de77e30b0a833c4104a6ff30fc3830ec2c760c7b3ef95132e919668cb050998c2ad1970a13052b5232e1802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69170ef99e15c3d3633f2ab6bc254c99ae09632d7a8a2943da608f30b6d822ac17560af30b32836acaef616d4a66bc256c1ab678971d6987bcc13e678570655821ac132a76e4a86bc254c19665e16a06bc596c3db61e9b1f725bd5e2c160d0b0585823cc13e61df3056d85c6c16b67b62a5abc201c2c0e0c3b069d820ec12f6167b2f495b55e3d8609c3043e820cccaaf177f389882bfaf2af1e3d06a98338c2dc61ee305b782fbce7ba0b9f06b697c6c96a94e57aebe833c4153e76f90b4f5195e18021e3d041d8219c16ce1f410bbe8e084101a163906c15715e18160a0b047982bcc1236165b0b6d9ed8af0af0801045882ac42e421e30b82bd5e5c1001505785d283512c0af080127cb826043ce208a9166253e5e10020a0123cb55e5e116250fb065851e5e100209812dcbc2b043d820ab0a5cbc58f412c63ee5224d90d9417457d978b1e903a412a56d97843d963eccdf975978b188e3caab2f163d04a98246c2e3608f304f98226c15b60d5b20748258a832f449b04b15fa5e3d8e3e79254b5ba5e1236171b0479827cc11360adb06ad8fb92b52f171d3a325aa5e17066f8ca54bdeb9418917297a7288b142a52f16f3054d99c5a852f0813116d5f25e18021e3d0526831341aea09750efa82fd45141789786ad88a446465689786008331c3d8e0c3b069d820ec2cf608490624879844ec177178fb98226cce2f2c512c8b51c5e2c7a091b04798226cae8a1603179a54c5e163a4c5ab18bc254c6ba625d304799b09c5aa54d1785248354c3dca0de5067796d142e3d5917989c9916ad22f09530fb985bcc11e61ef30b2d87b6cbacd5e17b30b82574147a161b05798346acc2f5f3114ec5185e3d2a0995137197cc451494a17a40b832fc17fe0a1f1ec19f05ed54e09530fc58312c3de61df30b798376c7eb21ed304d196a1a902f163d04a99179c157a0d3d0f9e85d4c974653e705c587e2c11e61ef30b0585bcc7eb24a912dbd9ccf2a7cf6ca726f3823cc1336164305089579a9bcf1f731fac9579ec89a723d399e5179eeace59e6bcf3d599453a159e7a0f38f78c15de3d83355394b9c12a541e7b7738ad4418466aa6b773c20042c7a0953068082cf4117a081f36b38283418464ce72973c2e2c189608f30ef98596c1bb65d66a673dad9c147a0c5d046e9dd9c18ca60870b058792c2f960a1b239682e641446095d0b549810cb9c97767bd439d99c11e617610b059859ccccd6b6784a98246c2e3608f304f982b6c1ab65d67b61387b4adacf1e3f050896c1aeacf163d3f5382cf4117a69670508985d2d2cf6e67058d87bcc1b361642b0b3c5be4182a08b1061883722dccf164330438266aeccf7ccd3b1e83722cccf0c010f1e8254c2c16168b0f2585f2c12560bab0b6a825a414e60c9506e489b8c3da6085f0f94832a42d520d3f0f6d8262411621ef304f882f44140a1631053a878acf83a5ce50b9f8351418760dc3044c82e6415da1fad04dd8201c178e0ca704b382b1418f217cd04f1828e413a217fd0b1085df411da166726cd829b2fd4f5aa705c587e2c11e61ef30b058286c2de63f593b2656a9eb94e6aa784a99b29c147a0add0f698ee743cd27326ae53dc29cd94f091b058d85c6c11e61ef304f987dcc13160d0b2453cfd648c0d70a78f2e90beaa14f095320fd8fd643ee616f3047987bcc1756091b0fc587b6c147a53270f6983774e64f723d06e454c9e12a61e5d281450c9e1002163d0f40828643c3209190b4b832bc120217010b9e832f4d58e4e2706228590cedf60a110b24913d2dc4f09950f825389ee70e44273a139a91c11aa0a1105589489c111a1f51063a5489e188a0a1105589e9c4119a088cb613c5e1413460962ba13c208c14220c7504465109e12a61fcf31238228cad8e1ed30b998308c129e53dd33e3831943f4a1f4f3f6d8333acf8f7bc70411830baf78f0c010f2a8254ce80e0c450bb08370c3e660ab3066287d3c2c2a1f990b3c8201c180e0c3b0b1d820ec120e1f070402877e42ca216d105bc822c43e820bd1349655b1e12a60bb30f51827d4ac0e76fab563c254c170673873aa387b4c848e628705069d31c14225a86ba63c30043caa08a304d182d3ca7ba314f04338319c1876163b0b5d8201c2e0e1e873523831943f4a0a230fa78333c1b86094f0b0a87e642f2a17d9040285ee41b0a08210bd085a42ea8f095305a98308c129e0823312398a1c3caa4a4706e19a91c18ca1f4f18a7858543f320867061d85c1c100a1651050882ac2d48f0a113a035291e2f0a0ba3067a9f2c2c48f0c4504b15091e12a61ed32ac398a1c629e0c670533858ec12761e8706839411c12c60b550b395411e3caa08a304d182d3c188a0a113d3893394811a17790fd282f441af20ccf0bca82612e70f1e5504a982e142c8a1e4504b182d3c129e0c2311495561e12a60b5305d98258c3f0a1622b4c3c254c3ee616f3047987bcc12361edb051e832cc9bb94e87afb4828f2ed0f08010b1e822d4196a0d0cbd43cf60cde895a87b6038235414ca6b072243828f2c50f08c30fe750a1e8cda0a530f73830ec10760a470433913f42d4944878b1e97c1c141a4087059e822f48e5a608784799a992810f644d391e9504abe0f5b07238387f3cc89a0add38369504a8e0f4af52b328258ab60f61750f1f5ac1e2c7a091b058d85c6c11e61ef304f982e2c3fd6089b0bb58366c1a160d5b04b1823f4a20e08bd337d8590aa20f163d2f03832f495ea1642af03c58f4137a0c0305019c81aac0f15f10b6e830728c0f0801254890234156263f506e45c81e9522408d06e4821a43cd20c1cae03c2b74ddc96c07a803907ece80f0801048083114a27a723d06e482e2c96f608f323b25401e1002163d0f5e834043e020c45289e9cfec12360b1b0b8d823cc3de609f3399689002e7f76a652a09823cc2d162ca4befdc20042c7a0a190b0c8593c108a08b8b2fddfbece3ca7efb044d82a6c11e61ef30b4587e2ccca941fb8622985eafdf70b3904228b144c8b54efb8422993eaedf70dc906229c8f2cdf7) (ReplayFast.packedGroup 6 0xc0106248a5e410f6167b0f3a830ec1a766cef841d87b1c3e820bf50626593bed8f60daea277df9ec147978ef857985f6ab1df0c011550878f291df169d05099d58c81dd60ef976c9516a81df559b06245fdbe12a632cf0b4a93dbe18461ed2bbb7c2eb42e3a4db6b3b7c30043c7a1741068c87c64196e09cf0be7834bc155e16af2f3785a74121e1de920d783274105d456f8524879541aa6097b0bf3989242e51516f8524825ec148e7a2f0b94579be3caa0be90bd69916c805e1761176c8243c6ff21f6506a7937ac10ca17a504679aaac19e269eb2417531be2f0e0c47061d85cec1a4e1ea72e5a561be3e3a7faeb437c2a6c3de61f8b0f6d95ebac0df56af04a9501be15ba255cbfd7cb14414ca65fb0f4d89784627157af84a998cd4e3c947af851e82b74972d5baf846a829942f5e0daf06b78593c2cde086f05d6966bc805d4dafb2268b14aeb5f1783042182974bca231533947566be175a0a4306d7835bc2c9e166f20bd506be175a1e11277d57abe3caa0b7304498594aed5f0b751e9355abeab2e5839051e8596c15ba355cb557d22bc3ca54aaf8400858f4196a16b50f8e85eb4a15d5caf99978254ad95f7f2f0644877a4895d54af8f2285914e25d44afb4b3830443cc65a86b457dc04c915f17e3214b5c2be1822513ca857d9134405e16dd32975fcbe2d1e1e9d22415bcbe3caa0a0d052185ebc2eca0be925979f4bc188a752ea597c2c74113a168f2c7e95cd47bad7d2f8bb099bec1ad6677b0bb55d4bedace58fd0b47594be2be217eca297c2eac18d608f30ef987c6cd4c9712f8f2a824d41baa45e6a097c326411897e2f864a8cb3abc5f171d2b32960e29c5f1fc304b18308c3d460aa32f285e8be3c120aa4ad17c21942f4a71f2a517c300410923c5904b0828ecf85f0c0d0b1d8231ad85f3d2104b1530be14da1f6cba17c7b7cff9e09deb217c58f412a609bd2f2896e8c1135482f8f2a825943c2a75e90624500be3e3a44cebfe7c3534dd355fcf8afa98f3adf9f1f730b79857cc11e61ef30ef99035af79f08670f039af3e18021e3d053c977742cf163cf8f2a9b06cabba1e3504ea87f54198e0ac70f63830ec2c760d3b043385f9c122e1e170ef397b3c17ba7aceaf67d9b3c1aa56ecf8ff98582ce0ad76cfb50d9f514cf4966cf859985f8caa557acf8f1e87c4c1ae61f930bd18d3caa59f1f730b79857cc11e61ef30ef98596c3db61e9b3267df65c12c544cfafa79565c10464e86b467d2f743dad48cfb14782c3ae19f4f4f0b4b97d3cc51e0896bfa7dbd3cbe9f0c8934c75bd3ec51e404ea7a7dc63cdf1e5a8f0fbe9a63ca69d7b4fba329a61c94796b4f90cc8256a969f091b1d0f9b29aa69f0a8f0fc78293c109e0d8f20279553c2ec24c5aaaa7c79542eca6e4f374b9e25c147a09631225830b4178608f314738582c6e656e4f85c79493ca1ae16492e2b9bd5c3cba16a93c2b82ac4d22e51bca927c79541aa6098f046187eb4a4ca7c97066382b1c45b60c3b0b1d8274c16460b150bf185f9c3c2e76b2a027d39dc1a1d7f8f8b2d97e3efd1e0952b7c7da63c3c1d4f8f848d8346c1636171b047982bcc3de609f305c5879ac3fd60c5b056d82f6c1a56166b0fcd85dac1b360d0b06ad9dbec980a4326b4c7d435c931f1649391e5c63e2c7a0c89314785cf4b51d7e8f84b193a3c19665448a747c254c16a608733d38828f28d1f0dc906189c15ab51f3d833d3895124e51f0add051e54a3e3d3a4592b147d923ca91e4c5abe47c3004107616870fa087f641b09548fac7b94992c91f530f2d078eb14c76e708f273b8365ae11f0801059c9435c2c920ca90b54879743d525c5737ab822c4156217212c7b87b5c1186757737ca54c3e18020a490f2a83504168217b10fd8858a43c521ff70b0782edc3eca560f0fc4821ec187608672707826dc9b6e7389057b5383e3caa1e4536cb5583e2ec2545b3352992e48c295a0f85248354ce7ee68f705ce87e7416fe3ac531db82004a1ae1649065485aa43cba1ea92e2b9bd5c11620ab120eb85c84b1ee0a7f053a87954deba5bf7059a9d5dc3d3e0cf1391256fdeaaee0cf13abb87a7ae7ef1e5506e78237c3fbe163f067798edc3eca51f7273b82ebacbef50d70b2485aa43cba5c5737ab9075c116151f78f2a87914100250d70b24832a42d521e5d0f549715cdeae08b1055885c84b1ee0adf3abb85c7c19e21f99268b85e1c3f0e0c3b0b1d8219c180e38210b3c563ded30e51bcb47bc30043c7a45770f5a82ed4758a63b7040083174a1ae1649065485aa43cba1ea92e2b9bd5c11620ab10b909d5dc113e0cf105b6955dcab120ca6babbd5994be6d557786249bf8c16d945778600879543c7a75b7068c82c64145e0d4f31db87d94c4ee1e4f273bd874c5db21f730b79823cc3de6091b0b2d87b6c12c66dcd286b589de3caa1e450bdc8201c180e1607061d858ec1a76097b047d859ec51de0c49053882004149246d3067885ca4119e50d70fd485aa43cba1ea92e2b9bd5c11620ab12b3285c84be6d63b78bb09435c2d526f5705585b6de196628e6a6dbda61cf9f575b78400858f418ba50d70b2487ca4195216a90f2e87aa4b8ae6f570558822c42ec2172105e89075c758a5d372f9b8596c3cb60d5b3c4b8eb4c11e60af304f99e15c3ee60d4b0b1595d141a561f5b043582654130216d50b6082e941bb20d45049e8e95abe6f163d04a98258cb5ea28a50f699512411e61edb0b7e833f412561ef30f62827143c565056ae9bd5b5cacca5936a69bc78f41aa616c30f618270c10fa6556ac9bc20043c7a095306a98258c1b8608a32d7a8a2943da65449047985b6c3db61f7d048d82bcc3de60a3d0f9585bcc3c560c2d247d82604128a7857046082c141a0a65d73cab9b55ce06e5b6304d75c0de8fae09f106928784c8cae0c3b066396d8c153e169f2ebe9dbe28faf73d7061d821ec198e4e570fc45cf5e18021e3d041d832ec10ce46570fa085df43d06168305b05975e3caa167f0f77825fc10de0c9f0f228ad7c51de345ea0ebcbb642be6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb81554082e3bd7030c010f1e8354c2cc61fcd066ea2605b30208f30bf98582c2d520ab1045882f442c6208310b878244411821f410fec829e47b4e080714e3830ec3ce60c8305738318bb303163d047587bac2c9a55652a2662607c3020dc90518a3a0503020952f0c0c254c171608f340c0c32cc6ba5fe81866387b1c18760d3b0bf38779c7d426aaec740c23cc11d61eeb185e89f4c2c9a0aa30b99858b4594e08f50fbe88b6cfbddea818f8e9fa9b550376f9066387b1c18760d3b0ef39a2bb25031f1d240b78a06ed9e67a504798226ca4da40e2de40c2e2c3f160c4b047987bcc3be6165b054d8376cc99dd48184a98239419ca0ae50b7282d5c2cee16cf04e782d7c2fbe083f061f835243ea60aed05f485eb51e02af010bb0b7c05fe03427b5f80dd3ec5ddddf01866f85c7491eabc00d780e6405ee020cdec780c5d943ca9f7018461b9c043e3a58fd064779c06b1fa0c9d0647b8c048dde179f0fd285fc42daa0bab0fd5823cc3de61f7304c58fd641b11e3018f2a834d42c8a1e450bf7823bd2a020c5d0b6a83194163e0a130f2992ad414ea6fdaca80c2eac10d608f304f98226c1ab64eef2b728ee8332030a0d0b8eaf004783e089b0f4d823cc3be6160b050d857cca37a6db4c080c2fa4eb5e60fb770087924af5dee0184008795412a6095d05a995ebc2d621eb104d882ec42e2e0cb70f3b85ddc2bee17f7060787adc2eca92012c7e85a742ec2630cc900c5cdcc03e1fa50f4482c4c3c1a081cde00c2004c97e0da5046a833543eaa4fff0b6487b242c0209497c007900612a6095d0f69907841435f801b037858f4fffea0010b2d8796c12b608f3057987bcc1136166b0bb593e7b4003096304a9832ccd1fd7fff85e19dbbc73a61e0aa7ffc2004c2fe16b10f58826c417620cc9056485c5c196e1e770bbb857dc2fee0c0f22ff85cdc14224d7f35a787a228bff7cff059c85e9410ca0c770fdb82bb4fdfe161126bf5fbfe12b61ef30bb5831742d3a0a1306789566cb8c228ef247785e242ec21e09044685ed4cca57cff8b1e87adc91fe176126bf8256c3de6176b044682bf4d6fd68ffa54f95a7a91ff58fd0b4e8c53c599e08670533830ec1276087b05bd8a3bc68be71bd0fdb82e9418ed6b7fad9f935fc147a165b04ad823cc3de65c5f0bb59d16a9aff163d04a98258c7b06497f049e9818c52a67adea4bfc58f4df46545f27a2585fec37e39412a3f858f4a37a1f730af9823cc3be61e9b04de82bd4563e51bd05f087dcc2be608f30ef9829ac1ad6165b0f4d9be7aa8ff6bbf343f9f17cab2e59a5051e5a1fe12a616e506a487d4c957e096336df9defc11e60d6b139f5defe2c7a089b04de8240c3e1a46110bb55aefe12a674650b72835243ea64abf04b18288cdb7f163d2cdf823cc1ad61f0d04819c56c137959bf8b1e8226c137a0903355f87c32c37f52bf30318e504147a163d04a9966941a921f530be182bf4111a6abf9ce982daa957f165b333d8256aa57f1fc3215f58afebc5e7c5ea15fc5f0c178639413e2f83524a37a5f310fb9592fe12a60d9d04a99ecfc19ca0ae504ab859dc17d20c450b6a82eac3f5608f30f7987dcc1136176b2e3d5ecfe188a6d3ead9fc58f412360b1b047987bcc1136176b1580826f2ba7f3d630f425b4fe1002163d04a99fe7c3c267fdf0b0082524f87e53df0b1e82974cc7e096306118780c137a089b047982fa4ff1d663f8b1e8596c3cb6095b047982bcc3de6089b0b3585dacf83d7c3f8be18f60c2c7a095312e98258c15fa0bb30f6982b6c11e60d6b048d834342bda0be9051e5ff7e10024d5f0b5887ac41b621717065b879dc2eee15f70bfb8303c17d245dea9efd0f7cbbbe0962a1efc58f4d83e0952aeefc596c11e6089b056d826f412261ed2a2efc58f412a65cdf04b1960e417661e03276f82f0c184609bd15909fe3a9dbf09530f6987b6c3de60a9b378f5eb7e2c7a09531ec187b4cbca20adb057e823cc1ad6088cae6fc795412a6165b0f2d8256c1ab608f3057987bcc13e60adb06958262c10d6171b3c0f9807c147a1f650bd987b4cbf3e16d5056285a743f6e0cf105098a95cefc60c491a2f85d84cca21eb6a6afdd97c92be165b06ad823cc13e63d8337a28a24292bf163d04b1960e43c067c5f114c87f0c1846642f051e5d97e2c7a095313a88c94c3f160c4b05d98780c3de61df3054d8376c47b17c5fa0179647ab8bf163d0ff58226c6f82081caa2fc58f412a60d6b0bb5823cc3de6089b056d8256c137a421b0f695fe7e7b067b9eafcfc5acc12a56f9fba0f8258a9f3f09bd0b1e824f418ea0af506865ee7e12a66e9f0b2d8796c1ab608f30579827cc11360adb05ed8586c2e361ed330cf9467ce33e0a3d04ae82524de89719f8af482572a33f1e4904ae5867efb2e606f0baa97a7e15ba1672b74fc258cc23e0be9394f55a7ea3de3151056d823cc14d60d6b3a0f52a7ebe62089ab94fd60e4e93e089b054d823cc3de60bab0f6d94c22e93f080104a99bc7c3da631510639821cce1121ef3060d97c7c13620bb10ff657c7ef69e591eb78fc2b6c3db609db047987bcc13e6168b0be5829ac1ad60a1b0b798372c12ba1e490f549c3ecb23e1fc314e89d07c12f24fef3a325647ec51e48cf0f478243c3e6e70ceb08fc254c1292461f0f6982b6c11e60a1b05f4960e412b9461f84a9821cc17d20a3d250fc5c6c13e60d0b3b775887e16660b152f675f07e137a0c7535f75b07e17661e032f285d07e2c7a09bd063a8240c1a19781f84a9828f4116617b30f695c07e771e3a8f04265807e10021eb104d8826242e6d6fefa5ab8cf5a9fdf08010b60833043df167ef8f1e8354c1b7a0833269b5afbe16060d0ca5f7c292c1ad228a4a9f7c5ccc166563ef8bb882d74aaed7def846182132bbdf1faf36f7cbb64c8b54def94a082922ebdf1fb70ff2904bacbdf168b04c5823cc3de6089b056d8256cc99d51ef8b11985c4a8921f9b06519b0badddf663d040053bbebcb60962bb77c20041b220b91045851bbe12a616e50b3b993bad5df) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6949059ab9d0307c31e550b31829d4edf21fad0563858ec2f8e0aa7067387b347a4e1f230f22b3d834bc31fcd3fe78337416fe0a7574f0bed0543c1e9e18b1e938bc2cb608f3047587bac1136164d2ab29e96b43c31e5504f79d65dd8820a1f04268ee3dddc3af41059aab3039dc30a1f06d18eaabedc308f305c58ebbbadc316494b70c5d44f0ade6e184799d5ec143616b321f07eb865db21f730b79823cc3de6165b0f6d8258c1966d4e0d970c23cc3de61df30b0587e2c2be65cfac170d4b3cdbddfce1b22d8bb643ee637f904799bb3b59c37faf226773386186220d2c670c254c15b628d32e577538612a61ed306399c22349c3160b0585823cc3be6089b056d82d6cc99de8e1f8709933c15b6d0e10b6d7c38611360c9b6870c23cc15e6160b05059e15b81c316f32b3d6038618761f7affb0c311512c1bf618f2a87e642c2a17c51deb859e39ec3ad6176209dbe3eec31eff0fd6823fbaec31e3d06a982b0ccfdda761bc4b8fb1412360d1b058d85c6c11e60af30f79827cc17161e6b0ff58316c15b60bdb0695859ac3f36176b06cd8342c19ba4326f6b0c7915d881ad61f62087e343bea0bf516508964c2cf20d230603a4a842c7616d10f9d85f1c2f9a166d06906a586a72aeca0e4b0c2e0cd95d89618bd69429be2c3095305c582b6c17b629d906e4b49043da5816184118308ddcc1be618bafb5203bcc30a3d0b2eab703dcc370cf04a76b9871f42176166d0b5983ecc31e55310f8354bacc30cf705f485eb574c20c891eebbd684599dba618b1e8263c805e0b83318682c7524825a8704018b29c3efaa260f130c7e94f8a9a261840087954931e50a725a79103418ca1fa532268fb149b5e0a3d04798327c14be5e1706e482b742c160a130b9985e2c3f160ab1204682bcc3de61651052d85bcc17460c050fe88308c13021eef046087e642c2a78ed277aa1e84100d8fa185f485eb51b420cf77dd082e0cb1faea8104c761e861876595afdd0d00bdd742098eedd0ca3bcfefa6394f5d0c3004149252651667963f4629e08670533830ec1276087b05bd8a3bc75fe417ceed0c243488699da1a967946f4cd09ada1844eb56839b430bad46d0c5c75ab41f5a1858e94995ab43bc0105c185e0c10863c1f044d8326c153608f3057987bcc2d160a1b040d8336c3f161edb408064686141a17ad76506868610120dc8e0d0c30043caa1e3d0bbe87a0c14f20c790f22824842eb18ea18f1e877d417ea177d53508c24410cda6a18600878f43cea167514506ea863c7a177d0bac99ed3d5430cc704e3830ec2e76083b04338781c89f592a186008201c3c0e0c3b0b9d820ec138e1f4105fa87e33d94308c305f4a2705ac420b1d7f2092535894194a18f3985ab3c9430c39051c8964b89430a230be18208da141b8a18f1e8201c2c0e0c3b069d8219c3bce177d04099c04ba1431e5506a987c742e6e0b0f7f40879150e42d1210b878ee3c100e160714e3830ec1a7617e70ef38fa84e02624f37a9061c863caa163d16538580c3ffa165d041e833358642170f1dc7bd4842faa0b3505b99259386435745230b823cc2c1608b1061889b8c1b926ee53c7785e2bea4327ab1dc7825d5598195218fe68923cff9e1e631663614867e8e2cc6fc90c30043c7a89210b3c829e418b22061165062486100e20a7061db9d03a243163d04a985f0c104624d104b18596c11e6089b056d82f6cae8a09bd0f6985c0c132a5e9eeb10e8f057f82ffc1052e8200418021e5504a98354c9d0e091b047987dcc3bd61feb056d831b43da6526506d997da50042fe410b879d3edfd0216451777ba084130208c10fa087f6414f208070b03830ec1a76f8218bf38779c166617e338097a08618020b210fa0835d4fbde08f50bf682fb418121e1315eb8223b00430a23238b7ff06969e4daedfe0c20043d6209b16ae08327597820a3d052eaaf0412a60add0f6982b6c11e6168b04c487e9418ca0c772d2d87edb5783a9c10f2a72f063caa0b1b0f798262c13121fa50632b6703478365ef2acbaf204147a165d052ea5705ab82adc186e48a7643cd208f35ae0c33345c29d5c1df80bfb032b831e5506449133cc03e0c650fd283275b3831fb7063b9696d53831e450511836db138308015360826c4176216f75f80832757d821f1d7f60d63f42e6dbec1ac7e85cdc14eafe8104269dbe411ea09f71f628337412363fcf0bf669b070282402f6aa09bf3dea820b1d556085d85c501aac1dda0bed04b1fa0d8f0587bb10414ea084d7e608201c882aacc0fe60c78f42cf20a79062c8260c7295acc184038581c18760d3b04338779cd29194c1860087fd42fea2ca112c9859e41a4608070603830ec2c76083b06e387cec2f8e0d670fa0825342ffa16d105e6879b41a41bf418600878f412c2168306066bd063c7ae741061d821ec100e4a2f04c1829e3ce83083b04339af3c69023c58fda0dd65c7bc5bb4184008ad449c5e56f90b2d8796c16b608f30579877cc2d96089b0fe582c2d9a8209510b60822c42c620a3104bc9ab939a8339f91366898cbea837c5f3c4b938bbaa8399413e2f82c75fc821e550587879157e02ec41412066506adf2176170a06a506198e09c7061d85cec107608670f038dfbbc28352652c7ebfa0504818141f120bf906152258fcdf20c30c451f9de41bb7ca7906198e55893f4b6b9062c62f6414720c308d3081f64185a88797411626c2913e9799062cd216d4d320c2004b72e1e70c320c952df48308f36cc06e9062c7a091b04798798c11fa08eb0b2689d8be4831ec5282b82713a4830d95377264906a95e1e54f120efc04193ad440e120c7c74acc9824186c79dbe4171dbc41a4c78fd64e8360dc8f620c331c138e0c3b0b9d820ecf79db4418f8e9429ba8831e5563c0824d41a6a0dd50b228791560821f1d250b661066ba6e401047987a8c17162063185e6c1062c7a0d8f0b87829d52f0276f93ef782e3c11ea0da30b188c2f411fa08f316538582c1806309d045865e063d8e0d3b0ef39aabb8f03ea8106c79d3ec14ea) (ReplayFast.packedGroup 6 0x93b0b798585c102e1ef37b3087b6c1b662afccbd8c255c2cee0b5f631871ec614ca17a50432b50c58462dc3145d88323d9d620b1ec5d8c79556b620b831ac08219c1876d5b1417082c74f2361f0f05878223c1b1e161506e18284c14ea65b2dad8e96c5ab63e5b141709fd3bcb63686f1628696c6163a400342d8ffa05f363a9b12a2da0b845db26fcf41206a6c658a2327b044d82a6c3d365ba94120646c610021e81064b822dc2d9e0be947588299410ca1e0f0fa7b3ac63d3af130c758f5ac419121f1d525875ac614921e0f0f4ea6cc34d6308010b1ea12c414321619048c85cf417d2ecb10f0787a75e2621f4f04329000c17060cb90fa58308c15e60d2b0fad8378c9341ecb1853283044fbf61f4b046582bcc3de6161b048598e9349630c113a03712c6cda60cb8c258e68c58e620c890ef4ac2c412ae167705af8ca3c64a27716d858c20055e6216816058a82c618227b10e058c5a2c131608f30f798226c15b6095b18186bcc61002d73106408364417222e64eb98f9cc52e63586f201779cc63e3a0c11280371cc7ac62eb310b4787a75b6630a494d98d6b0c8005eb31fb18af8c5726293310b9b9d595e262a930c998fb4c4a4cafd310f8bbc4c418adfd3193a8ad4c5ba6337f9176c9a06bda631fe5064cb14c44ea299315a98cb1443d361df30af98bb646961c5318400836442f221ef8dc98c5f2d3c621fcacc98cdfe45db275ead498c20043d620db13af77c4c6ff2a6e931ac08219c14ce0c3b049d821ec16f65454df18c24ac1a569e31847982bcc11360adb0f2d8c0c3ec631f8b394b8ad43ac6309570b3b82d7c17d2c631994782eac11e6089b16289d9eb34630cd5053285e9410cad4316e18b08c5986292318bcf8323ca51e0b1ee118d35943e2e165722c98315bb86317370fdb831dceaca4592e618ed0c458a21f391a586d0c66ff260eeea18c5a3c3e3e528f042f690c617561fab047987bcc11362c516070660c6149a0c4d0b3aa3a83906308a91018620c656422c50f818c3275fd0238e8e818c7954167217650461b724521a20d4d1ca0820043caa09530bd6a6744170a093506ea879142c8ad3d105c885e442d921e3705cb87e5c17d276ef0b05823cc18560adb106993dbba7a3d48105f483274f99285d1494882005fd020a753b7c8213561a208f51f6287c741236db51047987a04116e498f4788617462c7a16bd0407a4a04189d99d18400bbb44110216c90f1b82fa4188a76ef0685827cc2e360c9d3b7e87c5dfd0276f91f62a4e43dda3163d0622b520417d2a2d1055e85af4101e0d3d0f9e92e8c2c86099b06cd82e6c11e61ef304f987dcc1716090b06c5963f4189e1f1d245368b461002163d064eb6345d9420cb5055a963f5fd02e251053aa4a44edf2084d0b9fbf3047d8a8291048d8308c11e68ce0ec68c22dcb1fafe8149489dbe43e3aa7610b176c3462c5e173f48d0643463caaf35105c2824d43c8a394105f4b9d45a902fb514148b5d458ea21e9d65a8ac943aea30b1d0f8eaad43cea309d7051182e5b8ea3d4815da8bed467e7e1f7edda8fad450521db51f65082ddce25deb51e5a8aad46ff92b250e5a8c3225fd22a290f9a8fb1443d5a0c45064ebf94502a20c890ef48e5058aa216c904eb87c7412a60a5d250f828f415ba1ed3056d823cc2c1676eee2a8c58f5a9021f1d7f48b8945d9420b77059e822f41a7ec9615148936bc1046829135b38ee3c103d8151d0c8ac943fca3163d04a982af42d7a17630fb182b4c2da61e370407834f43e7a1753046987dfd74a2c19106276e9463bd272bd0b218266c11e60b8b0f8e918f475ddb2518f8b85e3c191e9290f128c354c100e160714e3ae28418760d3b0b89be083d8a3f45104e48255c188abe60fa28f864472820be941c8a8e44188abf9149c8bce441046c8517650a41454322168ee428c200417221f913b779b0a4703d90518400858f5d9420cb5055a8d07d19c1bf918400858f412a61e81064b822dc2e7a0cbd0b17830bcebba091b058d85c6c104608f30f79827cc15b60d9b06ad87b4c2c865c1af9c8c34fc13ae16f7536064e462e7e0bd7765068e46135a0dad06bf60e462c7a0953055e85af416c617630fb18238c3c6e080f069e87cf42ea608d30b7f826b543220c4f062298ff43cc6164323968366c11e61ef30fb982e2c1216bc40f0c8c32750321a1918f4eb0647b7427fc8c0c8ffa04f92dfe91845b830bc1b5a4daf61208246c1a360b1b0b8d823cc15e61ef304f982e2c3cd61feb062d82b6c17b60d2b0b3587e6c2ed60d9b068590c9c10465f68c948c5a3c3c1e91a0d148e468414460d3ec148c2bbc172e094f48d07724614920d5304ce82e742f3a1f9d042e87f5c2bee092f06ef832fc17fe0c2905e9830cc193ae890cc48d34c42ef9e891d38887e3c3bd217ad6048833fdc12283e105bf78246188a1f1d7fe0702463f9ae7116f88afc46188adb10ef88c2dfc188a498f053aa3905c2218f1185c5823ac3dd60dc90b269e523ce230c45201769c4619120be9062285eb53622a010ed88e14844ccd9b1184a9a38443f9a0cdd670882dfc14eae11157208287d5282084d047a832cd7a23163d4c208305416a2f6410418a4445622208f30bf98582c1562091127f7825e411fa1ecb05e58b29c15e61df304f585bac2c9a5564d888c23ac2c9a5caec888fe9042f95e11186008795413de1e45257dbb1046b0e084d0b308cacd9dc1ce1186a6a54831c231e55067fa0f8416fe0a2304f78791413deec413e4bab044191a097506baba04564228a118ffe85f0c594db2118600878f42cc620a712c985df414f20c670530858ec144e16e7311e6b0463caa084d0efa82fd5f2422ca1059aab3042cf1a41185258352de2c23e935f20835a43fe20dd8f408c3004771e27ab04038218c1876083b0613b4f843e81a01186008795415daa5e1067fa0f8416fe0a2304f7b44843c8a0a1f76208ee3cf92e08070b03830ec1a76083b06138219c3bce93e10646835d4414e1f410431b4f861a6216acc9f0c7954e03e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9f3f17833bb34531e550f1e82cd4126aac294e1499b94198e1ec704e3830ec1a76173b04338779c3c0e523cce14c337574820a3cd614c2974bed20a236414828f419de4717762087fbc771ef5217c14c201d70530863041c830ec2d0e1684d414c5c8c2ff1c829df888277b105309c7344b85cec3c0e0c78c814c7a3d8e91e0298600879543c7a1741068c82c642e321f190f4b85adc1b9e0b2f0f9785abc2f021fbd5a64a73241672d9890417a1b24121e0b65046187a7418f229c704038301c140e16070f03830ec2c76093b069d85cec12f61f470bf3836ec3e0e1e47067382d1c2cf61de704e38a3bc7d42084906248794c15da452f7764aa7263caa166311c785dc412da17e30526821348adebf410b9a87eb43e2a0dd10b918a623dd931e5506ea879142c8a0d4f0ba788e3c2ee208cf28b79f8bc159d86c98f2a8354c1912402f285392d3c931e0b830bb287e94147a0c79056783274100e29c7061d8224c5ea617e729f7673263c9eace10487aa1c5cb62b43131476d3262ec2a4c90f27a5624c3a5a4c98f2a8254c1672d989041782a44121e402f285392d3cb50e0b8306d283194147a087304679693418ba26e3064e8284c145e0a750576931bc956a38912b6e6dd2615ee9748eba4d05ed4e9197498b3f825fd9691a7498506af0038e930a4f0f9b8213c3f1ef988eda4c2dbc12de09b70f37ad12396930a7f40a462d262bfe6f5d6e48879bba6931e550fb2b2525f2920b6f6cc4825fc3d3a08c305299df8d5a931ee705f3830ec2e76083b04bd879ec18920849060098c841491f949859cae527d292a948eca4c28341486bc00f4a4cd2ad1091a949b4379fbeb9293176160a482ce49df6645b04bf82e0c3d3a75d4e0a4f6624b4298149fcc4ad1242f5e08457a24878fc12a6b0490bb0ab1242d1e5a8705328798de4920a3d04398f60cf50e1ed304798376c2d161df3062599953e493091b058d85c6c11e61ef304f982e2c13160d0b05c49c2bc156208a906e46b1263caa1f650f4e883bbe893918904a96d127c8920a0d239aaf003c8930c455224c79550092b0490437ab384131e1f65442482e0ca4ca4002c424d874d50e265f6d824c795555e20da506b287d943ccae7f0c024c79542ec2db890437a3e24805e531725a48343b1f130b8343c483224931e4b4f20fd83694193a514cc3c4c79541a1e6d6525a476e263caa645b1628ab3843f060c4305c18226c153608f30f7982eac12361f8b0f6d9499489de6a972a66835943eca1e650f878223cfede254acac4cb14411360a9b0f4dacb84e3c9f989859c831153311d9898506b568333131e550bb2bc6241186bf0147447c62612a6ae610f1fa46279d12768706b585dac11e61ef3056d82c6c12b60a3d34998258b9d130b83379763a26141ad030fb44c20042c7a1e81060c828642c321e19048c85a5c116e0ab70f6782f3c125e172f065785c042e7a0cbd0622b8a2771120b1d6a448593d59121761322d9aa5c81925032d644d40cc3caa1f650b8ea3dc43f9dd489859c85c743e3a1fcf0f0794f74c50efe40dc44f20242c9ebb090bb0879542eca0c452b32a022541121e0f71049504b41133dd70b4e8b33b0113164927b29b3d4129e0b1b0b8d87bcc13e60d9b068582ac42ea24f4f0b2182834d52e169d391e8783b76131e5504a985d9550120c4549048783dea121e450b228253c169e4ae52e728308ca826091b047982e2c18560adb06e4b33843da5f509a57295995ca12169d6dd07942614921e5504a98354cb1fa0b8318a78258d02c208670533830ec1276094705bd8205c7d42fa092a098246cd6ce08f305a782e2c2e560adb06e487b4c3f520d9506d985ca5e4120b33066785c54d5f5fa098b2497394deae5c5738c785d444dc65af504587c8261a260809069274826170658fcc904c3225b011e209848d8346c1636171b047982bcc3de609f305c5879ac3fd60c5b056d82f6c1a56166b0fcd85dac1b360d0b06e485b74864dd809a4c7828449f1e5412d404f40c43f9dc809859c821142f5ad7f10f07bbfc41b4a17a504328333c3e9e528f0fe785844a9f5eff1e2588eb1414861fcf0f4eadfc68192aaf0ebf8c322414caa4b0f3f8f0fc42f1e0d0f0f878ae3c111e0c8f0b9b85a3c3e2e08450bd6aa1c547e22c51044db97c48161a3f1ee989bd3b87e309535ef883675b3e1bdf184ab859dc16be083f06d7821154862328efaf8f02c596e2168b4418997bbcbe3089b054d823cc3de60bab0f6d9fdbbb3e3d1f10fab82ddc1b7e17af042f85eb41822e260e8f8c31142f5a86f15f788203c1ade0c1120fd6fbc6100209532853826c43c021e490f5b9807c1822168b60589d94411e6406f65b861bc6132e76ef0b2b83044121617f118cc6abc67282d8f10bd78593c132e1eb706d7835bc193afcf10ef4bb3c3f9e317ad66788311559e2ecf1ed988343b59e30c895a20733c611aadb31068787c74899e0b837f40a13c5ff820c6ec278ddbe414deb8f1a5a78fb13b1e3163d04a9821151ee20abd0b5e85b4c3c6e080f0bd6b83c6193aaf7125d182e0caffadb310627830443e3a41fad7b8c77a5b6620c4ec7b8c5eb54d6291b105f4820058f6297b14ab885a0411921e010f248327506e2db3165b8c5cdc18227f4d0f458262c15e61ef304058242cfbc18371ceb8997bdb662a0b10b9b675c617062c51044d823cc2d1640030b9b87c74c03d95718400a39c419020c9d74b88275cedde160b4418a9383d2e30a753b778582c161608f30ef98226c15b60b5b16288fb949e620bd7060887eb43e2e9e41359882fd42f198e718400858f5f0e20d010f8082cf415de0c9d4638834fcab52168f0608bf1c41a360b1b0b8d82bcc3de609f304058262c1a160ab1641882343f8e33ec50b9f87eb5e0620b830f8eb0904bf1d8c718524a6cc42d1ee4714a38c7c749b5de471848d823cc2cba4aaf12007e1c72e620a492932a6cc5e0e20b0ed438d5ea505c1c871993d9bf3cc1ddf07184a9a16c4170635812a2da0b8410ce0a67176c8363c1876) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d7d33428587c18620a5d73acd0234d852a410e3acd5be417064435051197573b6b31e550b0a8284c19e21f9905129d66c6201b359ceacb8d641672ae60f1acd6ebd3e32c35984378263ca8b60b83354b9000b3ab30a0d7aac82ce4a8b6a5596c787d5672342aaf120648343c805ea55985c19bd338ab30c010f2a878f42e820d19058c87c642d6e0dcf059787cbdc0520b1d5f2caa0655ed21e4f041785d95ecb1be598517a71641b4ac599053aad9643c9ef659c2cc967ab6cb31e55053285e9410ca090f355582b3c119e0cf10ff482d7464be0a1326378309314b31e3d06a982b0c1b7a08330b3f934dcd436c87105c194e5378b317656e2ce46855cc19c59dc2c82c742d3a513d054787a3c3f1e1e0f06278293c112e1f3704878213d0291b8598f1e8354da732167d0f3e825f4158609330699858dc3fee172f0f5f87ffc1b7a08330f2aabc6412de176573cc944f4113a402f05c194e5414bae418f3ccc213d3e32167f046182a45973282195c8cb8a04cd0a4d36e5ccc2a543d2a1e5f37f78587ba7330c010f2a878f533320c19068c82c643d2e16b706e785f3c165e0aaf7014abc643c9e17650f8e8243d0b32c599cf8c820bb0b330a49046182a4455de0c78ccccfb2642eae0d770f6787d7c11be0a3f0b1fbf2a43caaaf19041e82ebc2eca1f1d0547aba653e320aded74cc230c1522ba995f0cae464cd0ae2812b7c98c5ccdca0cef1ef1bb10375331e5504a985acd04320a5d780c82a542cd21e95047987fbc11d61eeb0b22aa5042c9a766533728228c1259ec998600878f591321f350f5a826d41b6a0bb5056b823dc179e16bf0bdf87efdb1331f81052085ef414fadde8e44cf5c64186e0bf70497832fc17fe17ff5d0c879543f1e1f65578cb7c67de329f19a21a96a5bde33b719053f6bc6612a67efb540cb9b841135b719ab0aa2d23ae331e55570cbda257432f319066b87ddc177e90190b47a05242e3a1f655bf8878fbe63309531ec1af865723267a5714095be4cd0a08f33e2f9985c4ba6e4016e0c879ac3bd61feb04b1832c418da171d065182ecc10d217d17d0c6e4662c7a4435488c82ac4199a35d304798226de2c27efb2a26644662c7a160b6e0c823cd5032f1612a266f86612a6095506ca9adc5e031ae1986b1834dc141e4ba305c1ae8652c332b8f062788abc80063189354b7e86613ea0a1cdd0cc7c74a279da198f2a82cdc2c1e0a4f047f87bfc16de1f6567d485c7412fe5a150461b7903043309530b59b20642da9dc1984a98782c1a160af304f98586c10d64f34da0cc5c042e7a0cbd7144790662c7a67a504798226de2c22f34dc0cc795410de176573f47a0662ecaeca0d40cc2ce550e1c8198bd59ae9410d5f0198b0582eadcc820cb0c80cf00642f5a0be940a4700663caa0b1d47f485a3c113a1e3f0bb28b33c5dde8e88c7f4c5c743c7e0a91474475fa619ee97e98b8eb6523cfd3167f5730821bb8fd30c010f1e87cd43d6a09b506da82ed415ae1777047b8237c2d7e09bf0fdf87e04148217bd053e82fa5bbd1bde98b8eb6623bbd3dd69058ebdba41672171d049f87c743d1ea871059fb21c43e7e1fad525482924a8b65def0bb087dcc6ff2178d047985bbc198e0ac70b2d830ec2c76096304bd8309c11f608a3147787cb4195a46d3057485ca3edd31e550fd7bf5a419120b657fb482cfc2e3a0a490f2a8354c127e0a913ef78230c198e0ac70b6387b1c138e4895061d858ec12760d3b0b9d85d1412f617fb0b4385f9c3bf60b470b3d8779c3c0e28ef1f5082124c7de16530f2985ca42fc61e09047487da416663b910f3985d643c8a0a790b9a834e413f20984ffb4c35355ed2093f67b4a54843e7daf69eed0a76839ed30a4906a982a44fbde08c3066387b1c18760d3b04bd8309c2fce167b0ef38a3bc7d42084906248594c3ca617710bf185ca416661f690674a5283fad31f1d0f476f5a70a427c1aeeb4e79a42ec2d5690f47be525b3128aa90548824fbaad309530644900bdae9250a725a796a1c1706093f0632828f410e60c9d044f83174b49a0a131371835b4167e0aa71f62858ec3e7e0ac72aee679a63caaaaa9059c85d95b312093f0461aa9a4191250a7063283274113e0c5d04268284c158e4fe306b66a9a720525d6504268331c158e1ec7061d858ec1a76097b061385f9c1b7617c70b3d8779c51de3ea10424831243ca6165304f88784d80d2a869052e97da4147a7e21048d99b7418d9a869859f82925385217710f9f85ca43f5a1f690674822b380d3a329059f98a3c1b8617790bb8879b413a20bcce7d4c78f41aa60ce30571b4d23af530c010524825041a521637059b87b5cd19eeda90644900bca14e498f063287e94193ae2517f409be543cae33d7042bbcca41bae8e413b7c85f5bdb5308970f4eb96a546520dd77aa085f5d2b531fad7818796a70d520a5d71288795412a6ce112fb48288c147a179737ca91c5c12361e45042b823cc14f233d70b95879ac3bd61feb056d82f6c3eb21e57063687b4c174a0d130b4a8249417da5c070604827d30d530dd77f409dbe5385217d6cd54c79543c8a37d2d554fcaa5cb628aa9ecc4b4aa3e553a7494424b4aa61b2e0b6f0fd7825bc136e1e6f52247f2a614920d530f72827941bca0be50bab835dc11be1fdf0b1fae2a572920baed254cb144695684a9844d8d2c48161b8a98f2a82ce42ecad989056f8230d6e522eef054885c4410760a8f061d9429c2f0e0c650fd2832742e3e1f9f050995b74b1de0a9321436dca766520c89064ebff0516521ec7069d8779dd652171f0632bfd83d6531e55050988f45d5418b29dc7899b93e6530a5d3e0b6cca6151e1e9d6694bf4a5465308232acbaf205bcc1fd29b147bd504cdcaa9413cf387fbb5a531fad4c18734a68a5e9a29749482974bed2c829051e8288c8e2e0cef1ef187fbdf242f8291dc77a4a618021e550f6fa70a4cdca09df066387b1c138ea94144149a25c3f5a6aef061d834ec2e761fef0490833c41076167b0f0387d042e3e0849053c834243c8a) (ReplayFast.packedGroup 6 0x84905277f61611fe1e55053a82934fbde68b17bb0b1614126a1e451e2c82fbc149e484139937161618021679053c82484a5b9d985aa7d9fbed5032545b6438825fc153608ff05c19d7543dfe1ef36f2087e2ce64e0a4edf42c29241aa6e505059487b9413ca0de505f2835dc1b9e08df0fefa6a158d0b7efb044d82a6c11e61ef3316466a16175eb8a94f8cbca13950b08075c1489eabe50b0adf0461b8a141522581af142d606d390ac285ee4282ac42ea2720d06e477217edc2160ace42c30043caa1e3d0f6f829d55a0af7050fe6afc15a10a0cef257d8f7edd88235873ef7859852982af4112c982cd41306acc1053c7421690820dc905a882ac42c1608f3066eb66037e0b1e550b2287fbc2c620da320469b0a46179f7058f2a8277ccdca1fad066382b1c3d8e09c7061d858ec1a76173b0433877ec3bce1e077594af41414f20935069a9abbc2ca61e530409b06837a0b1e550f1e9a25c166a4258d682c7954adf2e28106778277c3c8a1fad67b07941614920d534c0282e743f3a085d05fb82cbc2d7e15ff0be4b4814a9f67efb540cb21c414fe089b054d8d2c416fe0cff047987bcc13de0a750fd6a6b642c161f8b0558837242ca2512d04e687e3c178e17c70fe3830ec2c76093b041d8219c158e08bb2854748163cdedc053342910d5de321f8f50ec87c74c2f5dc0585bfb6014886a0a7f778cb40c414ea2eef0648820ec187617bb065382db41ada0a130f7876016805ee1d8cc02c30043c7a8ef90ba083464163217190f8c85adc3e5e17810fdeb80a43caa166378fc8793d87f20d4d33428288c17060d4f0f2287ee4100e0c070b03830ec2c760d3b0bf3836ec3e0e0ce70ef38fa843ca617e30b918a6243bf20d1506e870fe6145e1f1d0487b1665bbf31e55046182a4414ea8599063c85fa4100e16070f038a71c18760d3b0b9d825ec3e8e167b04e3937bc109276f95fa082133e3f354fb3f7daa064105e0a9b1a58828bc3de60d4f053a87e2d6cb20dc93116956a4121d8ef9e3f4b8ce418020a494e7c85ec43f620871063887fdc17020c4105e4826dd73b2e2f9064485e243f127425221a91853c5f31f37391e83724171608f3048d9e06c810d9cf9fc7c83224805e723d05c1910d41b92b81905c5bd56411e65d5d048da51c3f1f3c8f96e2c8343d3e32c3592064bf3c391f31e3d06a982b0c2d8609c306de820cc12de084f5fbca7c657031bf798f2a82834152208c35abc8288c2bde1e457dbc859741b920b8b25bd823cc2c162caefdbcc20042cba0dc905c585e2c3f1608f3057987bcc2c16081b0b7982fac19622caf04c0831b42d420ca10fe88587c107a26e31ebe88d8c1439b579d4b0b8a049a6d95798f9a8335c3eee17cf0faf832fc3d7e0bbf480ca05242f5e0b1d60bc85c743c7e1f1d0b47b85e6141a20ef47b8705e63caa1f650f8e85a3b7cf31fa90b24b29e43e6a0cd70fbb85f3c3ebe0cbf0f5f82efd203281490bd782c75f7b29999053285e9410cad4313478729e618020a494adc859043c8209410494834a42c6e0b376e3cbef6568f1dc79858e96dec11e6089b3f7db6624193a1ed6da3ce66641aaaafb94f8c87b5dbf720d9764389fbed5032545b0432829942fae34b106eb82e0c14ae68cb044b85e5c14ea0cf12fe7831748025dfb985488225c3e3a95d8d7dce7c643dae87b906cbb21c55032545b73dcc5f5c1bae0b834ad461ee6167208c37f40b8945bb7266850f2a829741446179737ca87914174a16dd053c8795c2fb208570618b9d63bb730dd7053a9dbe4109a17d7260d823d42c1608f34788656e63c7a0d534b9c835f416fa0ce3057187b8c146616330f198583d6372fbd97f5c6c6e6163a5b7b04798226cfdf6d989064e825fbfd730c01495c82dbd90e254fb3f7daa064a8b61eff04bf8226c696208ff05c19d7543f5a08f30ff98582c8bba0ab10f738779c11a20c3b069d82304d9dd92b9859c829243caa9999685cba2e412fe08c322ee87b9c13ce0be7061d858ec2e76097b0fc3879ec2e5298b9052783194173e1e152a0d662e6efc63a66f45cc2835ab42443557b482274d436da18e85cdff54170608c32b7c900bc12fe62bf05f78293d5ed20d110f888f75cefc608ff320da6f641075973985248354d8ab2c7e977ec82ca43dca09e506f282f941aee1fdf7e5482c75f7b2833905d7b8ce6fdf6a81942549516b06730b394f8c82b7c11861e554ccc835543e3a0a8f0548bf8e4cd0ac8290511833bc3c8aec413e4bab04412ea0c8d589c87e7c174a171f0678afd836273e4a1053c8201c414e0c3b05498291c2d49fe398f2a87b7c14ea0aed481c85c7c174a1f9f4b1c9a86cadf2b038cb1cc3175d4720c3b04038331c67ae66e50ff7a3904c881ea3986008795410760a4706938219c14daf8390677bb0e4126a5577047887d041a120c3905527b0e71c8266e505638271c2c76173b0efd82a9c3c0e0b6d3b57823c57541f8398f2a878f43c8a3dfb7620b92842efa084d0b4185a9360730cef76b099b9320730a130678820942f0e0c47061d85cec1a4e1ea726177bf670fb20b1d2dbd823cc11367efb4554b66256e921e9d4aecb1d230fb3bbd97decc369538b1bbd9ce2c83555d7b19bd9c07091b4bd7b30c010524a67642f621fb10438831c43c521ff705c0831041792cdd904db9fbec14ca08651a589d9ab9bb30b395cecb97643e6e781b4aecd2d3cc899e5d9864487e242f124615221a91bab73b3087b2c7d9e20333b30a4906a9b2b64173a1f9d0affa6b643cdea1d970ecf7c643f1da1d98f1e900bc18ca1fa505c1910d43d3e165f053fa2d2414262eef041d82cec1876173b065387b9c3cce0d6d0529825d498819ad9bf7d8299469625a2ee56cc78f41aa6b3590b618270df9b2096f2a7daa064c8aa545afe6cc79541672f0d90427900bc18ca1fa505c1910d4baba099f0f2fae064144615ef0f22858543f3231010b83830ec107616dd1777bbd63e1b31e550b6eb1d642bde1e456dac8267c174a1e5f4f8cae0641522ef5985068230d14b2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81155f0a70456835eada0c08ae58941486bde8df0ac59fc3caaaa15201782e0dc98a34ab1fac85d8412de5d5d0fb9833cc2de6176506a6823cc15e61ef35eb4a5053542b1e55042787d943d3ae4c50bb0b08545db234ab5e327085612de08c35c72975741a9abd697bf28226c19360a9b047982bcc3de694158b058282c145617db0fc58272c3db61e550b1e8254c3cc60a23041185f0c2bde1e790f698b29c3c8a160306019b89c2c3e3d7d0f2f85a542ce60ddd4b7083723efcba5e50fb9833cc2de608f3057987bcc17560a2b0bed87e2c13961edb0f2a858f412a61e6305118208c2f8615ef0f3c87b4c137a1e450b01b6d64dc4e099f0b0f8f5f43cbe169505d29bb942daa0ddd2664697963caa163d05118208c2f8615ef04de879142c06db5904cfb87942c1608f30b2ebc583c3cbdce5047985c2c3c96092b050d85d6c4abe0de32fb48200414921e55062e9a2142cba08b16190a990417a217210b0f8260455e63d7d04608a3bc3cbe0ba504e285f945ac6ace506e885ca413760c55061d9f23bb9cb0c0b78b095d15adc1ace5860085dc465a60c490b288334410f608b1061d82f44107616872e9f6e39778ca90e5044d82a6c11e61ef3050d8596c3db6ce6504b1643963caaeb65047982b6c17b6c7650511857bc3c8ad1210b0f8f5f43cbe09533ecb8208c3da60d13056e8e39b8ecb4d370bbf87f35768237257da0a1593d6cb160b0b858792c12560a1b0b2d85d6c12c6ce650b6d87b6c1bb60af30f79877cc3e561e2b054d8312df2ca4d370bbf87f341b46bb411b928f78d0acb2e4d190e7e5963caa163d05118208c2f8615ef21ef8378c49a2255f04de879142c3e60570681b6d647afa099f0f2fbc904102aa1a117317399612a68265064d85a6c15e609f304b58206c2fd60c6d6132b5d84104617c30f6990f7c49a2087306519bbbcd10ab5c1050e821a5d1c1c265b6db8254b04cb7d971f72934db78cb6fcf2967b5d8338cbdca55c3285ac42beed4656d92828454949d4658f2a82ce4182216110b9b833dc3ecaaaf0dc32c29243caafca5059c830442c222ed90fb9833cc2de615f3047982bcc3de61df30b0582eac2cb60a0b0f6d87a6d2f4a1e290f9b949943eca4d78cbd2c254d774a16d305ff879fc571ee0f0ddd2c29241aa62c5104b18370df34a0b9d042e8377c14fe1f8f2932aa06590e2315105bf833fc13de1fad053a87b34178e17c70fe3830ec2c76093b041d8219c158e08bb2e447e697d34a0cdf19478369555e1e9a58f2a949955032c87120cb8c545354aaaf106d2858d43faa1e650fb282c3c111e53092ef082f0c152a45093c2b822642ca208050b8387c1c1876163b043382b1c6b02f9b0cd52c7954131e087f0fb29fd2410ca17a5064f8297c14260cf1367587fa491ddfca5ed92828453149dca58600878f43d6a09b506da82ed42eee08f70baf85afc2f7ed898d252e62942d620cc90afb8203dd98a1736cc52c29243caa51bd0fb985bcc2be608f30f79877cc2cb61edb0f4db9c943c5209770507826dc783ea7490bb29065c62a20b1d1ef1a5c96db2e2a66f392f589417fe4ba306b78313c571ed208ed92fcc95c64a0a0f0bdf879fd1d120d6ef992c5ac42eee0cf7474487adbc64b0c010f1eb34943d6a09b506da82ed411ee175f0b5fb62639a4b0a490f2ab84943c520977057b826dcd7ba17654c9287cdc3d3a78811533664961912498f1fac87dcc2de608f30f798246c3f1642faf092f04941bbefec4e092c79553c4a17656818829fdb8b19e258f2a879bdb692086f557887d94628db6259ca0b9893ac4b3c1f4b12c5c754e91e6258400b409411020c8104c885b24162e0a9706ab8235c3fae0a370f1b824dc2c0276ef0b058782c12160b0b047982bcc3de61df3044d8252c1196176b05adbe0942dae1e555c128265c2ecaff0168187e096783e2e40dc12ce46458a23c41279885b5c1b4a0a65043285e958461d0258b1e8254dbb8a0abd0b5e8358c2da60d3704078283c155e0a3f0bdf82ffc3ffe175325d182e0d978a0a430f3fb6f1419121e9d4b0c76f16189e498f053287c74da79cbc586b7879542ecafdc50627b0f143cfebf01681870f16113a4b4f2af37f7161912169d4b0c777161002163d74e287a0418320a190b0c8786412321697045b82adc2d9e1ecf05e7824bc2e5e99c58657ad063d38be6c5047282d5c2cee097704e782d7c2ebe0ddf0bef830fd7d8afec5df30836bb7d8b54fb3f7d8337c113608f305d58ca3c1b4a0a650bd2821952461e6c58400b93142d0216b10b8b832dc3cee17770afb85fdc181e1e010f24a33142e6eecc5059c879543eca9cc5058e87a75b2920cf6ce62f85e5afd1ecc58f2a87adc16cadc58c662c7954191294c55e2c87adb298bf5f13fa6793163caabe794abcb6d15f68ad0c547808793cfdf60a9b0f7987d943f1673270487743178fd21e550bb2879543ecaef45052782dbc931e5509294b7bd17ae8a084f04b7900bcb35ea819342a75d178d0a09b7068790f74175e1f1d40a47ed171e02c68506cb76d1618020a49632287904128209290694858dc166e08417ea282c74193aaa450f6b7f517ca8ac68506cbbc5141522089724c783724171608f3048d87c74810de545cca28365ca9f6a8192a2db21c5cf721ed6cca2c2ce5928a9f19346772517fd02b14578a2e7c643dadb1458506b8945428ac28506eb685163caa1e3d06a69dbe414ea17d73ef7b8a05a10a17970f22a6aa414f209830bbe8319c6bde7c2ee322f2914163ae02963f4bf2a5548a0c9d5ba46a916a9f6d988e522c78f41aa6be8506be82df419c60ae30b71828cc2c661e330b07831f43fa6d98505b7bd115688a7fd4fa22e9115688b0b83201799a15c502da18d222c300414921e550b3187f7414a61ee704f38779c17ce0c3b0b1d834ec2e76083b06e38309c134e1fa7057382a9c2c0e1ec70f3da7c6412fefd8506a699a157ad21e4d0f7f8288c17de1e45053c8fb1c42260c0505fa830e414c21e6105318357c1a3a16ad0beeb89842ed2) (ReplayFast.packedGroup 6 0xab70b67878bda129ab75db1285d8546ea1f5705bb82d7c117eca550b4768dd72aeafd751ca0a35d3faeb9d15049b87c5c2daeb625474483044132d8d75daba830fd0e69b575d5da8303d00e995758b5882c5c12ee1df7652a87cdbf2ebc975058b82adc3eee1df70b07a7ed392eb1e550f1e8354c3ecaac75067182b8c2c6609370607832bc187e0bbf0eff831143caa0be90bd6ad8959f521761058e9df8d78ea2ed91a55beed43ee616f30af985e9410ca08f30f79877cc1abe3f110b2d87b6c3d364197048f85e544dcdbc7585b7ae2d41186ad4922ee6b1d6188ad4750f1782fa42f5aa734ea3affed548ea3941743a691d75f6a0be90bd6ad8942c221761625a878fbd0eb17ad403a85b2417d2b6250bb0b12d5216a16d704cbb5ed5b311807585f4b1ed3ff6b099d0feb832fd3f6b0c4505f4a9ed35f6b9d150fab82ddc16be08bf4bda75ed6163afb34cbdae40642f5de7b585d6a5a534f6b17ad63dafa7142ec28734fddac254c2f5aa81974e28d2adf5c1abb5ce8a85eb58fd2e9c5652a85d84149eb864f1dac30043c7a1741060c8346416321719054b87a5c196e16b704e785f3c165e16af0bc087ef5936a1e4f33b78b1443d361df30af985eb45db2b624e4dac2ce5c96a8f010f2aa7ad41a9e1e454e8a85eb56c4ae0290bb082c752d699eb58bd6b80a4163af6b57e2a8243bed6b9d156efc8288c145d96b58bdc8201c180e0a070b038781c1876163b049d834ec2e76097b0fa385f9c1b761f070f238339c168e167b0ef38271d94aa08c31f508243c6f8e1e5314778312410929d1526f7aa723c96b082f05d6af7a3896b9d150506a3a2555e1b8b5df9abc2d5116a1ed704bf829fdcfd188b585d6a38d3e16b0adf479a82eb5822990b58422b02d5fe6a16d6e05ae7cd419eeff3585d6a5fa37e6b093f05d6b1fa33e6bcf3520d782b7d6e69cf35db9aa3cd615be0bad731a6dcd62f5a776f0f6b825fd0e69a735864b85b3ded118735ce8aa0cd3f66b0a494e8a82ce5fa6a16b10b1482c5c156e09770fbb877dc2f5aca557b1a82e15066b9c6574e27f4d76a6a08e506ab879dc3d9e1f5f05ef85eb594aae634da9ae74551d12d13505c185eb5b26a1e2f045fa589418fdd935ce8a831156c4ae7157fcab78d42dae171d5f8a744d73a2a0c450bd6ad8947282e7157fcaa78d5bc6b98554e32678d73a2a1fd70b6b9000d2d298e358b8eaac53ec6b0a494e8a878a52e4a09b6f31ac29243caa0d53059487b9413ca0be50bab835dc11be163f054787d9500aa0b1d77ea82e0c188a9fd505d79916c2e3a1e554e8a82b7c6b022ed904338319c3ee616f30af98dfe41876163b047987bcc3be60cef0b8387a1c2c16165b0f6d87a6c12c6419706e18228c3fde0a450bfc826142ca20bd1045867f5611864f1af7eac79553a2ab5d506a683115f952171d056fb455414460cef540c82ebc3c8aec4169ea9d0bd3a2ad1210ff7ab04412eafdd4e9eae74559052ac1104baaf7543fdefdd5e5428ee3b7bab163d0b2e820f414ba08fd06668b29c2c06c320daeac7b7d8baa0adf062285c75f951c5d58506aad54175e0a910622bf2a539aa9ad558eaa74551c82f704d8eac79553a2a0cef0f22bb10456bead2904ef8d61c17a26ecf047982e2c11d61eeb47888c2f41b92164d15868228c3d46082d3b3282024152a4beecd6ae745414eaf7050fe6acb5419bae9e0d96ac79553a2a0cef3acbbed05d8821fef04268ee3d2982eee0ce6ae74542c92d0d50479823ac3dd6089b0b26aa35414eaf705066e9b125d3c208f50677bed05d882084cd46ae7455ee0a163d066e955945e69d0d5ce8a8596d1eaa0a757b82833743cba8641572087fbd7a22a941047a821331eab1e554e8a829d5ee0a0aed0fe6938bceb2e0cef1ef187fbc771eec4177709c07b56ab1e554e8a82ce4108ad15548aa8592590e2e9c504ef8bb646956ad290fb9833cc2de615f31bfc82b1c11e60af30f79877cc19de163b0b058596c14161edb0f4d87c1c832e0dc30ff79e15c148a16510bfc745562ec2e9c4c8aac79553a2ac87174e28277c5db234ab569487dcc2de637f97e708331c11e61ef3067782f4418761ff30b058596c3f16168704b191a3c114626a90ff7729561912fc550422b89541b9e1f5f622a789572e621f350be787c751b29fc55ce8aa115528aa1f35066b87ddc2f9e1f5f065f82efd20aa17aeca2af81541b9e1f1d402a711563e3afca8c22ae5a54113a8a950fafa015330ab9d150f9a8335c3eee17cf0faf832fc177e9055e00ca3653c0ab1f1d5fca83115c05180558622bf2a3ff2b0c977b446fe57f72a0991058b8235c3fae09370b6b831153a2aa79504cbb3a551d11a795859ca74559d2ab048fdcac20054b2a0b390422b1fa51b2aaaa904d882ec42e6e0a65300f85a2c131608f30f7987fac11360c5b056d82c6c12b62c5123d7636573a2a0cd705bb87ddc197e0bbf40a4696573a2ac9950f9a8335c16ee1f77065f82efdf31217aee4cac31158fd2b69560ca85c5c1b2e8f01674ab5ea3832b1e554e8abda555d2a16b10afb8303dd031ae95c74aa40a39d2b17615b1263a57324ab624fb4ac7addb691b6958f6b833dd6e9196958506b9a567282171d694aa2a55212a0d0f0bd78593c3d6e099706d7b5d23152b0c1904e785f3dc129d2958422b725418320a97065b8273c2f9eace10487772573a2ae4950f9a87d5c19ae0b770fbb82d7c197e0bbf7a24792561002163d4e8ab6524143216190f0c82464192e1697045b82adc2d9e0bcf684ac24bd33899095859ca8253c12b0c456cc468257ce2abf15044e8225d9629bf158b1ea7455762a1f350f5e87d5c19ae0b770fbb832fc177e9018f38ac255c12ee175f06ef83115a901bb158400bac541102ab14f58afda25562b0c456ad072c563caa9d15044e87c5c149e1e8f0f0785a3c191e1f370fc785d94188aae60ce8ac78f41aa6167d0f3e825f4158616c30f618270c12660d33051b858dc2fee1ff70b9785f7c3d7e09ff0fff836f410fa08330bd68311417d2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe634f886e043411ca0d570f3b87b3c17be0a3f652a60437dc1a0d2f05578311417d2e3b4f706c3004149294f50b2082504132208510628829441a5217170b4b82d5c19ae0837069b82cdc10820829062282fa42f5ab6250bb0bf0343daee6951d62b53d3f81b0a0d5a7a8225c3caa9d150fb287a751fea0b391a558bb6505c2c8717dda87dcc2de615f31bfc8375c2fae0865047987bcc3be617977a7a8295c2cb61edb0f4d8d6042c2a419704338370c10ae0c3b052285c1c2ff18ff586cb92f750dea0dd70576879543c7a9d153c40b8945f3ea0a230bcb8791535520a7959faa28442ef9b3f58f1e8354d3a2a086706338299c1876163b049d87b9c3ff61e87040b8fa843ca616530bf187a0c16665eaf0f39825cc130a0d38fcfac79543c7a16634e8a8288c2f2ed1210f22a6aa410ae0a7919eb820e42efa086706338299c1876163b049d85c1c11ce1ee70fdd8205c11123ea104248794c186a17e3541461bd73a2a0d4d7a7a85f5c15da0cdd053abfa05c4a27def047aa8bd42f2eacf574f068bd63caa1e3d4e8a8791535520a7904c1a33d41819acf5d7208308d7a218cf5cc488231be9eb9d154ad46d3d619128f74ea7ae42d5716994f5cc7a8235c179e175f055f85efc188a17ad63f4663d62c7a09534e8aafdd4157a16bd06b182b4c3c6e0c4505f485eb56c4a17614e326fdd7f2ea0c450bd682fa5cf6af77555ba63dd63e3abf94fbbac20042c7a9d150f40828642c321e19048c8325c116e) (ReplayFast.packedGroup 0 0xbe90bd6bc435021a08e506ab879dc3d9e0dcf0faf82f7c147e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 63, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 4 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124)) (b8 : f 8 = true) (b13 : f 13 = true) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 65, 84, 87, 93, 97, 106, 109, 113, 120, 128, 144, 213, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| neg 32 ||| pos 42 ||| neg 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 54 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 27 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 87 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 109 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h109 : (2 ^ 109 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h27, h65, h84, h87, h93, h97, h106, h109, h113, h120, h128, h144, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b13 b32 b42 b43 b46 b48 b53 b54 b56 b60 b64 b72 b106 b124

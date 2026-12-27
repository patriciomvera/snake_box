import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112710479093893) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 113811198828687)))) (.fork (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48932092846103) (.fork (leaf 48932092846101) (leaf 84626873552489231146975240))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929289)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 1812094987) (leaf 3959644179)))))) (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 14698127515) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 14698143899) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 122606218076311)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 106113677910169)) (.fork (leaf 106113677893785) (.fork (leaf 125736550106432867944038544) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274414894044227608610) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 31338833174565) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402121)) (.fork (leaf 128104447385737) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59926403964941) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 59926403915789) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 34637770711055) (leaf 61027123585063)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 64325524299827) (leaf 33538661720085)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)))) (.fork (.fork (leaf 99517816152213) (leaf 134702322573477)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424767508503)))) (.fork (.fork (leaf 34638307680279) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322675) (leaf 135802505322663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (leaf 35737953443865)) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 136902151184567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))) (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115943860034904130))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 127008023109831) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 57730333745223)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107132035269)) (.fork (leaf 114912455598217) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 59929625468997) (leaf 51132458639373)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827885064449117683724)) (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 121510062301325))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 1695823)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330887) (leaf 52232104501263)))))) (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 61029271330831)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 131406606508239) (.fork (leaf 1712209) (leaf 62128917192783))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088)))) (.fork (.fork (leaf 1744981) (leaf 64327672078421)) (.fork (leaf 51133264076821) (.fork (leaf 51132995510293) (leaf 102762974708232082422267924)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134704470319301) (leaf 117112149942421)) (.fork (leaf 134705007206597) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804116164807) (leaf 118211661586583)) (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 53332287234073) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789603) (leaf 15772475619))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425509)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676557187077582258228) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 69826975162423)))) (.fork (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 136905775554793)))) (.fork (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))))) (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (leaf 4227385)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4243787)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4309327) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4260185)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (leaf 4325725)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4309357) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4325759) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4456841)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4456865) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4489649)) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4555191) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4424133) (leaf 4407751)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4538837) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4538839)) (.fork (leaf 4424157) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13691347020) (.fork (leaf 1794059) (leaf 1794187))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))) (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (leaf 10201292824)) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))) (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 100067235512366) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 112161863598126)) (.fork (leaf 14698266670) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 14698315828) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))))) (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x9680a2702dd041e00800848870e421028102c0439024881d440eaa0ebe03b103b380ed0076a076b02018080c09172651a34991a4e8694434b21a241a2c068c068f035380db406a506d3835581b1c0dce30e581d910ac0e1ca02eb03abd0a8453b2638fb81993bc10618ac0845f08284158117cc866a70c6a17e817ec064c032681938193c0670076b83c3c0f120f5e03f403f980ffc0fff02fa82fbc0cd83f3d46271867909ca0c5607f7b86a1150c0bb622e3d5a9824423cbd795c053d1e62a2e7c0ba2619f1ee1092784a7dd6383dd215810a8461950797b86581fdec7fca76505d268fd047c30c7a2c98175e4a41198c3d4287f7a21be9d94100117cce17c4206825bc097004b9025d01d581dbc077003d081e880f4807a907ab81ebada3d8591150e0ebf03bd03bdc1e8c07dd03ef03f1c0fca0fcf30b7949bc7b351d548edc87e0436d21a240d7a2063429c014f40a740a77a79f04004244384610818045803a903b7c1dec077e078381e180f100807048b01238c23a076d7090213940ac08a8630a5a2e7c176c57590f01614670a381e0145e358220ba15d66be0633d130930acec115ebed64344835dc0db42be2437221b950dcc8d16034601a340d2406a506ab035fc13ac84ea70971848422342f990cd4c58a022201304341885fc466ba05ca65d214e8471287785f722d1d82d223f382b021dc90a8375ce0ac0847c308c975d03b955831c1357b3cbe5260df429c015810a84056045430150014fe610c2a8a078ca9b581221c1da078c43d921ec595acbcae0493a1a791a7e8689034601a441a4c0d36035a01af40dac0d170457a813050fa0400422321068083208ff682fa15347788813a0910c75523b736ac48c3286da46dbb604d0d12068c0368034fc124ebcac174d04014244b8171104e0414021e810f8126e049c03b481db00b785eb8304e354500eb0e047303821221164c086f29c303a9d95acbcae0493a1a791a7e8689034601a441a4c06b4068b8359c115c88af6d5b2100117ce8b3f282faa1f408a0067903aca11190eb4998b020d010644ab660a50607226580c7a0caf2c3f94b485f32185409ba1d4444ef2182409920eb742a6d05caf51a10010910856045f3a1394c0e6847c256b2f2b8189c33db0493b3fd80eca869e469fb4e180d12068c06930345c4ab608ae4457b81e80ecca30e0222010390eb2844d028b160ab037c2f9d0b044d1f543e816380eb2d82a181d604727fb181b0a3be1d96181c84f0426e875a859314e18b0b4e067296d076682b022f9d0b044d1f6fe101d650a2c582a0278218944ab6303ac0ae8b9f2bc596378b04178c217ce8cd67010218100c0a0c9f0328019d40cec078a02de154501eece0487023b3cab0232313a68cc333d0e8c8e8e43a421d250de40de706f701be00de20736071381cb80e0a603403fc34b68c0603fdea3b285d203cc2fffd468c12210ac08582268faad19c0488571028b056ec1f0e87985442c7a08200a13c509e08846781d0489466b37ec9093a0a8f02a4015240a94077c07a383efc0fcc0ce72a8a03d9d0b78580668ef8122117ce864803f0a18c4bfbe886f1208a1e450de28de646f7af2b80de40de7037c0249d1c5e0e7e074381d181c6e073e034f234fd98e006890346034981a2e08ae4457a225c10fe5fe507e3211101efc89ff44fda184863f42f9d50fa045007bf21f19a4ba741a0910dfcd03c8b2b59795c0927434f234fd0d12068c06930345c115c889729b38a1f408a05fbc7119047c296d03f190b044d1942d697ef0bf840f7e681c9435e68fc1221510a09274443022bd40dc1a520ac08516028a83df90f8caf4a0228019146e28ad0f30e50489466b216f0bf2885dd05df01e141eac0fde07fd024b8aa2807b8696d01fe59a32b3db03fb371bca76485821208a21b80de286f206ff81cd40b888b87432c846d8200a2f9dbebc882e04bb812f00ee207ac2fb581e69a5b4048842b023359bee8847c256b2f2b8189c0927434f234fd0d12068c06930345ca0bea87d033c83cdd0a2c1ae213bd0f176fb89477c7a7415810c62086f2e942277d096b3ade0910c76e6d58836dd28400f4f434603cdd1a7e5d800493ae550aa643c5eb1bc55140200a1225be7c845c022e81178117c0f0e020801048092a092f0773377fcbe90847c0242a12196300b3db65d1076e656b2313867b607816fa08c336941c2cfc619a3c38b4d35f36423e12b5979580c4e19ed96bd9bb8f7672be605d7303c63477cbb48acd7abfb07b96f969477ed7b42c980c6252da293dcd19820022f990ae8057502bb02bb81d8c0efe03d283ef80fda0fdf03f901014081005f602fc163d8aeae87b445cf97b24bdcc5f0e03f537c04be061e4a18ac102b4362a36390d12068c034f0375c0d2806e5165a08ae859308da6abb4122108f8053d02e901fa9b2b4da136f7ba1288153f54ae091089274802a1a850d120d1e0348834980d7a0dc70377022bdb1f80446454f013e458da192a09108560429c02a180a80079247cfa17480fd4d95a6d09a2a5c0a9a054c0493a40150d428689068f01b841b8e06ee2c7e569482002122117cc894f024516d42f61c15810ba005d103f521e49150d5976080284896f4a2209c08280937024e01da40ed85eb82f16deb585cf947640bb01d960b785d1842b117a99bb1007656f51a21bc1d4ecad66c5d8227ca0becffd24f5504faec401d95bd4455140eb104e50318961699fec5e9b6c5d92b5a2f041d990b040b375f3ba16241a4c8689a6850be7466b3792d0c080605064f819400ca40674033a819d80f145e862f16de8385cf947640bb01fe2bd0255141eed048942b0216f0ba30de5b2f3401fe10c623c5b43a323a390e9286f206f381be00e0c0722038281279bcd20798429e01f550aa5169e7ffe55620912d1d959ed963180ba42f5807fba1e611f0ebfff1468a1c09a510381a67948c4e03188bd6095ac07f847c3a1e61b18c0866021a87d017ffe0ff762d3378ac378c122519acdd962c6f178c9151e054802a481df00fcc582045cf978b4bc7855141ecf5d8803f0a18c40b785d186bf58227c174cb7145c1806d2af1722e7ca3b205d6aec15e2c429c5d72af155d72a944c2de8200a1225bbfa845c022e81178117c0936078701040082404952f0c03b998edc853d053b850822a641394bbfe5e0403b732b590a780a7606270cf6c1dde877943c0a2f9d8bac255b18668198878ae8a6e42c22f5a823e01219090ab2e859edc57f838131d35425c122519acddd942ee82ef81ff45ddc03dc377c80f2cdd88b8df0be7656b214f014ec0c4e19ed83e990fb487f66bae21964482286f146f7a1bc80df0073503a301cf8170e8ccf42c2289ca3b7214f428412c1a17ce8cd66ed4a319818ce0634031a82ffc19cc5dcd03dcaccea30cc1394bb8c0f2e656b2313867b658bb74c55db14593018c410de5d77459f976f8a3b81f0a0ac084f6028b176c01f4e853907db2198811de4a7c22b484fdd09bc13c2bb103fba0ac08551032c811a80992052a62f71013aed09769909cb49ba99025d8803db23c9db7cf1866164c5d9c427291865bb2f56a6a3965608566b81e3195ac8c4e7047040145f3a25dc0978077107a383d580f58578b45cf975c90a705d8707a72cf6e2e8576000f3486312e9403c5d0a780a7676310560429e814e814ee0f17628ea1e811e7c84b64f9145d06a8a0313998cc1508a39749ba0b785d6345cf8176879720791079301e581e2c0f2f03cc03a9c0edc0f170797575785f3a3359ba7e860206030301c19dc0cef03b483c381eae0fdf07ff81581b8dc07b942a117531797285d2256b23138b176cc661e5cdd4107f7218c410de5d452ddedbfb8557815641f6ccd421f2d04886e82066a8200a12210ac08be743353746112de0977025e012f81d5c077107a381e941eac0f5e2e3701e690a845d24078bb74a0ba083d3a09128631043788ee84efc158195ac8c4e2e8ca1558155e055903d021e750cc4051574155bbdb92b0489466b373190a90054903d103ef80fd058204244215810cd4dc6e02f803d9d0a845ce903c8b73f80fc2b3db2dfdb6ef519ec095628770c978318821bcb7f6848842b0219a90cf85bbd45e396849155e095602ac81a240f8c86c80366814540b3c3204432005b48244215810cd4cad64627172550cf85bbd467b019e8b424d27804ab015640d120fae5b8a21f190d580d660331026dc1a4e851504f38146074148d1604bf01ac00d6a0a3f04fb03e7909923dfa08028be76e5c215d015de057802bc83b1c1dfe07a407ef03f981fce0826b19f0489466b371690bba0bbe076781e140f5207ed03ff03ff8b906bcb942e912b590fec8c4e2e3701ee178ec575c5208a1bc51bcc8def43790379c0df00711039a81d180e4a073e263817250b177719a0cd4867c2ddea2f1ca4f0055602ac81fe50fb487ca42c101988136e4c6945c3a27790a4b1c860ac087964543019a9b8dc5c6f59ed8bd607dacdbfb4344819f0b77a8cf6033d01a201acc0aaf064bb41ba2105719c3fb419a98edcdab1036d31cc50d12067c341b32eaaeb904004244370c8341acf444457222bd0d120ab60254011306d5044ca17ce8cd66df7a1930193e06500328819480ed8078a03d701fc80800848842b021780b82ecad66510831380ff0b3ca2e13970c8115c88af425402558113c044c1b54010390d1086890d06b6ac408880f764cc581508e8242f991a4c8d274344834580db4527706d3817f10bcc860845e5066a45e3819f0b77abc79239882abc0ab20b8763b701f71b5ee07cc439b23dd92b467d0a09108560433521e61150c3fff2dfda19f00cf45bbd6d0921558155e0956034481f716e288d661ff4a23bc1a4e851803922345852e206f203eaa1c08a46c55bd1a4c8d27434a21a550d120d16034601a341b4e06d2036c5bcbaddd16f951dae0789104203cbd7e7aabf9062712905156c19a9adde156f46932349d0d288695434b21a241a2c068c0346834780d3c0da706c701b481afe06d806e716f1cb7968cf624640325db77c17ca2ba205e642f9363185d34100117cc857502bb03b181dfc58f62baba7c583da4cf6c5d3419a90cf85b65159d040045f3211f0797285d22dd8231387e7a56ef2da84ad68200212210cd4db57459f96e18b71c856104ab012a4b424b71443448349d0d28869646c381b201a2c068c068f034bc1b4e069c06e70179911fe8cf60232ae8000804040502c60167ad07455bd0cd48d27434aa34580d1a0da706bfb44dadae8100109108be6433536d90b424c731034483598b6ca0ace4557825586e288d27434b234581a3c06b506d3837380bcc866c067b019e8adde05181d000325d147e8c162da805fca39b0d7f85f3215349fbecf444d06a369d0bf562820cd48cd702f32369d1a2c0d272adf04004244a2f99b5ea8495024b16d390aec0aeeb41d040045f336d19097004b9025d01eb417dd5b7a0ac08be6433536bed0c9a064e064f02fbc0cd80fef47fb2b8b8b5a8246307dba29fc465e5b3203dd29046c70c8cbc619a5b1903ea219648bac08d72d922227ca3b8371442a82349d1a2c35da0802b78a42ab02abc0ab205e007dba3e5d171c866222ec2550824436c1cb424b78a434481558155e04ac02ac817801b0e06cd07dba3e5d0cc424564320155e43254158417ae089f2c51130216e28daff541e8d268200211f411bc3ddb0a434ad66c5d81fd1aa296aea94341582b5d815820ac0daea2b7796b380fd4078103b281fd1b56207b642a158e08244a158117cc866a42fd01938193c0ed703c4812790e0c8708437901be00e8c074d086392bf514fe0fb7446f8a4611adc8d6f4344834581a4c0d3ea079048942b035bbcb56a5ac4476303bf81f3e849e42a0457582b032b59b56c5abb6d5881f491e0c054022ba99faac5d815811edc8f0602a151bfac5d8766ad5823b180eccd8bb95ad04e5aa45040045f336a28b424c73103448375cb53c8576057703bf8080a040802fb017e098b4d8f32d0987b48244219a995acc76e2d470de29156c09560338adc51b4d286964607834783a888dceabc5056042a1029fca4f01eca0912856045f3219a90ac2054d054b9699095ac9ce8434481a881a9c06ac0358835b80db40dd70ae8949dc13cc476e02fe219c5a5220c0f033f169a50ae005422d32a3b98196c94fe09129d58024f362ec7834989c2b0412250ac08efe2c79812790f68870647072383d0e1086f206f381bd40df00746071b81cf00e9a4c70086392bf50ad00a7f07d7a237cb4505a384344834981a6c06a906d30371c115cc2e8047fa225c113c064a428e83e390c8009cf44d38a1e833521a780d440d6e06eb837782ba24c8f4338a22780cfc0f8e4e88232d81a0e8640a52d066a435ea1af91afc8d7f4344834580d18068d06b70375c1b4e069c034a81b980ce288ff6174028dc0c948cfe48c55a0eb4170488469301af4a0de22ba17ae089f154d371482b023359b3220f9f42a001964830645752cd203f5d0b0459ed4818239d90e78873d505f21bc80dea0dee033902a980e1a072103a301d381d2e072021b1b144aa41412250ac0d87c12ad96784093cd9b52cf0366d8157c08ae42280f8e846bbec68200a12210cd48f7f6cdb022b9115e88970228022181f1c89274802a34f90d428689068b034781a5c0d36035e8371c0d3206ee02328d7e40ce2863a0325217800c800b8e441f020bd085a59b8437901d186576cc706e310715071b2b44965e0d268200a158119acb9b642a881bc80e9440d847472379c0e440e9e292e219c817bc1b56441fa51e82f201221124e9005469f21a241a2c0d260697034d80d4806a9035e81a64115e8465056721110544adc4e0910d989056721af51afe86890346964fc802d661cb1f83f5e09108b3f2cb9a1184b26c09274802a34f90d120d160348834980d520d4f0457a22b9088c897f04e7a14104db565a10bca04886c9b0249d200a8d3e4344834581a6c06994f3704886cad8249d200a8d3f4350a1a240d180d1e035a0373c1ace06ee7137529a739d05604335356a515be0570056b8150014fe0f9f47d7b6474b27c854c2ca102b390ab005e50338a375d0d120d36035a0373c194eef2209108d7f434681a5551b419a9b24c59366a92a2abcb23e8c4e14cf2b6b82442249d200a86890348834981abe06bd0457a2b39088c8aae02ac025fc9674863a3029054d054b9647c200a8689034883499515d5495189ca5b20912866a466b363f1129e5525446f831382060866405e38fb591cec873c434481bc80dea0dd7038481d381c1e0e970338a12790cfc05e0033c219f50c6c0c9756a6a1b9510ff54a2a53205e40802a1a241a4c552a115f58f305b7812d2babc1581173e58ea03c9217480fd4854210c389046b78415810a8258e503f5221beb7852dad417ebd6528fda8c9a9c4560887f7149b83db4100517ce85740577815e00af20ec703bf03bfc1f7e0fde03f803f9c104c04b42c3d22e7caa2807b56c62211f0b18e85d0a3bf58c51fad33db6187086fa4f50560479332b59944205d106270f2b80a8458ba68c1a04c83353417d19ae06792c44232980cb207d0429e01534b13886f2039a962880be00be643352178019ec05c46979022fc3a888c16148d06b4435aa1a241a2c069e0693d03c8244a19a919ac8701038f01c901cde074a028c819e1197c0b9742e72257c0d0a08f76634a33d8136e4a2d1f1f588643795885839acd4383a50431c0cd28e8e46f381cda6a1c33591c5ea05f86b307355b890736ac34361cc1e4cd75828ec9609d10de3f5a95acd28023b832afc189c0fd6429c029d80be485d802f53c01ac14347641fac8631277e31dc10a7805d803e821780166e86590396b00285c3c100509128414021e821f80938076903b601d9595805840423e12b59a6d647705e5712afc0a780a7602ec14e186648875d4fa101d69afcb4d6e1d4e8bb62562b4d9c0ecc8be742c10c3344ab645bb42c70fd54181c8c0f0657875117400863602f0130640b58c5a486c70560428b1a15abac147640eb00f7603da81ee41dcc07b8ae730489466b21274151e054802a481d800ef80fbf03f301fa4b00c57581ecf117c436d236dd64789420034481a3036b08d26036b034fc0dda389699590560427281508a3b207e1431895fb94822886f021a01bc50f2286f223b821c840a780a7602ec03e791f5c86591e24b32450cc32106afc885d623b8214f014ec0f9e47d7219640cc52106178f26c20f228bb62562a16f0a6ce048842b022f991f8c85822bd4a25f8af828ae602b88cb648bda0f9e47d7214e4af903339059bb435c0b120f7e454b92d1a985c2f9d0e58872e4379037b81cec074898d94b202bdb1347d0e5c8e5e651b837b80df00748038a131c02784100517ce8b1e02c703039099a0caf0417b2bf00de2890e437902e58ad142f9daf224b202bca82cdd7eaa058e06072303c195e1d445d00218d80c288e7e473fa1bc81bce06f1070315bb872f328dc0df0071413bf05604573015c409e287144b1dd0dd8200a158117ce8977025e03ab80ee20f4707ab01eb01ebe576e2bb6a1394a3b20f4e6bb983c5d0a82063105db0277d0e22cd2f1c4f0560656b31dc1189c0542aec7576c2b8b879a8272947641e9c886f078bb2b598ee08c4e029c014f014ec05d87631078107f701fe00fed5d5e1ff43ba629bf07b8862b4f4bab8ac76e820035c38ae788405020401ed1144c573d03f535cbdae8007926443214f47972570c4244236bd0db0cbab034601a3472c52ed60ac08a8605db22eeab7f066aab9d2289e8ecc289c0ac0d7292b9781ed999040f27454310b9d189c31eea82305606b04214e00a800a86053fd65aab8c01ed9ae464ad602ea1171c3c643138ae36847c1e5712afc8ee0853802ec381882b021e31643cb336705f18628c30917c436d236dd647886890346034981a7f1d6609ca0a27ae1105f26478ae0d099371dbe0ac085422b80a18c4ade0a41142eb19b68335349b90fd4d6f12445a1b151b1c868903460375c1b5e06e502f92325d192c868131a10c4e96fd0b26a765040045f32103412de04b8025c812e80eac0ede03b801e880f4807a907ab81eb817dc0a272b4d22e7cad5207996b5d31861189c4a4162e3812210ac08f1642e8814f4795c47814354a1aa91aac8689068b01a300d3c528206d381a500dca0927479fa253c14fe06621197949f885d054e60f3905606b5683c590ba4053d03d33582114fe3cae079fb4a090d1206a98f030560454311d54aaec1e9a0ac084e52b5101508ace085d228ef0f16ab4e03c590ba43c7803d32861d208c15810a82f596acde07996b44215810a840a27ad25066a5dda067182442f5941e2cc767078b31e6d0a78079e5e8f959d03d3415810a8456704513959d81e2cd67d42b882ebc519220bf96cd0baf28fd92a8d175e28c928fba82fe330c11f0795c4ab802f9258f06986d33aa7641e9a09ca0a2605b7959701e2cd662429c014e814ee0f3f43cf32a888eaa1e9aa9709032062b01e99176c45c7ac11047c029ec79bab2801e540f18a08403c801db40f240ea6051302dbea8a412210cd4d64c02ee564583af01de80fba0fce07b322898a77e818e09108be643353589d0bf4064e064f01da81e1e07ba47dba1f51144c0b6f1e57158c0124e8aaf1231235b90d12f85e08008d3e469fb1d451a2c068c0463035bc1a2e95460800d621440b03abd144c0b6faaa50a27020022f990b74561343be81014081005f602fc149e47972478717fb4bb68200212218ee08807048b01dc99a90d4a82ab3234d9a77332da20f055a903da01e641d5e077207b301ee80bac55fd44b3d5e085b79576c144e0be7433535785167e55e0423e12b59189c477042e88f2b84ab64ff602c102cdd0b12058e29a1230390d120c0f06e387511a0308cf6740155df2a09878ca56b231380c900bdfab15040145f3a192017be05642a0981e31787c8a76256b3060c0f648c4e03310f0fc619a065927fb10d8d8f0ad58403a323a390de40de7073781d001cfe55b405bba16348b76858402c2903d9181c882f42db013883134100517ce8582059ba2c780b1c082f4607211b0a7688b4e171d0be6433522898aaec85fa033801da81e1e066c05b781758ab200ff6425a0fcf5189c05bc2aae13fd80b040f2f459ba1624795c2b3da685064805ef82cfcaaf03f3d462713fd88eac255b23c2ac334a4fe8e67439a21bc80dea074a07478431c81b0acc743342170a60cc1685c99c259ca8263cbe16de54d92a89812d0080084886a8e95480aaaa840c048f0201c122c05d62aaf9504c704c8d37434e234580d180692034a2a2baaad932d8541cd53009130c4e08be21b690d120d362a08aa0e820035545102c23229947040045f3354510aec0aee07bfa1758aa620fd742de0160817ced53a12ad916ed163c058e22e2a3039218e8caf031e8e23c3a5419a9189c3ed6434481b34a5208cd7166416ab823e2d45859fd52eaa08b53888184d33d0c7205a40909d2908cbea1691dd9c1a30129c869c6fff048844a78122a63451861a54645f20ebc077a03eed3dc829e814e814ee53c229e614f20aa2887906a8287ce8e3d4619820022f99081a04b9025d01d501dbc07a1025a154110a7a0a77078b21e79176d4fca091085606a66a11f08c328c4e23cdaf2b88f028b9f02e881aa50d548d564344834580d1819b6034f14a08a4fc0da7034a01b94124e8f3f43ce2253c85d0066202ae019290c8005e048ad0e76439e21bc80dea0702070788e24121ebe76121d040045f3213d8a96e840d025c012e80ea80ede03d0812d0a99854141e2d047c029e952e48f0286a94355235590d120d1603460375c0d600da7034a01b94911a4c92217414a34325417463cdd0b7c27454f5ca82e847c04b3952b50ebc077a03ee8818d237b288e0bac04006a50a1030541c8d36434e21a240d1806da06eb81b949fdc10010910d49b440b010e810ec5b1aa93253c395ad040045f3215d815dc04050204017d80bf0544707cfb060ca8f29030473b21cf50de40dee038681c840e8c0720032c90d8d08028560505f21988154c051a0527a14a1108c40d6a8d28a9e02a7151aca8bac5752a3721a241a4c08af42221a0d8244b50f439f040160ba252799663066a6a2d949e4a8bad056190182b39192e8c96662b01a080c7550627972322e976b04895866915d40cb25451434481b34a87a049e44a7acb78200a3498115e844407eba16088b768b1e0417a1781e21c2a5c12fe542e434481a780d5806cd06eb94a410c7550e609128494049f13050802d50c90d608d16069381b90115c9c4d0c95321f44fd2279d110d2f5e09108d2603548357c0d7a08af44572273d159c8886044f81410124e8d3e4350234580d1a0d4f06af026d913ce488d967553b80ce353e02a07a1e49176c2bf725c48560968e88e2545954f88a7d253f82a0421db5643053f2a7ed540118f71500d1d4cd3f21d6d12b929e1c59c854b825fca7f812b929e1c58a8200212210874087709f50d5f69f386b082002122108b208b69979333660c1840c11cec873c437901bd40e040e0f667706b4435aa1a241a2c06da06eb81b909fdc34fd94804ac60ebc077a03ee812d040c686bd434481b6822f91c960aca053d029d029dca78453c829e614f110fac8790655107ce990e83a990eb8c18e1d6d076d477721de16431063a8c32942022f9079247cfb2a887d7c1af51afc8689034601b6822f94a2a216045f2091086ee468f01a84ab04196009a018520ac084e502a1018c4a6fc538842b034e1d0ae2057202b6014540bac475627fb14e180b04155f459ba100517cea55b02c702c78598e8c0e4417a1d191d1c8caf026681bc81bce09df470f81c281cfe04e4430a2f0d90b500b4e340105d6a36d05d69fef0cd64388a389d3a10d18c4379037b80cbd45d209128cd645db817740bbc0bbe05df83b381e0e07a907e381fb40ffc049802eb14cb00f2c896705b7d36a8513d21a82d694ce5a6cc8a27a641056043fcb4cf0795c4ffd0b1e01608a5dad35b03e5214569ab41914a6ae9a2142f8509ba3a050188281142b0166e858929a121a241abe0dc7280c218e8153c064a5d00019003a88b2344279062f40fb48a76a1450488434f01b200d9a092742cf2cc88288014440a24e23a95ac85100288814480f9487c15043a1c491bce07360e5686e210b0874d608f804b40513816f00b7452e3696c22c780b1c058902c694c7da30675da0910856045f321fe50b0452aa295bb4bb515cc0571286e813c512fc4c9107d331808152e07da65a3014e4235452fd434481ad00da00dcf05d314bfc944084a1283dae0e8523418e80bca471e0cd486ac06eb8279c0ce2b21f651f01ac135768d1603688ba685f3217d00c2c3a004883505e8200a15810f82851623af140e4399e8b37442f068ba96e4c2c441104b0f03fca1f0594b850c3711b07ca43229b7190263460d04454b4d0de44b0a42c294aa859bc158117ce8702038881cb0166e858402c294b10181cd2bc28e2a13c108d40571121f0401473ba1cf91bce06f8039c037bc4ef4173208028be744df81890337220be17cecb202550a303908d24b0a657e01bc821fe0711039a94725184e2e1e0e58872d43790379c96148736023485c4836d236dd0db886890346034781a4c0d3f03472d4b8344d29086e3a1a240bc8401609108897025402879134f4166113c67f20cd48dd70cffcc158335219c50d04b1ee1a2ef87e0de41c260de40de7038301c2885bc127a0bc0f1220d3c0d6e4da54a219e9705ad16ef069e0358922e645bccc668dfd34f07934313a5e4c2abdbc5412210cd4869e06eb837782ba20927682d067183ef4fdea929349690b7251dd28eca2e7c0ba04a41025a1497d417e873e437c037bc3e81497a9f68076d9a3309965bf1056066aa8cd683c0012d016de3d650793b2b59189c05d46e1704b402dd147980f0051fd46271487096cc0f275e57015810cd485d425b68956c336c256303e434644a44c857202b601458a0aed034650b931c10f808a9728dc019c50e8c8e8e43e8a19f80de40de7032c81d281d3c3a07431b031d886cc1fd296ee4753264481f010fa2c770454b94091939e49ec207152190793a1746828c11f0a42cd1db6631056058f7142b5336c2896146492d5d0fb28515028b01f210f808aae111f21af51afe8689034681b681bae0dde037302f180bc415d1642f4ad628fa0f2791c4acc611c1e90bc417f28c9105f866da5abc10050912b1f910c392d99417e8e76439e21bc80dea0702070788e245078f4cea3ba51d945cf81740a3be876d63ad510b99edcd19a3ad4b6682e951d9863b34cf85cf8c7b99e968c4f031489de10db48db7434481a300d8206c506d301b581b8e0d3f9ebd0b2605b7d1bf8200a45c5105ec5e40e210560438681c4409e089df428b09a68318812d0a2148b3f28c122e7c703346da0cd4d1913385475627fb0158117ce8cd6432402f7c9fdea55b263831e150ae4056c028b01d191d1c8e8f43790379c0dea074a03a203a780e680b7742c68f1b59a3e858402c28baac181c8c7f253aa19180cf086568f4904884377260711a3c089e2f850be74388a389d0de40dee073b01d20181c8caf81b11cec39ef4f2f68a714594995c066a4ec621b590db0868903468375c0dcc067158fcd17083a501d200cf0865681b1516e4437cb6682b02df4c336c4fef428a814580f1c878d4322477a823e01784a2c005e405e3ca22836b21a240d3c06da06eb8377809108be643353453c0ce2c8ca1e570249da0b405fc430422e9831ca6f882002122108b2045a0403943b0a21885d627fb11d58a24405f242f0017a89fde8560432402f7c0ae2056c028b0c3344ab64785660c931c10e8c8e8e4747a1bc81bce06f50737837ec0e14073405bba163478dac5bb45cbb168c0b820896129d056045f3236b91b5e8d16034601a940d60069c0240a2b1c14ec053c03bc23bb98c4885160773a31d8088809fa460b098fa851876da5b3076da875a1e09a1d805d80200a2f9d0b044ff623ab02cdd96da30cd12ad82c780b1c4fe852b1931c1105e8c0e43a3213340bc006f204efb168c1c3e3c3609c90dce4ae9371482eb3824a85292b580b5a4a9f45cf8df4c5eb050c3286201e510f1ad03902c11435c59bc1c451c4e86f206f7039d80e90b31e08028b1e02c7042ec339e84f1431e81c450e2486f206f381bc41cbe06f90398839fc105e8b3e0e080614a8614b98a52e198b8200a158117ce857111c4a1c191c1c8e0f633092b990de40de7037a81c440e2006f4039e0958c09e08431031284e4998c32af8396239790de406f80378839d80e28958ea0b0886f05db509185f32371c341a863a08e3ae800182c75120cd48450284a9417d19ae063a945b088602f2811595a1e68520ac0d085683f015819730caf551c4a12d4096c0b1e0383274be2d3541fc17cecb98657aa8e250b1c42fa0ac0857102b90a3265d3412210914054e0443027e91abe86b04344834580d7c06e4218c064a84ab0ace820021b911b9c8d16068f034bc0d6a06960457341840898505c5904840e8200329a82324683280c41b200b3c65a60a44ca6b148d0ab6646d05390a6305bca0a14bb80ac106bd436021a241a3c06d92c754abf2c7947fca099048842f931dbc8dac2e9ca05e8dc74372a1b991b9c8689034601a341a3c069e036901b600d2c1a2145d321221795c3e77124f072c472f21bc80df006f195a5056042b90145891ceca17a049056067fba15c40ae40569028a81458a022bcae24e33285e80c41221a03c0927434f21a241a4ce5560cd4889e02ac860700ce285ec93cf04884d06b3d110d120c87034f06344c3942f990f28878e42c1140009a3e85890322811400c949872430401a243a888d2606170601c22b41cb91bdc074898e30488436b21a240d3c0927444f985aa3ab4fef839621cb90de40dee03a501d20218f31c608028be765b68956c9fd084f042c2c77b8200a2f9d96da255b0278a13c18b76858e02189990963b84888244219a9150e054402a282a381d7e077a03d083d180fba07e507e703f3c16de4f7427e2a31380c6207e067a5a2e7c0ba40790513520dca7d981f819f7a8b9f02e9066d80f209f4096cd4f4b431489de10db486dc4344834781a4c068e9ed10baf41250560459313e3d0ae2057202b4814540a2c07c543df212d09ee60ace631901f59080285d60cdb01988514e24110e84019a1787e4a4203a323a390f2086f206f3814f00e480e7f03e731a409430277e0bac19b612089327c0facc63223a701e4112ce0ace435ea1af90d120d16035812db44ab64b770278a13c14ac607be44bf0269c0f8a89f6431c464782a10560835ea1af91afe8689068b01a340db406b00373132956468434609683507231e01e41175e34080cdb1327c663028c996af04b402f933d690bc53d5a32aa474827aaa179417acaa7e0cd485e6467b0192917ae040042442249d16bc0807685d0488677b215900aca4f4042488124a656c19a90bcc867154bd8da6824433c85123e04902796a1b950dcc8dce434601a341a3c0d8e036c01a58165c85f245af88aea52d878942f942f990cd48c97464b264049e4885f41fa8867b672c42f997e94ce0c625d4f0f05f333c711b8eceb00dcb0be6464b33c440be486d646d7a1a240d1806da06c70c4b82fe4c6ec9d702f9a7ea205f245f333c0c192e8c96430602cbd1b1c868c034a016c5b8a410011b8e86e5434481a300d100d8e9de7040145f3a2bbc0c0c0eff03ef4e158244219a90bb93bc2165c8b2f42bf45ca824422f990cd4ceb94543815100a8a075e075f81de81dee0f4603ef03f1c0fca0fcf276b2144809680ace435ea35fd0d12068d036d01b9884f415810f7c8a27276201e41150c0baf276403d999a824eca56af108c83f1216f16a2c15810a2c281d11c4ceb184b382b390d7a8d7e434481a300d10069c06c7024199aa2120a144f3aae0db441720e228e274379037b80e0c0704997b226a95530689034601b681b1c4dc70bf90400424422f999c328cb6273ea102408740876021e0245c9d1c4e962706139b8192c8dc7434481b680bf88c37165d0be643352335c9b460c96430c817f19d0836da17cc85f4273f936980cd4ce83064b233f80ce286ec468b27798372234581b4e4e180bcd0c6f057b2d4d8200212219c628458022c822d8116e0752076f83bd80efc0f0703c301e20096939b217cccd530cd50be643353393c192e8c965736833f80c324e5f4637018e80bf890b0957b066a4338aaa7d1bae86380344929a66b642f990cd499010338aaa7d1bae860c034481b14597c15810cd48dc7437221b950dcc8689068b01a300d1a0dd7035a81a701afe06d826a6135210be48a86067f819c59bc00ace4290017681ddc86591fff89f04552e1dca9c504e2946e3a1b990d12068d15fe0c4bc8a4cb9b654fc2f990cd484b2095ca67891a7e86a1467f018640d180d1e0d01036dc0ddc15d4192f05bc9c030dc7434481789324c100517ce857802bc83b1c1fbc07f007f3934a879342f990cd486c546c721a240d1806da06eb81b940bf8c5c90ce304004244336599b4c8458022c822d8123c0752076f83bd80efc0f0703c301e20100e4da526e30325d0dc886e54373234580d18068d035a81a701aac06d826e4337809bbe04b40be5067c0cd5056045f3219a90bc0067a02f8814809a908eee45430176808d406590597a15e80c1c0b8e44eb01cd50ee486f213e0a1c191c4c2f1e6e241628597431b80c720be64335212d09b6205f2467b0325d1b8e86e44344834580d9006cd036d01b080b3c05fc42c09369e67fc1b591b5c86d84344834580d1a06da036101b989aa0325a16be1652096936760d8ac5901b1d0be646e3a1a240d9a06da267f85fc95fe219a919ec0c9746e7234780d2d328e0910866a66bc2371d0dc886e64344834580d1a069e06eb837781b4e06d80338b35f09afc4d8102f921799122ec4be0800848854f212b98244224582f3535e5158c4caf3d4b4caf0be50c9666b3012d05cda4d6d436d236dd0d12068c035e81bb5636c5b6109108dd74344836980bcc8916953f04004244219a910ec043c048b8321c0ce28dd7437621a241a2c0da603671355899feaa7e33d8179a0cf0855495990cfe030caa9fa3b5840085f3217f10b02061a0b29066a42f9219e819fe19c608008488422c8116809021db60bc02e1e94f87d0a0db486dc4344834780d1d1c9208028be742ba02bbc0af00579030301d880efc07a403f803f9c144f34aa0de40dee038301c10471332f60ac08a8605d793441096223894383216e80de4072c268f4d1c83188b37862702cde685d344c1faccd1117cc0fb590d12069e036d05be9c0d42cdd0c6332fa5eb1297e16de4d0a4627012d08b7633db1fad2d6f16551338c5f304cfd46e3a37390d120d1e034f01a59c0d419080b142d9e192e8c96658b0321c0c8a0f8f548d01f6109108be643352178019ec4aa16655219c58b9c88bf023501834182e0dd744a381f410d120539339530b102f1019a999aa067146eba1bb90d120d1e069301a8409108bc60ab78927a66921a241b8f172209108be6434f0361c0d9006cd036d0375c1bbc059e266082f58190e393342d922f18186e5fe60ba04a4757bf9277a30c07b588328489877722a5e591c14e814ee077853e40eee869b21a710d12068c036d0375c0dcb2b1e17ac762a0c728fce70b3328e0910b06e124f0c7761aaab2cd0dc4864196090c9763160c968200212210874087608ad0488433522a380ef5324e091089274802a1a850d120d1e036b01bb97c8d1c747b3431d9042c100521802f9e09108ace42a601534124e95d1095b053c053b01f450fb286590aaeaf0f1aa5414f63bcc15900a7a07b407b301ee80f320f6f03db216e495ac85b9062b03d980f74079907b7ca21a5d9866982b022f9d0ae40ade0334219a50cc069c60cc414d608008be642bb02bb817ee0ec607df01fb40fe204050204017d80bf00ba7261882dbc97624c514244212b012ac05f2554c86d6a61e131290a70053d029e01ed17a4c3e7e17ae066a42f921b590db086d9434481a341a3c06e603600325d159c8cf7982b0560456f11d5896da255b1e5ca15810a7a07b452b18145a4a94158116de4c14429c015880a7a053c053b011f88eac4b6d12ad81ed11f3e8faf65f38958c2aba851602b91285c113e4c085f7295d19755a16103a6a85c88b7722c90cd505606607a2abc1f5e8a7f980f4c0742b0229fc1f5e88df02f80227c93c8dc520910c756044f8dc511a4c8695434481a340d4406cd03750375c1bbc0d7f25fba12b05b342b390ac0866a42f0017c00cf804ad4338a237c1f5e865d03310341d0c800644123c0f8e82b0213940a84344b062bb2db44ab60dbe46dfa958c0d12068c07c721b341afc4bd40802a114817ae2d9a0ac0893e1e1b03ebd14ec0aae0567215300a9c0f9f5cc50f7fa5d4211f012ce0ba725d90289c0ac085bc25db214e00a7a053c053b01ed11f3e8faf6312214580a2b254a7068048863b78927832b4a3f8513867f51b5e868c06df8f2e50a7a315e0dac868905e3100583c9240ca5c5c2f9d19acca4262dd21c090e0aa07f42c701bc80df00c0e43a501d240caa6a628e964af55468a2c780b1c0702438228f200de40dee070f8389c09c813c20ac08bb625c022b9847128706438421bc80df0074603a6cafd85f3acaa466b41581164c0c5603da2150896d84b7396cb4b6d02ea0956c336d2b420a200511028903e391efea08742ea218f8513cb6485cf817480f24cb665a259f4082ed4b58a5b1a1752520cf5740f24896702e901750336c218f12ad8958c1f1c8645910d331859bd040145f3af54c94a0890f448721c191c1c9d58447701bc81bce0bfa0417a1c440e20084622e30bd6064381560447c86bd43448361c0d9006cd06ef01678646ce4ce0cd4869e4350a1a241a3c06bd0377088f90ab019c60910866a57bf8325d192ccb22031d0321c0ce28dd7434481b580be48bc6236b097f147d0c97431d1e908200a39d90e7c86f2037c01c081bde090f4487211a53bd4325d0c700c97464b218e8190e0642553f048849589157c174c4b0333fd04014378839bc2b5a20be14ee053a884110a1192d0be65faa81794192e8c964ec2909c9ee30cd68200a1c090e0886f206f701bc40e5c6cea95cc238914648a3450e048e06438221bc81bce0dee037881c381c4e072e25684adc83832383d351006f2037a81c340e22072c037a01cf009e284f0459baf5100b080585134d047c2562a1744795d2b2e1cec07140200a2f9d09e0bc6f09e34ac919ad048862e83ee7833c2195a2894325d94c2325a953eca5b02f08c8200bc9288a78fa1d960daca77f91ab0dc703352325d192c8cf6955106d646d7236bd0db08689068b01a300d1a0dd7035801ad41b1c0dbf034a81b9a462ca076551cb2cd0cd48cd703408aff82f942ebe52842eda0c74243d801617120b780488654921228128c4a85022b2fd54192c8c870b55a1a240dacbf220910866a65102335c19ec0c974373237393404868d068f01b600d2cd1fe1a4c8695434b21a240d1a0d1e06eb81b601b9cfe4a0e228e274379037b80de20706038241848200a2f9d0de20e7603a0020bd181c9088058f826fc313414e428c41064457c2f991b3e06e106e38325d18ee8c1703060b7f85f32b580335417400bc22fb9948f045034df0be6433521b590db08689034681b681bae06e6064bab58064b4f57c7ab8090e4487a1005091284750477066d945d42f990be485e205e30ae8cae8c66d994dc3139b914aa748be432bce2bc1b591b5c8689068b01ab00d6009e7911b0401439621cb90de40dee037881c10121c890f442f910e8322819291b8e8689036401b342d56859e05eb811482da41b6a3b6476325104174a3afd286c0bcc85f246d3a34586d74acf4ae8c29fc0a841eca132f17c208008be664f9215d815dc07ed0202810200bec05f807c723dfd0fd48a9e031d11d584ab6218f1208927f50d1206cd24fd04015113c05f016cd0dbe06e38315c64bc24f8110c3c360457a3ebd0d2a8a76055710c982442f2b8939e092744a79278d113c05590335217c00cf8378a5b8a211f84fac349a0f9087ca23ab0f1704ab630cd120881005091285e005e381f250b0445bb5663a2c780e8c882f43791168d28ec1a791a7e86890346034981a2e371442280a1f47bbc122519acc9a942ee82ef80fda07fe03e531dc10a780fa664d83252d8ebe07f645e381fe50cb2058202ec019a53ffa2e1e91bc866a4350a34780ddc06714322488685f3325490bf405f505f783e191f2ebf3d5442923540be485e002f51264d0d120d26069b036f818aeb46b639a0f55e3d541a200d62477042b102b1c0a780a7603ea23edd93040c5746dfa1b810d18068d034a01a763d54100109108489466b2d1ad178c092744a782278095406621b8a2349d0d288d16034601a940d60069c06c701201117e08c705bf01039131e05954215014290c80064904fd221fc92b286f2038481d1822a60666424f232b9914c12250e0c2c8c424f232b822a6c5d10ccd490124a00662d1efe494b246f324d0335419a9928c869e43448371d5b5c19a919ec0c9746e3a1b958fa0373a5eb0840045f3219a9080a05f602fc03e398f8e8b262497124b10d3c86a14344834781b8e06ee9205063a1faa8c97a484817c99220853c053b03e7d1f5ec91c4344857450ba8093e1a258956c431e3d1f786d0488469301a901abe397444c792449128c323145038456824431cd0493c1221910e868906930371c91dcc8f8192f066a436b21b610d12068d06eb81b98916619c617ccc8e742fb017e06a3848f446d7a1a301b7e315e09f2054e022b22278493c17c918aec88c1b7d04885c1a0f2c4493c12211a4c06bd0567212b0124e89462bab48df434f21a241a4c06d602f9322190b6222ba91ac04884335323540be4c8ca0338a607112af1e82919886d646d7a1b610d12068c034681a200d3806958f5504884e6585f28244217b23d0412210cd485e559d7040045f321034097004ba04bb01d580f5c0bee02fc922748f5d22d60ab2089e141d048863b30927a44e12246458c14440c88325a0cd487a663b22321c0ce28679244683cd978f005d60cdb09044913ebd26065301e790a78054d147f3c7802eb20d18627489282b0219a90a200515028b03259192e879c479b218e8ce1521e1144e3714464b216c05974144990fc1a24d76c100117cc857502bb059495fe312fa3ce214e00ac80562029e814f014ec47c602f9217800bd4487746270688464b418c43d3521d51fbf215a90b40f6703cd03dd80f6a0ee603ac01ed00f7007b143d9210050912c7ca03db219880bac3c3f086d115d40cb23c5c18668333d0e8c86f20737c0fea42c21e9642b521491d8c3cae02de01221698646d609128cd6641ca2a3c0a90054903be03ef81f7e07e907d723e798f9407e14331017580cb23a0c4667a1d190de406f10392039d87a8814d60802848942b032079082c045c022e81178117c0936077f01e280ef28eef63e501e050bac066222eb0173514dc85364737a26f8159e06f21d2f446e8200212210ac08be663f7a2c988ffa857405fb81fb40fe4040802fb017e01f5e8f9f5cba21a240d3c0d4e035881368174e462459768f47c431e255b028a8f0d91f1c893e15a1850a9e5747fba3ab2411824422f5c124e869e63b7a1a246406064a469303698115e85bc615547c723e501e981fac07f803fb01f450fb2c7d64244215810cc447d723ec119090a2c07c05d0411f690d123cad2ba335524b1e476f82ea1d0882ea3722864b2bfd81b8e86e546e72d30c0d12068c068f01a200d3806968f5547c817fb31e48314c7659a8e07ea85f321b591b5e86d8434481a300d1a069e036401b340db40dde06c7036fc0dcc0c964325218208f6285f823b18c5785f331eb50bf2476518af0be642fe230be3d1c10010910aa3e1b8a222bd6a8e249e0bd019f60910c79f45eb8f2b0493c16c9646c19db0b3d479302442289c79723cac0493a1a790d1206d68f11040045f322fdc080a040805138f2e40910c7871c1a0249d2c78d30e0dacb4ac4be3040142ce21675163c954208008be6425c012e40f328a26139f058421c70c760c95476e591e31db90db48db7434481a301a6c0d3f8c350a278e4d0a27698704e50513045f230c42cbd165c841c0214840e82450289de564289da83c289c64b4100117cc857502bb05958314b4498707a6a210dea073c21112bf6417f048844572255d58241761197c16e418ad186609e0bd4409e3069e4344834d84834cc61ead41bc81cec82fe0802a390239f90ff82002122117cc8816021d021d80bf8ad1008ad063a0c9508ef0382237b81c4e04f04278a1378137c46f7105f068d034a956f8244234980dacd1fe091086da46dba1a240d180d26035e834fc6e288ace44ab09279c1a3cc585b7c722835481b15f23c12d230c4379948501bda211090b548230be7633091ab40fc085b92376a269c09bc09be04db81f150a2246fd237f01e4112ce46784388a389d0de40dee073b01d20181c8c0f2323a1a240d7a2063429e11bc03e748e2637cc100517ce874a4ccb0e9788638176a378c100517ce84cd042303039213612122241190e218e06580331066682b022f9d19ac84f04388a1c491c4c8e2743790379c0dea0dee037881c780e480e7603a501c880e540704235f012d0144e46ce486391a61197e0661033c230398af71a720f9cc6ca03c821769e97c17480a782063435ea35f91afe8689034601a340d10069c034abcbb82b0212c40ad4238903c82289c0ba446af03e7214640a7805345031a11b82b3a35fa0cc406597473466203c82259c16de46784388a389d0de40dee03a501d20218e05d80898819a53a10865687e70aa602660293d14cc2b9e0ac08cd65d1ca32b80cf0855e0573a291c29ac100517ce89a7026f026f8136e082f460721f15181e04cd02c31191d0d1206bd06e38818d0a7807ce432c018510c6c0c975d001d448278a7d0809e0c64204bf01f15134e04de04df01f390a2210bb029e0818d0f7c86bd435f21a241a2c46474358018e04fb48e2632bc100517ce87064707a1bc80dea0711037a01cf0788413c617cec6444378a1bd11bde86f2037a81be00e220746074b81cf809e089be060722ed8898c2f990db410d121310bb61453bd2f85f3a13c509e0955d4266026f885b410010ac08515028b01f150f7c88af5b8a21104089a103a14ec053903c821f3910de0bb6666d056045f3214540a2c07c543df232180c7017f2830624110aaeaf0f00e229d084379032fc0cc2457b81b13353091104e50244219a985ce8b9f2302a2498150e0ebf077b81e841e8c0fc703f283f3c0cda0cde216a306050a7105ae862c107822c445e382b0223bc0cc405cd4737a1ce10e7286f206f381be00e040de6071f03938296605191ff4a15a8487429bd11ec20be21e6391a0cc43fe9439221c950de40de703a3039dc206019a21bce379a0910c5d01654892785d321b450da48d1603460369c0d2806e563cd08f602700a6f839221c950de40de703a3456c8cc6070a844f8e165b8a46830341a9d8514bd96d8858b040e83208c9686438c9682b022a191774100517ce99b61e2e0956c105eacc746072267c36fe3a3a78b82cde17cea8c90818066d865368702438221c1540fe86f206f701be00e94072e03a48431c166e866846131c97846b85288200a4070244c6630398c161411ac0b3745c7217110cac0b8f77cb066a62ae8504513ac868902608371c58ae0c96464ba40b40c7516320d12068c036d0375d640caa7d0d04a5f612fe455d13ad04884245024f886a2853802b1014f414ee053a8ac1056042b5015b45ef0c49617ce8cd6473b01d28181c865a0cf107064707a1c210de406f5037c01d180e78074d8ad50e77074b040c1975c15810ad4238947072383d1bce06f50392838fd432cbd622ab41b418ab61b4a0d528d56434481a300db40dd703729277a210115308a3a4532078fa3eb80fb8075d03e6a19661d64100509128560420a8105808b8045e024d03c380f140410020903bbd0ee88551032c814a10e42872243790379c1bee0e060747075d581b010e209128cd6628e914a9151e054802a48ffc03c8c100509128be7628e22bbc1d8e07d047932196408d44391439aafd7039b4fda878bc1581895c0798079703a9c0f1a8f1e432c815440cc514460c7d0d9a0802848942b022f9d86be43592278a2b980ae20cce43a323a390de40de7037881c181cec0722024f212b8896c3a3f4295211b00bc8082f43ca2138009c404f50607218f427f410050912856045f3b131889a286f2039081d18199c8ccf456b015c81a1e10c75e4d0c4b4417c0e97424f2959d0dea0620037a03039133c0c1f0295213f908d804f54270082f8244a15810e0c074a024f2431c0aba0cce4747a1bd40e5512e60912856061b1a1d191d1e86f2037a81c180e94072a024f2431c0aba0ae7428a0a2303c74100517ce899e026703039105e847802713a3f82b022f9d19acc499464f819400ca4076c02ff018000faa8f875fff8154408d40528621d21c890de40de70703442ca249b12500cb2065607d3c3d2832c8eb78200a12250ac0c46f421e810f80ed2081f020883add0eb2846a02a8819883d344359223921d211bdc06fc223a22c984f90856042b8827fd0c6c0c974372a1a301aad078e11de0438090d0560466722b993e44198a236c1c842944158188c207bc47d387a687ffe442c61e681bc88718874602b90cce8244a158117ce8cd6621aa319c0c6a0bfb05ff81f097ffe046a02a8910e90de407062216212791c0c870542ae811d01bce06f81d1fa1c880e9209a702952333912fc04ce02b9013a587ae06a947cb21a240bca67260c90070203a101d1887f0acc60ac0bfff0f4d110b10de407460667215b811df0fb60802848942b021bc40e0c07241e97a12790aba04740537aacc21ec410050912856045f3a33590bba0bbe076781e141eac0fde07fd03ff80f2c8fa643ed21f050cb205510235017150e6a8736473721bc81bce06f8037881c901cec0e8e0723814a9133c04ce0607220bd0cc20476027141ac8244a1215121e8474080d94b385f3a33591cec074a06072331833c410050ac09e9a1fff82439566043db437901d18199c8ad602b90431d625a0e974537a1bd4085aa0be080286f11e3d210b4417c10050de20e360417a138028650f2d879aa3894707aace168ecb3a14fc50e4e091285604331023bc52c443b6024f2157450dac3be437901c780a32c6e60ac0870203a101d1856603cab21daa15b83344f26968ec10050ac0bcab02ae8efdc0cd0882f42b9010b53e7c12250ac087bd43e6a154408d4439b437901c080e420528428d238fd0dea0e0f024f28e25596c12250e0c071e024f28e240a34047513c10528966b874155944100517ce857903e8211a82e3412250ac09e9a1fff90ddd0e8c8e8f437901bd40e0c071e039201d280e54049e48638157408e80ae7429b2154428cc12250ac08ccf46672f26815ac056e0863a1279625a0e97423a01bd4090a8536471f811a828cc3359218e1a240cf10cce4667a431d636a40c20e2a8e2e4379037b80e8c074c3d290e2f438c21bc81bcea89e17cc8c7742fe242c0370c16f0865a868c068b81a680d3806a60354035580d6c0d8606c701b481b6e06e904eb213a986740c9742442251c0bca05e47889048845f3219a90c1a05fc562ba1358135e0689034f01ab019ec0947542b0d7e037281bb4192c8c97617610c950d130c6617cc866a43548b15c13ac860d218d2335c0d04068114e2ac1e8c68066a836d16d882442e1503354100109108be644b7812e00972097603ab01dc00f4407a403d401ea41eae07ae0274a1aa91aac8d16034601ad41b4e069403728325d85ec0f1642e88f2b40cd48cf60f2b05e682b022a1885d085d003d32ffe80f3c8a7702df016f4290c19a90c74054e0adb8671985508af820022f9985ba84b8025c81e840f5004e95fccc1aa82242cbf82b0303bc85ac85380543041e085a9055a83f005d4859f066a4336833780f20853d8303425e616422edc0f5407e403f703fee0f650b09150e0f4603ef03f1c1f9f06420912856045f3a335982ac8a77029d10a790bbc0bbe07ab03f781ff40ffe07d321f690cc408ef02e6a39bd0e70873943790379c0df0070203a3039dc1c9c148d4573015a8199cb2bb4537a19614a8c100517ce86482142220b8097804be07a381eb01ebe0bfe030083cf90f40c2500331023bc14dc87244392a1bc81bce074203a303a580c64cbae09128560466b309c883ea854802a483e791f5cbfe94331023bc0e4886f2038101d18291a8ae6409f0be7466b21810193e0650033b01db00c0007d543ee309407ffe08ef0a46a1c110e0a8dee037c03a180e92acde20f04253212a9095c83ea8fcf2128879887a31094478bc2a1c84a21e461f8e0796429ec1568244a158119acc23c45db81778177c0ecf07ab03f1c1ff40ffe20ab214e80fb486620477817351cdec2010e710be7466b308a50c0a0c9f0328019440ca4067603b603f3c1ff63fff20ab229dc0a7407d543ee223be0034100517cec213425e012f81d5c0f4607a381ea80f584156453b814e81e7c87a04331023bc14dc872546f38383847129f2209128560466b307b1150e054802a481d800fc807e620ab214e81f5c866204778ffa50e48872543790379c0e04074606f3039dc296610300cdf090e877b81e106369055a83d887de03f701fc082ac853d053b814e87ede3c9a82ce907820c81055914ee053a20d0a2c98835404014244a1581838a2bf9421e810f80eba8eb74331023bc7f22a7c8432c8bd600abc056d02b8900b10eb28746474721bc81bce0724038c029bd13f689a704bf04e982b022f9d0ed20bfb05ff83ed91f4e865902350198811de3fb35fff81548090aa7e0438121c1512fc06f2037c013a50e48074904d38333915ac29be0cd486a946ab21a240d180daf0372817c96b62325e7eaa066a464b2325d832e8db7591e21a300d0206ed31a1419507f74191a0c99048c2f941b5952f704b20ecafdca1d7e07e582e941830a598ccd920608e76439e21bc80dea0702070788e25e97c37bd45d6cbb617cca063435ea35f91afe8689034601a340db4298806ab01b9858a817f257f207e060b58818d0d7a8d7e434481a300d10f92614ee053a03e72fdb03eb441e082ba8790429e8818d0d7a8d7e434481a300d10f87e82ac853d053b83cb81d4e0f1e432cc1548ad09045c2f941581825486d646d7a1b612b429402034481a300d1a0a77029d01e350db40dd706ab01b981e3c8f1f42a8832590cc40640209603c9d8058c05243a323a3911ae06f206f3839d80e4410300295225f8133c04e944d3a05785f32fd458aec17c90bc005ea208bb044c1e4ec12003352325d19ecc70209108dc746e721a241a3c069e034b0249d12aedc520cd4abfc1e06afcfcae8c100509128a77029d03c791e3e8662201621d191d1c874843790379c1bdc06f10383039bc1cec07360397040c081ec0b8e446b811b0093cbc7a4417a10b5e3a4100517ce858402c283039105e8591409b0488424501230091a093e1fa2a14e00a7a0a77029d0c6d00ba83f99201403c7d1e3c8f17079701e440f300f2603cb03a9e06ac39d80e94103021a704014244a158117ce8662032c9014880d240a6205b21bc80e0c0e16070f8395c1cde074a1e3d301e5093c89a7040f0157408f404e9601b82e790960862502c92229c4e3412250ac0872103a303339199e8ad602b7015c87934312d02952127912fc256744d384e98200a12250ac08be74236101e50de40e2f03a303339199e8ad602b7015c81a1e10c75e4d0c4b4417c0e96474ba1d31093c8de7037a837b808f42567470b81bd01c5c05364310020bd0a480c0e4270010b8183e04f50258213f80bd4078d4aca05f28200a12250ac086f10383038580e943c7a4417a1279134e047902170157409d2c037096104014244a158115cc056d066721d191d1c86f206f381bc40e0c0e6f1e3d21c88093c89a7023d0257809d28b9e44bf010c5dc3c100509128560601621d191d1c86f206f381bc40e0c0e6f073b01d2878f48722024f240c0134e055d023d013a512fc403705cf2f045163c056d770f0be6466b217a817bc05f2433c250080cf211551174a18355ff41581199c8ccf4687a77e8244a3359803285dd02ef02ef80fb48fa64331023bc0b9a86590235039bd578a171617ce8cd65ffc218100c0a0c9f0328019440ca4067603b601f550fb8bfff80130e0646f387369ffd823bc0ff0846a0242a1c09228e86f2058f039bc2e74158115cc23894cf40cce9fe50be691770afdd99b4122519acbf6a1ff3a2a3c0a90054907d723e790cb2046a029421c850de407240331023bc29b42f997f783f6f1fe501005091285605fb92fe45087a043e03aea3add0cfc0cbf06870bd600cb227c84d01033390eb2856d02b88325d1d1c863606f381c604ffcff050dac86d85fa881a240d1a06da06eb81b998aec17c90bca31c04d012fd49fac42f9d180c076905fd82ffc1f6c8fa7432c811a80912856043240198811de29620242a1c090e0887054379037b80df00706038f01c90747e8e8603a481279134e0ccf5e3fa13a50c64856e4fc306a946ab21a240d180dd706d781b94712c325a5eb004014244a158119acbf6f1fb9210f4087c075d475ba1d650cc4065913e42154415cc0571066721d191d1c86f206f381d280e30067844ffa18d80c7c0c975717076695fc81f457ed81f661d8e07d843e8223bc52c49f220802848945f3a25dc097c0eae07a381e811e7c86590235014a50e42872243790379c0e0c0e067caf3f4a4320832590dcc868d036c1a219cb822f991b5e86d8434601a341b1c06e6633d0be6572e017f1192c91060db5066a4ad0817c90bca312f5e06a1a240d02421217cc866a42fd02fd80c98064d03270327819be0670076b83c3c0f120f5e03f403f980ffc0fff02fa82fbc0cd8066e1eb5a13947ceabf1745cf8fc797e3a0baf1f028f2f9f8e214f5f8c4fc64175e3f0d1e5f3e2305d78f2f9f670fc450a70056045430fc390424fb247dea0f2f5e560100109108927434f234fd7b9e068903460a50d1a6c06a9035d01af41b8e0d1708168275909d48ace512601541081c851d021408ff823e016f07dd4a3894707a1bd40e7810301f7203edd7da4fb5a091085ad1f718249d0d3c86897dad066279353ed6434481a207da60fb753e401f517b1a054c1ed52a5b950fa91ab0d6b0d2606d30371d8f34f9f10d12069806b70fab93e34122109143eb31f5a8fb150a7a053a1f4a0f2f85e78b8e9f1183cbd7a68868c068b8f9241fde9030439e21cf90dea06f80707837bc471214b3529905381f11a0849f5683cbd0a7a05d213ca21585ec8411f00ac08a861f4ca8bb81fde85d01f4e82f5c7cf43e7c434481a600d440d4e0366be8a829d0f61d1f6e890752c52bf707f7a17407d24853a1ec3aa5cc7dbcf9e87cf88689034c01a881a9c06cd02f80227c6e288d27434a21a551a2c068c0346835d81b4e0d5606c7035fc44d2179a1a4c06a958b30688434483498113edc525980aca27be83e4c429c014f414ee053a0797a1f511f6ebe5405d781221514e3e5e436b21b6150c8068903468aff90d3c06950ad7092782f92f96c505040f20912893e168e811a84712049e423a04858cfea1b590db0959b034481a3457fc86887c793e240797af915f1c435581b1c09d65f1284ea9f1da1a240d100bd702f921b612b36068d15ff21a553e6434981b8e1e5852a1208405d78f8c90d1206d6141305f2824421a200d3c09275efda1a301aac0d8e04eb213a97c4a0fef566bbdca95cd04009f0a2f85d0d1206881e9a810010d380d5604832120913ac84ea441ba79c8244234d80dac559a7c0a103c434f2f73c0d120d36035481ae80d7a0dc714a1a241913ac8ace4816a79d82002f7ed0d180d17034e03558120c84824275211813ce412211afc06e5064b2325d128e2b18159d040042b022e7c7b76853810422150014fe0a8603ea23edd7bb43cac081e21a791a7c8d3f4344834580d1806a906b78345c49f609d64261040e85578237c48c48d6e4344834d80d5206bd0567227590a3a23fe0d3c8689035482759555a13aa1e5e847c14a62b4751c4c19a50cd08cbe0cd29d58834f234fd0d12068c06930345c4f9868367b3c0f2f42e9017440a7a0fef51978f6a47958103c434f234fd0d12068c06930345c49f068364f62f646129e279442ab01584155e2a9702ac83edd192c8f97432027a9823e0a12c5a3a23891ec3816b47b2cbd8d7aef3d841ec689ec47b2285614f750ace554b832595630325e167e282c571709ddd0ac22b18192d0a77029d09f243ea41225510a2887081e224f8110c049e4457a11d41a4e8485468b01ad542e41225129e049e44678121508dc08ef07dba2abc0a742918484fa94382b021ee97a5c0f2f42a08f5793e808def437c01cf8417e0baf336d28c9417f3d3b1e9e3d3d8381242cdea9ca324336c3d5365370488468ba1a301a7e558217ce8702438221c1540fe86f206f701be00e940e2703a48431c09e284f057cd06688200a43945f3cccd8529887d4429c8a2587dbc2ebd66f42ebd98c482fd0e7886f5070788e24175ea3260d180daf33fb049e44872243d11ce443a53c4100608f83cdc429c029d80a780fb743ea2f3e5e924175865daccce7a0486621e8eaf47c7a203fbe0c6205d6666905605e8803fbd0c6205d619768742066669f42028b03e5d1f0caf4a2107346b42f08f42c0be4959b57fd048842550255c6e288694434601a701b1c3126090104885e7f2f2b05050249e0be486d6434481a78795840f20ac08b9f02e903fbd0c62218f12ad8861c0cb2066212088333d786cb33343a323a390aa408d7028b01bc81bce0f8643910bd280a548c9644eb813300c80815e091085605e5701508798a8b9f02e903fbd0c62218f12ad8861c4822256307cbaf320124e869e434481915cba422786e28b8a80d2d04885e5c8249d0d3c8d3f434481a301a4c0d36068b822bd7008dc520910bcb102f92aa710db084a8034681a55b8a41221095409576f4704884245024f9de1c2f9d19ac86480308019580c648620061f8959d0e4a8e4e46f381be01d2c0739033c22f785cf4158117ce8cd6432401c191c1c8e0f438421bc81bce06f5037c01d080e8c0725071f81d34218e0cce432c818400cac05190319219e10c40055e0a6b0560453fbc7c8318875882ae811e94aacf0e8244c16087fbc15810a841e660ac085420f710479058f0dc39166e85845d570996026510e38cdb0956c6e5004014244abd64166ea6f402c201614093caeab0417a17b808f2370e432b3be59e298cd685f3a3359193e0650199f04014244a1170117cb68e0e58872e4379037b80e9407480863819a10cd28cbe34eb0659149f04014244a1170117cc33e552eb20208d82e3a09e089be026f19908e960560829e814f03d8c1d1964461d220e0c07244f770caf02c205c682b022f9d0cc425441e158333d0cd08caf02b903039137c13c20802848942b022f9d0e8c8e8e43790379c0e0c071e039201c88093c847a12b3a14d909bc09be028ca20bd181c86591994211b009a0056c0a553bdb52a7a2859d21c10c4417c19a90ce28dd74376a1a240d180dc706db845f058ae0c97558f2a9f8200a2f9d0af0057903f801f610cc40b974737ad49839c412250ac086f146f321bd10dec86f206f381bd41bdc074603928383c0e400668424f2146415ac677e17ce8caf1755830390b1c2332459ba1be00b800739172f048945f3a19884a7c254f437901d18199e866846578431d3ab00c0e474b212790b1c0de7023d01ce05cf411840a980520447fa14b0567419a9739a853802b1014f414ec053c1d2e219b80cfc0cd71dd821748776486296a0f0c770643864a9cfe8c7402f94ee19774c3baa431883dd81eceee9e0fc207f802ea3ba485d3bba483fb218c43dc41581772c0f4e07eb03fb80fb287d143db21988417e8e76432c81bc8771282fa0ac0863103dc81ed40f3407b143d9240c10cc40e765d02a1bc80cb20d0f03a30cce9d5b052a8200a122519acbb774547815200a92076003be03d1c1f7e07e147b3a3e7974303eba0912856045f3a335976c48c9f0328019480cea076c03c501fe10fb885d60667a1d190de407060392012790aba677e09128cd65d31a2e7c0bc83b5142ee82ef80fec8fa643ed21fe50b040659033102e1d3ffa333e761a056045f3a3359766e8c070633018d40ed20f0e07ab81ee51f4e8fb6598c819640cc42f580667a1f091d1c8551028b013241bce071809fd048942b022f9d19acbb181d7d81fd10eca078103eca1f450f6c865903310956c199e8746474721bc81bce0706039201d281d3c049e4863819e14ace8aa604df0eacc607410050ac08be744bb812f0097c079a479f21e810cb20662749104014244a2f9d0af00579076383bfc0fa087d8432c81988199e8746437901c181cde049e423d05ce8200a1225336c3ab05d7921170117c0eef5c448f069d5921988756a84014244a158117ce8cd652ad8c3340b043ac8421e821f80eac0758475ba1964199e8746474721bc81bce074003a501cc41d3c10c7033c22a98179c3ab3033ea2d59181c8636031f01660137c062643aca1901d03c100509128cd6520881ec50cb20ccf43a321bc80e0c072403a5012790cf0a56745e7010b4171c846c105f0f6e43b32411831e1a2483d921d75208c1581753a0f3f03e6a1de40f64875d1999a2f58190e0516028a81ef50f88af4a17ac211400c94981c64950be743310ea2917f4058e0eac0dca0166e858203e923db90ecc0f060cfd21964137c047a0667a6635d1fc10050912856045f3a33590c900bdf12ad8c3346e500c0e465781610199e8b3742cea1d191d1c8e8f42c681bc81bce06f503a501c001cfe0e9e039a0431c0cf08b7745e7018f00cfa8b8e430a22a9808b8084608db39fd72e10be746030301c0ed2e81a17ce86585f95040142b022f9d748a8977025e012f81e8e0f5603d603d7c0f348f3e43d0219640ba806621d2203d390c623a0c5d1c815b04ef4e89d0ba4e8ca09128706070b012c024f412250ac087060392012790aba29be0e228e274379037b80e94074808638666824422f18546c8be6469321a550d12068d036c05aad0bead18e08028489466b2e7e9151e054802a481d800ef80fbf03f0a3d9d1f3c8fae4318817580cc406590667ae8310e8c8997037901bc40e48082f426f05358527a7cf4667c2779367614d60c742f4a0c950f0e663307b903dc01ed40f6286594efd0be643252185864bc1b610d1a0695547d04014244a158117ceb9d1432603b5c0f120fe603ff03ffc1fde87ba43ea23edd0bac06310331066d83a1024110aaea15c80ad832e643a323a390de40de7038301c901cec0722024f2959d09bc09be04eb820bd181c86584a3d048844a30484cb55ce1302444100109108be65caca25bc097004b9025d01d580ee007a203d201ea41eae07ad03d702fb80bf239b244e7a35590d180694546d0e7e03a30ccf85d56333e0f32b9891ccd86808734ab9ab4c6406d68244217c9128c16ab434483499049c12210c94894604a3817940bc816ab5659a1a241abe13ea0ac08b9f02e901e990a84063112ad8863c430e241112b181e710c8a3974434481ac408a014220a2cccce0ac0866a433f0335c72e48b9f02e901e990a8406310ffe0956c431e241112b181e710ab406440507a1ac50d120dbe06e3b9639cb20e5bc17ac17ca1b5c86d8436ca34580d1a0d1e035801b880dcc06c01918b95e84a38488862b8c96834e01a54120c893f115f066a456721a080c9485e418ef38a405e30e29472a2e24e08a0dc5270b8917c4892388685f3219a90c98064d0327032781dae078907af01fa01fcc07fe07ff817d417de066c033703fbd0bb038ba5c1a2e4c50d120d87036401b34726405e402cf017c0370810020c80e476080084884693034d80d4806a9035a01af4115eb714422002218127e04a20290023fd159c84c802130aad44e7c1a200d3006ac06b7035dc1b0e06c803668e12c70a48d27434a21a550d2c8d16034601a341a3c0d1f035281ac00d6a06c20371035581afe0dce1c62231380c9205e407fb2167815fe05820200212210ac0864504f383e5d718c0f86428a0e3890ac204a202500153011feb8e70207213200850273e08008402020f22399139c297a0800840142b022b390aac0ab7527d810390b1804180230014800fa885f002a002d99465e255b1b940225c105e8b1e059ba93c0143cb718071b2663595dc22180a9c13f208008c9744eb213a90bc80c7742a701300159ca091081d07ba42b02e2941fde8c570318815080bb0232f12088e2987096255b10c78e1494ac6069647cba34781b9c420e4f481a220ba4e0d21b7c8dbf437021a240d18068d034401a500d3ae14a0cd486714653815600a3014820cd485f242f295b2824422f1870b8b84e710d06f2390707c14e5f07ca87e323df9394c1f1a0cb20582186685c69c258e1491a4c8d27434aa1a590d120d160346834780d300d66036d01a940d6a06e20374035fc1b9c117c02002122117cc866a42508251c0bca05e40b55a23fd708a0ace5afc815600ab406820473219290804060804c7846d190e4be6070963852469321a590d120d1e036d16f684a3856dcb55c1221115eb839049f88ff834421a241a4ca8da1a6c869c434481a300d3c069470350be6433521530159c85e50b55a15600d0405180325214810c10329e080088af5b8a21100084c103a091096ad44a3047f034e41a3034a410010910917c436d21a241a4c05ba1b8a221d8e3d41db50a7aa83a70321dca703086d6436c21a240d1a0688034f01a540b7419116e2919b6482304885b8a8df4d6fac0927434f21a850d120d1e0348834981abe06bd06d30371c0ddc05ba1b8a222bd336ce0020800848244832109983549045bff422fc47fc100517cc8be74335258f06154255b0325219000c2c1d44460783058181caeab1bf18df94159c86820283065f4302884180417a10b527ec19a90cf84d2a0ac40a76029e01ec90f6286590667a1d190de4205754428a23009c21ec2129e05e01be837ad8cdb0904429661e3214ec053c02dd0100509128be645f3a66d8482207b243d8a19880cb230cd12ad8333d0e8c86f203830127911ae0b8e42c1010800b080f6e4417a30395c5c042d030a8815d3a8886400304064a8244266d8482214b303c6216e86f4084aa04ab817c06e2884824ace06948244219a90be485d11bbe0de290aac0aaf04ab02ad80ab207b25b8a260700ce287b0433101a5919ec2456468f01901a6ec100109108ace435ea35fd0d12068d034401a546e2888af4254011306d50103a0800866a42b0819f06edc8dd74376a60710d12068c022603498341a8d1749e704004244215810cd486715b99212a00898089e03d82dd30115eb6a8020721a210d148689068b036981b8e0d4f06b78377c6154323603252751109b20640067f0303c32ca2eab123c07b28200234991a4e8694434aa1a241a2c068c034681a200d580d66068f81ac00d6a0d7606d381ba00d380d7f02072279c0bcc88ff441b81109b194dc511a4c8d274344834580d3c06a206c381b341b4edb7e0e58872e4379037b80e940748618f04b41b85a31581fde076403f001fa80fea07a603c0371582b022b5859b2431e0b7471ea0b7422ba0990273e0de40de703a503a39975c333d173c9ca70e8d056043352d0a50b74354407f781d900fc007ea07f703d380fea07e103d301e000f6cb5e542e88d12c0a84255b10c78d8986dac08ae4c0e034991a4e86954344834580d1a069e03510361c0d9a0da706bf81b602070b6d91b6f02b390cf81a320bcd0aaf02ac81f650f9086626cc70562023f017c0256c10010910856043352d97d10fe36741b4f840e112ae04a802260227812ac07c8428a8daa0081c868843452345d0d120d160346034b81a6c06bd06d30371c1a8c0d4f06b78377c0dda08ff4567211950a9a30aa0338a1929646c0cfe0320075884b361f660800866a420c8110811fe869c4346035f85312b1ee0800869e469fa1a850d12068c068f034d80d6806bd06e38345c0ddc3690420c91728200210050ac08be645f3a23fd084c040e420c011040884041a0417a1f01085a051604ef21324132c07d14607218543a888608030481929148c854d58db040042b0229d80fb286621b3181f21113c044d081c234fd0d180d170207211040f8085166be10560428a826dc0ab8d4be08008401424421581115e8d264693a1a510d2a8689068b01a300d1a0688034f01ab01acc0d1f035801ad41aec0da7037401a701afe1038425401130113c0956020721f2113ce0418028a820bd085a09de44bf0d8c9158e053c027d01f4509921f020800866a447fa2b39118c041c033e028bc0ca805e64ed0a31d8ed2412210914093e151f234991a4e8694434aa1a241a2c068c034681a600dd40dde035801a701afe35f11afa217c009108be645f3a1284128e16ab5afca158814ec323603eca75110cba0662060781820182c0d0752a20303913f4064404df0ad01a97c100111fe8ace421301560473417c00bca05e43429094609110560429e029d80fa287d942a8813240cc4347544ef226dda91412210ac08be65ac4a18540c2c061802a10d6f509140401424422f9d178c05e004a3012840bc834c30457a1fd1430e30cd12ad8d5490d288c0e434481a30161c0caf034c01a70171c96ad4240220f814ec082f421288e683352d6c11a4c8695434b21a240d1a0d1e036c037380be4864a467b15d18457222bd6b5686d6541eb5828244215810cd485f244ab840e10d3c8d3e4350a1a241a2c0d1e035e8371c0d6406ee0325233d80b4806714dac2341813dc04f90cdb02b39141e0a7603e421f650a2a055c04db81989a97cd5d52bda35781abd022b9115e963c4200212210dac8daf434481a300d3c069c6a910d26590086958244212282ac8a8fa09108be643352d30c6aa48689034401b680bf886081aafa1228547c8695434b21a341a3c06d806e7017c90c9486812d570400481c22f5c0be48daf436c21a300d1a069c034a822b9115eb20b6a8d0488469301b58115c88af42f92255c128c40e20e22b2b50cd3103842540113060d41202080084884314817486a76840a040b010e80ed4d042080084885a3f041e06a60881702060116408b404805917a7789a8e35078200a742013bc883f0417a10b014de87244392a1bc81bce0746074b10d483a323a390de40de7038a81c61706c100109108be642ba815d817ee07dd0202810200b2a86c546c721a240d18069406d7822b9115e85f244ab82518802cd280698634e4436b236b91b5e86d84344834580d18068d034401b681a5e069c034a822b9115eb4e91a7921e853bc41001091089275a16812a055388480429e01064232c10010910848c1a5d2203d8f641001091085f25a6e212306974880f67b70dce0c95066a5a6721e840cda2778436d21a241a4c0da60457a179961540b3f02d6a78082442249d12ae08ae46932349d0d288689068b01a300d30d15a0d3c86890693036980dac0dc70457222bd689c17ca0910848a1a56017c9128c08af46932349d0d288689068b01a300d30069e68ad0488436b236bd0db08689034601a340d30069c034a822bd127e9bde080084885a45a1e84101e163c436b236bd0db08689034601a340d30069e034e01a54115cb48c42450118937bc634424449de130ae86da436e21a241a3c0d26036b01a380be485e1143eb476983705f285f3219a90bf40bf6066f819c01e1e05bc68d705b136b1056045f3a333d65cc8cae032c015c835b80c0e44df09de9a31a1b590db08689034681a200d3c06952f6d048842f92d14d0d120698034f0d0b5128c08af4693a1a511a2c068c036101a701b1cd0ea1a4c0da606e3822b9115eb0aa511b0ace433e05e682b0215090c3c9de10db48db646dbac8f10d120d160346034d80d8206c5034c834fc0dda342c020021221685a848a02f2012842d5a8480453b023990804042902c0859588da84888244219a9178c56fa683e07b643dd03d981ede0eaf03b901e640f6805b967b705605a0c23d780fd00fff0797a150504941001091085ba1a07a1028102c043a03b225dd53bc4d0200f200795078b01e480eda33db1e4f056042a08d0091dbe0ef603c3209299ff225bc0f440f574125107819f422a1c1e8c07dd03f281f813e80a778437a21b690dea32ed086d21a241d2e07ce435e8431c40c685390ff987d699f2a1e9467b63d3a3e8086f1437901d1867bc0fee03f099b699eda3ef81fbe66f64ef086da46dba1b710d12068c068f034981a7e068e3539062a0314031581fde076403d301e01673c2f9d19ac8604030281930193e0650032903b580f10078a03d703f3c0fe40ffb19aa0ce690b740a27025a01221673a07f8462b09de11eec86da46dba1b71199e86890346034780e8c8d26069b034fc0d1c06f2037887d000f3085d2191e2ce70c2bc71e99c9422bd63d8ad0e09680b6f19b901e61144e338c59c8a14f467203dda671eb36a48230f764b12856859a2c1fe10ba4338407bb258940a7a312c0ad0b34499bb229d80a7807d54667a3a391bce072219ba83e1d2b2805f258f2217898ff4c4b1834c15810aa204c9149f047c05138cdb966d452ce0ff0b36807bb27d010de286f22b45056059ae229dc0faa8ccf47472379c0e442f5807c3a154408d414a256762c960a140b5c4192cafc71765a1909629414e19a8412092d5a04aa124f05604543015080f308f7644b3828980b7415a10e3d058945676cd0a5716ad5e5cdb08af564b0b5c42c78b28a0cb0099e031e861491c4b28d83b4333785bb016342ce41e1968a4158166102f9e65da90460802856045f3acca065cc90c7468781d2935b806f20388b24e8200a2f9d0e8cb2620e9104014244a1581087a043e03ac23add0eb28516026481544e99412d19724158117ce8ae602b888e250e0c8e0f437901bd40e220746039e013c509e0866857cd0669997ea2b98471287064707a1c210de406f5037c01d180e78ca02653410c719438ca4417ce870203a30ca350cd28e0f438421960195c06f5037c01cf142141bd12244ca1e218ecaea0fec886f0f710ee6443787818334abf2595dc2f9d19ac8c660633818d00c6a0cef05fd82ffc0ff4b2b30f73040145f3ac9c865808f675966a1bc80de20e76195da1d211bdcc97e0802871103a3013c50cd2b2bb44cb814980e7c8486437c023b81bde20be47129d584383219600de474ce64d62f9e19ac86684334a32f8195c19e20de4074a218f0fee4b5322dd8327e629217ce8cd6593f8c9f80fa28f9e1464866d8653687024382a81fd0de406f803a501d24218e0668465f01980cd34a26c200c1d291d2e874d437901bd40df00702037a01c21946c1bc80e0c0e761926010050912890e4487a11a0119c572a17ce86f146f7a1bc80df00746039f0c614334c3e990ac08be75934215c864e4325e4378a37bd0de406f803a301cf9935c2f9d0e048705437901be01cec07490334219a50cc0a25208028be7592e8c9790e0487044379037b81cec0e27649d277d08030be74378a37bd0de406f8038101c440e8c073e0487a13c509980526060721980667c13c521ca13c20e0a86f8630f0be64335218e80c7006714ea2230bc646c8ddf4378234580d1a06c906cf1902836d236dd0d12068c036b034fccf742f990c2c62fa17cc8608060b09f682a70221827d4677836d42218115e8694434601a70b56c38390e108de7037c01d400e9a74da0de40dee03788389caaec18e8c0442ed83c642ed875342f990bf88c77030b064a85db076d85f3219a9641c064a431d018200ce285fc42ad18be8335219100bc419c6091084a8115d041a115f066a466b818e433e0325e3acc1f1a1b8e86e6434481a340db058ea17cc866a57dc817c963ee58ea0bb405d81e4f068903628371c165e8b2e464b215f00c340681553f0baf02eb0f278200212210880093f020721098240422bd6154325e0800848843352c74119ae0cf602f28325d0dc886e54d01234580d1804aa069781a701b1c04804597a1070232c10010910b1c046e3a1b950d12068c034c057450d380d8e024501284165c8480421488e68335232590d02067146eba1a240d8aa1fe19ac872403a5044b029b442f074bc100509128415020b0117008ba045e045f0126409340936078701e2808200412024a824bc62e205f242f0017a80ba8c672165e860c192f3188429e014f41dde8ee658c8a82fd1cec86f2039a819642e2cc62c0cb2318942942431d37001c860ac0856e032c9fff98c1876e85f3a81fd195c0658508531800242ac5f5687415810ada057161690be74381238190de40de70737839d80e6c05c5430803039187c173617cc86d646d7a1b612b280689034601a340ee88d4e036d0375c1aac0d8e034a81b98192e8c9658ae231b85d6a17f20ac08be64335219c50c88064103bb2b9710a28060d030602cbc0f02b14645d781db90a78053d0777a3b990aa20631624b0400589b01db9115cb13c431883b9909d2853a042709b682b02c49561ee05510773229dc777c15810a78053d0777a3b990aa2063161e50dd756eb061a165d1a080ac12fb90b1d21a241a6c06c5048322df8597c158117ce8bdf17ac01dd161b0b10142ed01db914ec053c029e81de51dde8ee6428b01324149c8721439121bc81bce0e7603a501c300e24072907470431c12dc09de4573a26f814ce0c0e432c066682b02c3c80edcb0b542b881458090a8ee6429d0a29c3bcc21bc3aeaae7054538132577cc158117be047c053b014f00a7a07794777a3b9909920516052721c850e4486f206f381d280e180712039483a38218e096e04ef219a114ce2b9e60ce306d18532c2e50ba40781586681780618605c442c10f06839aa1cd90de40de703a503a38218e06684334a32bd755c2f990cd4ae2e05e38325d192c8c6f02d2022bd58cc349a0ac0876e5770214585a1c85604573015a97aec1b590db08689034681b681bae06e62db104884335225180b48b9f609108560583481e05611c86d646d7a1b612b420689034601a341dcc869e034e01a540a2c08ae4457ac23d120c8482449f946d96c5876e82b0217c957f8308603b72b43915cc05715b9730781841a1a255bac10010d220d26069b0371c115e89064b568325d0b480419088d048846eba1bb930388689068f0255c1a6c06a10b56892784ab88ae85cf8c1a4174e1e060832103a5d96ae2e5cdb2fc703c0ac165173e2ff6436b236bd0d12068c034401a780d382ff805db076e82b02c06d0ba2076e581783b995ae22b3b164b022bd192e8c96443f818d86088851403bb232180c882c41158f2c1382b02c0fc090a8ae602b52fed85f3a1c091c0c8705503fa1bc81bce06f8073b01d280e3007490863814050cd08c27392f056045f3a145810de1d75573821c090e0aa07f461381bc80df01d5f073b01d280e9204f046072431c0c4819a20ac08be757f903b990a2c2ff6436b236bd0db08689034601a340d10069e034e01a540dcc08af464ba21fc0c6c2ff803b7221bc3aeaae7043812381940fe8c2703790379c3ae00715038c29728244256a8ad8417c90bc40bc6141395d18ad08acec592c08ae57e40c9685f3abec15eb0077457e381e0510de0ee656b88acec592c08af464ba325910fe063617ea21bc81cde0e7602f10b079181e0c0e42c7299f85f3a1c341c5e07460280a19a10cd28c27033001349181c8cae35b905b10be505d017dc817c90bc205e205e3057450d120691069301b14115e8b2f42be8446836b236bd0db08689034601a340db40d8e0373108585f3a75d50e048e06438221c15514e207f43790379c1bdc06f8038a838d81cec0718071381d240cd0af995738213c1184e756a5f1e3b9a0d108d17434721a240d180d1e06e3ac638335256cc2f942f9d5eb02b3b03ba2b258115c88af464ba3259112e087f031b0190013fe84f556908a1e86e3a1b990d12068d02f102f180db058de5e0c0ee6453b814e81dde877957b2875d55ece04384818239d91cee86f206f381c840e4abd7e1becaf631bef0702470321bc81bce07240391014d9198e14a20b782f4217ac077484df0c0e82c12b2c82002122128402f4a093ba375d0dda86ee434481a301a3c0d26068b81a84a0ac100109108dc746e721a241a3c0688034f1434827b0b72c0f02aee2577b83c195e222d450773282fd1cec8e77439e21bc81bce06f50381038bc0e6a0738038b03a5c3aea84ed02770bc851b8e8dce4344834780d10069e034b17b6866b2325d192c863603200140509fc84f55656abc4d0cac0cc7033c217b42e6c17190b5217165e0c0ee6453b83bbd0cb2052843912379c1bee0e06021c1d75905fa39d91cee86f206f381c080e4207250ebaa13b409dc0534052701de50a723bbe167e2eea577403b9914ee053a0777a1de50cb206620294214d934021c865ae20ee6505fa39d90de407021731213b8ebacb8945dba0ee656a28b5c478342f9d5cdca84b0ebaabac4431e255b04ef2b7d51bce0e7f16fc0baac181c8668431281d19394e173a17ccae9842fa0bb08192caeb5430d0375d20662cba080086e44372a37391a2c068c068f01b081b1c06960597a22bd106c16060cd48c97464b21904c684265809d82ea9437901d180cd08be752ad9c9785f3a1bf81c6c07240737839d80a680c0e43bca19800b9c8590031101150143c07764557288c82002ba1d1b8e86e546e721a240d180d1e0344036380d2c0b2f4597222b9115e88360427840e8244219a9192e8c96573e21a241a4c0da60457a251819ec179a17cc866a436d0375c0bf8860c063702cbd0ce28d8e434101a3163dc75d5204e13c65cac3c1a17cc866a464ba325933d80639172e219040c34067154bda7a686fd038bc08940501431b0b8b864bc2f990cd485fc554fa1b690d02677217cc8be75425875d55c5c0c97464b267b00c6c0639032004c100eecae354276026585c7c86f2071b039d8143c8c0e444b81854c2a42f7c1cac0735039d01d180b10066942e2219582f4cb6391bce2df5473b21bc81bf40e2f5b19040042442371d1b9c8689068f01a200d3c06965a932d7607732b83050961d7556ed0b7b90de407150392039d85bea8de706fd81c600e44044a0527027ed1dde84f5429c81de5136e14d209ea27ee17cea84b0ebaab7685bdc86f20392039d85bea8de70391039fc149c0eef429c81de50a6885364312030390c7a0b0e0657861485f3a1c481d1c09de4334a19a10c4869c617ce8cd6438881c840e8c09de4527019a50cd086240777a1958195e0c0e429c81cf10ef286f5065f83a5c33c42f9d099204ec04cb03bbd0a720779429a21c910e4a86f206f381d181cee289c0cd12da10783216085b622dc407732b5d96a2c2f9d10de1d754381238190e0886f206f3837b81cec0736071381cb80b8c84f1427822cdd184e0625181d2daa16a283b992110886f073b24268ebac40c10c620e76477321bc814ee07350777a19642e34b5ed5b2c90304318839d91dcc86f2053b81c841dde86590a512d930ebaa21bd6c7c1c090de40e7608440b5c4773437ec0e30044a0a030be74437875d50e0487044379037b81cde0e760713813c509e089960607218900c4a173a50961d75443783b995ae28a770777a19640a509f3d0cd32b3b164b1e5885f3219a9411092b94cf121a791a7e86a1434481a301a3c0dc706db81bb8192e8c6f031c9271820022f991b8e86e5434481a300d1006da06ab0363809d4ac6102fe213600c3a040e457b902b864ba81bc2d2c1001091088ae4457a8c38110e456a0802856045f322f9d167e05d5166b2313818ac062a03140b4505a4c8977025e81dc40f4a05fc436d2b4450d1204b102b6815c447128d26038321bc8115e8e2f043f89fb968fa3bdc1dfc078416902d0e83122b2b82589c7a968e88e25688c1c191c1e8708437901bd40df00746039e01d35671c1f941fbe07fc36d72d0e5a0d06da43448d268200a12250ac08415022e01174150c284b090b04b416800b3710ac08a86117722ad824422f990cd48f4603d281ea80bf886da46dba1a240d1806bd0368036980dac0d3f037682e980be4ace002f32249d0cf804ac159d2cd759bd0be643f5040e12bac17f20ac08be74543284f8dac21795636c1581150ca2ca0fc007ea03fa9c7a850f2426474b4b3342b04100117ccac08483c0b1d8595685760577017d966642a191b4cb2ed0d1206cd165c22f5d36bc2f9d20600b374334a19a1195e0c47181d08cf211b056045538233d65741a2565c419a90dc20dc756bb06cd02f805aad190e16ca389a325a0cd48671463ba375d0d121b86179e253a1bfc0e3740b12c91495ca1a791a7e86a1434481a301a3c0dc757b30c97464b2122117cc866a467b02518583c85e643068369d582c275a1b8e86e5434481a300d10b16a5908868903548371c5912325e19ac874a074f9d3685f32b15c13acac410306ac13836d0acec34fa22ba0dca5b62091086e64d0621a341afe9eaa09108d7e036a02b39128e179a0cd487dd03368337809682063435ea9ec50d12a6220cd486714244219a90d040ace44a39a0d834481b681bae49c60dda06dc2db10dc74372a1a240d18068806ab0363960ac355813acaa4409d50be643548371c09d48c36192d2c411609a12d00cd4ac2246e3a1b950d12068c034401b2053108d5602cf0337813acac2609d5066a466b819b432020c9746e3a1b910dca8689068b01a300d3c0d4e06b301b200d9a06da06eb81a941aac0d8e036904ae413ac84ea54c8a158552fc1001130e040e44272649864ba3259583c8c87563d066a53d88b04d18eea063032081b8552f619c61a2c1aaa13acac0d09d50be642fe2a6a80db48c974344ab39820022f99130e060e08e9840e8244219a90bb82bab15f923bf80f4a0fdf03f52afe82b0436b94f5e1b620cd48cd757db0a8611b488ab52060873c5464a1bd41c1e8e260cd4abd7466b819b457c004884335233d80cf80c974373268090d1a0d7f036c0a53456741b681bae5b62096412b94d01034fd0d42868c068f036dc0ddc5b6257642bd244b304ae5567a1a7a0cd4abc4434481b581b8e05f2464b21a040ce286ed4346036dc0b62689a0de41cd60910866a46eb819c556ea05f246d721b610db28d160346834781b4e06e6036001799192c89472b6f04884335215100a8a048c025a0ae10567419a956d415a115c5a259856b8866d15cb05e6834481b140dc20dc7064ba325918ee860c05af05948597a2cb90854041d081d0be646d3a1b551a2c068d035501b901b8c09d6464ba183463bc12210cd485f255c0a12300cda206342f321af91a2c369e0910866a55b6a1a241bae2b75466b833d80cf816ab464ba12b0865412210cd486714ae8a1a041a0c094708650c9685f32ad34335433d864bc100117cc866a42ba815d80bec05944363236391a2c068c037101b943536325e17cc92b94cf121a791a7e8689034601aa41b8e0db704eb2325d0c1a05fc461b04ea835481b841b8e0c97467b031dd0c1a275a17ceab4219ad04f4143f0957124f0c9f032885c682b021f210a281f020bcc86891b4d0d264858146c83708c77885e103085f3a33590c900c9f0328017f80c64333e0802890e441f0485823a848585bb059d870f838d8138e287a0802a3691459240c11cec873e437901be00e040def221f0be64306831b813aca988434486a9820022f990cd48cf61587212e00f5a09d64338aa5ec354cac0809d486a946ab21a240d18069e034a0122156062a36124f200209110400424422f990cd48c3602828ab8413ac86a9435521a241a2c069e06a701ab00d9006cd06eb81ac00dc4067142fa8ab9420788aaf025602558136c842a5573048842f20251852f431de0800848845f32183455862ac815670249d0bc80946090921a240d10040e4260031dd0dc48d160693aa3e834f234fd0d12068c06930345d52241221155e095604db260586a7410010910842a04270aadd09581815434481b200d9a0b6642d0859e9048a60586bbc1001081c8688434521a241a2c0d36034caa25820021a791a7c8d3f4344834580d180d36034c81af01a2e20910207220dd512c2f99260019aa0d1836de0904a7130be50d26434481b345b34100117cc8dc7437221b950dcc8dce4344834580d18068d068f01a200d30069e06a701ab01acc0d77036401b340db40dd7034901a940d6a06c206d381ba00d380d5606c701b480db0069604eb213a920f004b815118a8a854d82a0e548904004244219a908f82a3d55218a97d100e09160247019c540a22a2d535505f002002122117cc866a4338a50442d5685e5033d02f1c0bc405590557825580b3c051814b88a9250be809b642150b6685f3217f1505c061d02cb0ba695208400820023c3c115e88ae420d2841951b04888244217c909582051151aa3c3c20788946115f04004244219a92d568807048b0a6a90ce284c105e381118457c10010910843a115f074a07471e94847fa14b4473410010910866a43370335c1a0c0682055b015680ab005f254fb8a83853c80be644f38a8140bf8861d026c0a759504c100109108459022d023fc3b6c1221124ea9c84250a79b82002122117cc85f40307026d9101c042a02140249d20560bc60250823fc5d34100109108be6423e0a7ac0bf889b6430701018101c042a0815a9c782002122117cc85f4030e8136053be8876021e264984872443008ec20be091089e714eb0a721122c29a0459f816b4539216ca0800848842e801659194e041d02072160508b208b605a3843d40a4013220b429e020910892745e30ba682002122117cc84b802fe21b691b6c8db7436e217900d120d160346034780d5206ba035e835181a7e068e027522b39124ea24c020722138085012b608008be646e3a1b950d12068c036d035580bf884b813ad05bc0bcd06600b9d06e44373237391a2c068d068f01a481afe06960567222bd153c0a9f088d0be64335217f118dc0c97437321a341afe067c159d0be6433521b681bae06715031a979d1afc860d0346035584eb42f992162a50e0d12375e13ac84fa46ab2279d0d180a0603728c968477a962827a89ff8200234bc0d6aa10212fe0a97147f05e646d3a1b5534180d1603468325d0d540dc608188c7782b022b980ad423894383238391c1e86f206f381bd40e8c0725071f819880a6c8cce432c851983100c0e824421b58528684ac0be528791156a313851921030105f83fbd0f7485bc527706a9035e81b841b8e09d645672325d13de31de51a28702470321bc81bce06f1037d01c181c2c071e03a501c8851be8689034401a600d3c0d4e06b701b200d9a059e02442a41d09140bd70d06032590c8a0f97548d03edd522ea4620ac0855c50db0aaf14bf04004244212a016cc8b160207222b91a4e8694434aa34580d18068d06bb035581afe895a08008489481e224f8093c8475145c8a1b41f6ea7c6455703e5d51dc05304275211c50d548d57420102c581a2c0d1e03610363c0b0240ae08008401466b2269c135c040e420c020bd114c04b0421922f780b940678432b1e9a835481ad00dc20dc704eb2325d12fc0c7744bf827bc0fa8a85c13e401964861c10050912890f4487211a4119e04750477101c8200a12251cec873c439f21bc80dea06f803810383c1bde090f4487211d411dc2897093d056042ab02af80aba0f9747dba135052f4100509128be751978a12c121e890e42348233c105e88e750b30be7438121c150de406f8073b01d280e9210c70334244c40cc2303a121e890e44770a24d08cc20be11de066222570658181d04014244a11d411dc049e5431082f82d8864a832281140115c8d26434499eb82a7040f10d3c8d3f434481a301a4c0d1750fb0c9645af0b2e8200222bd115c844e288d0b3f02d689e010bc805a41156a313850588556141022abc1f6e88ef033109f20121c8702437901c780e4805190a6d06d653cd06d8838321c213ab086f2037c0161903cc22fc08d405200fa9049e43832383d0e1086f2037a81be00e8c073c03a68431c0cd28caf032b284285f3a1c090e0aa07f437901be0195e0656073b08cc860742138207428fd0a40883708c906890d110be744678243d0e048705505aa1bc80df00caf032b039d8181ca0bf466506f4105f0400420e84c882d689e01500a281e5045069e4344834981b8e08ae42d88c9682f201690207892130d3d0bd7502f0e0f437a81bd00e781f40105f9a8882d2016840800889f0457a34990d1206980351035381adc06cd0256a2d990b68842903228136503849fe90d108d17434481a301a4c0d3f02f2016902078889f08ad0400424429f5109140bd713e62227c1a4c8d27434a21a550d120d16034601a340d440d7606ab035fc095a89d6427522b3908509ef2213640c212fc046a032c814a90e42872243790379c0de20e060a59890f8256a1a24351417902078869e4344834993e64158114de9a0748490400445728c388b943edd08d406594f870a5e452fa26b8238c23bc0cc4852a08d4065910c3882d43e80243e4498103a4ace127a0910a7b105672251c2078869e434481b841b8e9eae0d7c8d7f468b01a340dc406e6063b8c9784a38ace82f001988336c915a0d8a0b460b29068906e3832590c8a218f12ad8958c7cbc14742a8410a02074239847fc1a240d1a069e034a840f1110e22be08008bd7044f822b91a4c8694434481a300d440d4e06c381b341aac04ad42752237c085023b2136d07224ad58485825a27778344869e905f10308487a243908d008ee105f0dd60cb91b7617cd0400424428fcd4bc026f8440b8103008b00459022d02478123e049003a903b7c1dec077e078381e180f10274713a023138192e915506e3a1b950d12068c02ea0375c0d38274b429e814f00ee48eee4318882fd0cb22395505f217480cf28f8e090285d211a0218c53a2415810a70054203b922f1c470e117c4dfd066a538b214f414ec053c03b921de11ddca72505e388ba40be485d412ad8863c465e0bd60ec5219c532aa207346eba90440d12256306e384b7c3bac1581173e05d203c02956c431e232f1208855754ac6051603baa3b9d0c8a0444363526fe4caa89c483c04453034e42f1c470e117c02ea0956c431e07725197890444ac607754322819291b8e8dce4344834781bae0696119f26fa864ba1b950d18069c11ff04500c16045682f226ec82402241914ec239a0e0c9d584379016100e580735039d01d18e9fc100117cc866a532189b590aec0aee03b081f740fd825e90ec622f1c0be023924643865f50ce286ec468b01b38113e2d9a20f026d143aa01e852f5429d9312412210cd4a65c4543815100a8a0546054701d781d7e0ef707a301f781f8e07e507e7833784d760f66429e8979d2160979209ca26a8453b02b394bc88d7f434481a341a9c0d6e037501b980c94864503210197014be8a5e423804d982b021f594d342688436d21a241b8e064a4320019140ba807c54cdb014552cdc3138417e8c97473b21cf10dcc86f2037a81a340e8c0e9706bf817500cc410c71031a33390a788d624d0207c54322819291b8e86890358a38082b021454136e266003f0217484cd8064a437221b991a2c068d0358035fc40c6853c03e721750431e09de44bf10de85f3219080bf886290cf622bd822aa06e542f921a3016bc0d8e0b2905d410c7866d848227d0a4bd48400424422f9908740876021e020180bc20bc71324a1a240d820d9706e381695192ea09503050580833521b341bae0671464382f582da4100109108560429c098cd08140816043b010f009220492131b01508757c2f1c470e117c46670560530d098984bc88689036d041e04bd487a103eb2979c14fc3d9a0a84753a0ac08a7f1f5f0400424422f990972097603d081ea0124e8aaf046f852e8200212210ac0854202a009819081a07a103d401e794bc8a04c434481b6545d2869e068f01534124e86c0410525f0420022f990cd48576057701f740fd825e90ec622f1c0be023924643865f50ce28aaf046f81bb11a2c0d463d5f0689200b25e4434481b684bd00f6f07b308131178e8ba64bcaa06348be10e18ad0a5e1835e81b5840c610784099040042442158117cc866a42fd02fd80c98064d03270327819be067003b503b5c1e1e078907af01fa01fcc07fe07ff817d417de066c12d7214e00a840540053f81ee90fa88fb752ab0179049ba0927434f234f91a7e8689068b01a300d680d6f068b893ec081c88c60261052182b0295a50ba42571064ba1929189c0c560320019140f748f97428a81750336c259b07dba29d80bc8962e0ac0855c04db81005431e06620fa122779107e082f447b0215c14de8a1e439321bd438e496080be486d6434481a780d440d4e06b70758881e4100109108bd705af0249d0d3c8d3f434481a301a6c06c5068b81209120c85954238010702074371d0dcc86890346817900d3c06d80cfe903c87f7a179128e415810cc4055d023d0a6f8200a158117ce85150278a13c109ba04dc33210560473b26b710de40d0f3a690645026a02ab80c94a07114bd24fb081d0585105f048943830387c0e480e6f024f211e814de8b9e42c702c784e3412250ac08ad602af015743a20127a0802848942b022f9d19aca43d43a323a390de40de7038301c780e480e7603a503a7c0e44049e486381a1808f406784537a14d90cac04e1027001465181c882f45530134008d814aa0e0c127a0800840142442175848360f97521081ee90a7a05e1126103edd49a40c974627066d849ba0927434f234f91a7e8689068b01a301a4c0d6f068b893ec081c8418127c882f92742663502bc26b808e014c249e81002080084015279020bd084a230e081d0400420c2097820021005134e042d0298220bd08e00418081d0be74667a19a10cac0caf0863a6b701d2c8c0e46f381639218c2f5c155e08df052fa35b90d120d3606af81ad00d7406bd48ef0dc7437221b950dcc8689068b01a300d1a069e035801ad41aec069c06bf840f117ae91de0ac08a5603310157049708c4e064ba371d0d120d4e486104014cdb09299129e0bd702f0091590c80064a46e3a1a241b0e06cd122b820bd084a058c044f85b58200a122117ce8927434f21a241a5c0d3606e3819290c80243d43a323a39491486f206f3839d848c28736027081380181c882f465781610107c05e0171d0be7432402f7c0b78243d43a323a3d0e9086f2037a837b81cec2461439a01cb809c20c0e42c2115d82ae2456820022abc11be0ace452fa35bd0d708d16034601a280d5a0d4704f3812b511fe8451020728930083209f73b430aaf046f8a5f8200a1c9048488a6f451b011b811ec08ff4417a1060232c106104f4100509128be7521ea1d191d1c86f206f381c181cec0736024f2910909c204e00607220bd195e0584046b0b8e92122815d11ae065902c20b8e85f3a333d0cd0865606578431d35b80e9646072379c0b1c04e103a0862682002325d0dca868c06ab013a9136c8402413d0de706f701c940e40908a0e3c0724028c85358272818c4481c19b607dba9044fa2419140c948dc7434481a780d440d870366840f117ae8eca0802886e021a082f92000315c192e8dc7434481a780d440d4e06b70361c0d9a103c45eb88ec8eb1436f91b7e8689034601a780d440d4e06b701b942078864a45eb81914eb1412210cd485dc05e3817840bc823d911f3a19301e5ea084117423d482b028f7447c28a8647c5233e0be522e84737076d075301e400f248bca1dac078807e781fc917941da00f0c07e507ef83ffd17948e6d0ed40ed7078781e241ebc07e807f301ff81fde85d911b4a3ad8200a1c090e089d704379037b80b0806f1071381cb8166e84f1458f01334417c1c451c4e86f206f701c180e0823890aac049e83228156408a41d8f02c605b58244a8ab5189c1030464ba39d90e788dc7437901bd40d120702070781a784712103c4487a253c83148dc446fea39742ec87e09174817640ec807ea03c0204c8325260802d941bc50de886f2037a81c081c1e10ff4244a56f42b0419a90db48db7434481a301b8e06ed40cd04500a13237a454381f781f8e236d0fc122f511ba08d5d1d9c0f0703f6a2f2875f03bd81f7c8bca0eaa0edf07a301e9517948d5d1d7e0ef711b3252cd1bdea2eb465f22ad4627040c10c620c97473b21cf10dcc86f2037a81a340e8c0e9706bfa0ac832c87ce919688cf4469a235143a903b1917948ba4455a8458077f204c86270325d1b8e86e5437321a240d18068d06eb81b480db0233e05d305f283f501e00f9dc67fc335410010910840a040b010e410ec043c03a888ab5189c220a192f0cd643a481d34e1ac158145fe2f9e08008488518f08c3508140816021d01d9110de0eaf4457a34990d1206da08be16fa85f3a11600ea407804a59a1bc50de88def437901bd40df00746074b81cf8218e103042f70442115f040042b022f9917cea2e91026215d815dc0ec6077f01fa945a294b3462701bc51bde9ffc486d21bc80df00d0e032f01d180e7c69ca0ae8076203bf08ba5026411600ea407804a59a37bd336c86f8039f1030910c066a820022f9941c6a2c642ba015d815dc0761076301df41dfc07a503ee83ef80fda0fdf03f881fc80baa22d1462703158455e1ed20910866a464ba7a4c1b8e8927434482f5c0d9a0dd709a505b285f3219a9443c8bf6032601938193c067003b503b5c1e1e078907af01fa01fcc07fe07ff82fbc0bb422894627031580f74a1870fa00158117cea29c425a811d441a6890e4657819580e0487054d6e01bc80df00c0e43a501d24e72c12250ac08be75147232bc0cac1d580d6e01279181c84b60467819802254243e091285605069a2b98096c820609108c9746e3a1b910dca86e646e721a241a2c068c0346834780d100698034f01a881a9c06ac0358835b80d9a0d7606ab036381afe06960493a2f5c44c4a26903dd2861cfa04100144a0040e512b215880a7404723d5f0400512501ee944a0040e512b214e814ee0fb743ea223bc0cc47a7613ac84ea512602b39155e0559136d0b160228840ad0b402d9a098004c20aa104e5111e219140ab204520ec7888c4095a850943ea211c913cc8539054b8ace820023e5d44560fb74557888c40fa88539052f2297d0850136608d40659105a8121908dc1911095b05604477819880ab809b70537a1c910e4a86f206f381c441cee20bf3e85066a510921d501dbc07a1102621b590db0868903468375c0dcc819a080084885102221d808780491104aa65541b8e9d8a43448321c17ac06cd0b6920af10fc887ec43fc8a8707e3a1f79045a3bd81e0e87de0f100fcf4117078603f2a08b8244212250ac0866a50bba1514151c0ebf077b81f780bb421d707b3282850dcc868d06bf8818d14ee053a03e721f590cb2046a0331023bc3d3404854573012d4096c2080199d056045f322f9d430e1f4010dca31380c520c4f02fe21b691b6c8689068b01af41b8e06b21031a19290c8a07c5428a8863c433004f04278a424809ba10f208568c0e864ba371d0dc886e64344834580d1a06da036e835fc40c6856045f3a8370431e21981069a32bc0cb20656108721f3935b80cbe0687014e4181c866843eb21d1911de09be02af20868244a15810ae204b5025b013c109e2849e48791d588388a389d3abe86f206f7032bc0e94074821a70be74378a1bd11bde86f2037a81be00e8c0e97039f0431c417e06684ffe219a50cbc69c60800866a504aa371d0dc886e54373237390d120d16034601a341a3c0d4e06b701b680dd40dd706ef01a941aec06dd0374035581b1c0d7f034b08525411686714caa811600ea4077e04070321c17ac05da107a81dc93e808def4cdb21be00e7c82fe3d3412160800848842b0219a9411686714caa8116008b408b603a901df8100e080e033f0321c17ac05da107a81dc9421c211b0457a22b9168e04440228016591dce998b03baa162841a284d9108e2343c0aac055803bc2198811de09b70667229bd34021d1a3f7e341e0ac40d0745f3222bd168e044402cb216280bf8865d429c81950098c307a0ac08be645f3a3359194c0caf032b019e10e948e97437901bd40e220746039e082fc181c86150330017f10cd08af6060f215c812fc13c617cc88af4222022b908a00b4702cb216280bf8a0e5027522759136c898602ac01540567415880a747b821e5e0f1603b683a980f20079503c9208b8244a1581417e9076439e212d4096c06f50707849e903f8428104742f9d19aca0be105f883150de4074a0863819e1197c1d080d5d1a5c85f3a1c440e8c04f14667a2658e4bc40a45f3c33591cec873c437901bd40e8c0e9708638823c33c42f9d0e04a07f43790317c0c5a663a1dbe0f4603d5208b83f283f3c1ecca0634863829dc0a7407ce43eb219640cc4333a192ea095462b0f6682002371d1b9c8689068f01a200d2c040e422708ae864ba41e0caac16c422b466d8fa0426b809aa2ade197c333a080299b6103f910f9044881b5026418a422aa813220f26706340229be088827de0ac08a861e5f0aaf159d06694cf4049e838121c150de406f803a501d24869c1cb00e8c074d059ba431c172c19a20ec807803afb109f1b8f0a5e08e511600dc92052174d0be6436b21b610d12068d036d01b99032c4d28325417f10c84192a0910866a42a20151456741bc8197c074a0cf1098f426428144153c2b3a08a8287a17ce8e7603a0030390b1c189a0d181b4a135e04d6156f0659199d054d147d08f6173d040045f327631173e1f3b4627075f512de04b8025c812e812ec075603b801e880f4807a907ab81eb80808080f05f7017e4401a85d21012a19a90ac4053d053b0315d1b7c868903750375c1bbc065d05e3817c0f5341221178e05e402f808051190e200c0493a2ad8402086890351035b81b0e06cd037503778fe1419a90ce28dd7434481aa41b7c09cf18af20011e2d069e469f21a241a2c0dc7036201b380c94858c02d085b284ab08ae82b022a18ff9417150cd2998c0e6d0cd64378a1bd10de406f503a303a5c0cf090c73a6106612241066a4cdb07f7118ac05bc05d321b410da48689034601a780d440d8703668375c0dca058c05e3819c534648c870cb1864a83cca7d000bc2066a4fc307e4c3f688cd7064382f580bc81fce42ac01568fa341221159c9fbe434481a780d440d6e06c381b340dd40dde0493a62c51a0e84a80297065d869701ad00d740dc706e7811900c948ca70290831d82a847e5d0ac20560433522f1c0bc8067146eba1bb10d120d16069701ad01b9e06b206b78375808c80ca70845819700a42079c452f01e790a2a0f3f4aaea1988e8442b3932fa8aaf02ac9f46833521af51afc8d7f434481a300d1a06cd06eb81b480dcc0ba64c20194582b102b1c178e05e402f807d81190e1f7b03cf214e43dc67a920ac0846a032c87dbd18ec0f36428b01544099204f1429527cf0389419291b8e86e44344834580d620dde03580422c1a0e89f6065b03cd933161d082f6705604335219c51bae86ec4344834583d4886b206b7837580a72108b032e01e790f38853242350145408dc04864382275c11bdc04cc071384f1879fa1e710cc41d0802b021454eb3c1005086a0866105f0e8e46f38722820022f993c481e560f4987cb43c9884b8025c812e812ec040405f7017e4f48c19a90a700562056387c1c220a11380f10242310a74053d06e3a1b950d12068c035101b340dd40dd706ef036380da41f153077102b174d040042442321c17ac0d0742f081790124e9d8f020722e990cba8af702c5102b820022f99097004b904bb01d580ee007a203d48101017dc05f90f67a17480a7a0a76029e01e990f328f3f43cf219640c6206620667a1d191d1c86f206f381c180e441edf464382f58192c8dc7434481ba81bbc065d1a0f048942b0219a9178e197d4338a253c1bae849e43448154811ae0dc70295240b409923cda0bc804884493a2f5c178e05e10244219a93d5c9eb70338a375d0dd88689068b034981b8e0d6f06eb0325d0cb805a40299212a022b4321c192c8dc7434481a881bbc0d07452b8227c256c19a909d21ea4434481ba81bae0dde032e819c5190e341e1a5c06b4035c8373c08c8053e46538522823501964090c87024382a1bc80df0074a03a48431c66741a793c447a42178e7a260cd4869e4350a1a241a3c0dc703771d7e824427979190e0bd6064b2371d0dc886e54373217840bc80689068b01a300d1a069e06b701ba81bbc0d2f035801ad41aec06e80369035fc124e8ca7055b02b391a0e9e6042e90197508c8052e4290812a00aa0982c063b09f7832ea6300297419a90ce28dd74344834981b8e0c9742d208af833521aa51aac868903460375c0dca0c96464ba321cc16c122117cc9105089c0788121188dc74372a1a240d18069e035101b341bbc0d560f18817f10c841e3802f2092785f322f5c178e1d8a455b0341d0c3843f60800848842f20249d17ae0bc70ec52321c156c1d8f02072261c4eb42f58f0fc1b693b0a8689031c90c28f0f02f1cec54100109108be643352335c190e0bd60ec2832591b8e86e44372a1b990bc205e40344834580d18068d034f01a881a9c06ac06b30361c0d9a06ea06ef0347c0d4a06b0035a835d80d9806dd037401a701b1c06d206bf8249d156c0d074ec7810393bd88c6f02d0817f1186e16ca09108be64ee6217483bb685f4065b86799186e0ca7028c01148095005b244f3816880b4076ae17cc85fc432ea163015fc0a76046f816d5159c84520ec921364098a052e428e0c1e8200276f90834041d02d2a2e9917cc859642c5016b80bf8865d4256a295cecf42f993b6e1daf05f3217f115fc1d9e0cbb0be64ed8017f115fc0c1e432a214e432ec2f99186e05b245d3216802cb410013b488837047fa2b1c0a7804fc131d1d590ed0a23f820f42b390aa088c60a430488456727649098a0c1e428f014703b268452025401364297460e820f419500aa084c4183d04004228868242dac17c917ac676a0cd49d850338a4231220c375e0cd486da46dba1a240d180dc7037684d2864b419a932aa1d7648be236dd0d1806ed39cf1cec3a4f04014244a117008ba04860edd0be7438121c110de40dee073b0389c181c84dd09e109b709e10489466b21528317a3eba08008aaf053b1d4885f3a1c453a1086f20330198e83120c0e822289f785f3a1c191c1e8708437901bd40df00746039e01d34e73410010ac08538053f81ec9155e08df0298a12b5109c136617cc85fc462ba1b690d1236fa166e856045ef832bc0cd28ccf4687817200bd274d60d0c19e2195e2e1e0cac07460cd304f14ad209fb832b06698379013340e2213c61cec9adc43790343c0e8c19a217cc866a45e3873903a2419db4338a17c01bae86ec4377273ed0d120d16068f0371c0d9c06a10325218202fb8658e17ac198139f70cd6438321c210de406f803a301d3434ea19960e229a2a1c4f108f142f0476121d0be7466b2327c334887cc4667a13700e90902609e11a4246e3a1a24c5c4253c24f42f990dac86d84cc421a240d1a0bd60373019290c1005a132d30c870c5fa1a2432fa889f302b184039c90c0e48639a70836d236d91b6e8689068b01a301b8e0d46036201b381a7e06ed03252100117cc866a431c819c53162996346179b82859f86de5355404b439950bd72f690489466b27298393085dd02ef02ef8177e07f64e3d01ee10bac04014e5686e210c7a0b0604cb013c5204a0712438a2379c0df00731072f016b1166e888f2bc704dd03300163809e08b974388a1bc8737c122519ac8a8f02a40152838f40f674e4e06e2109ba6dee0c7a09960278a569027f47044e4b41980607471e430e89b58434481a200d3c06da06eb85ec80cd488af4693a1a591a2c0d1e0371037380c948cf6343d04014396039f80e8c0b37430a266f4163c099f105f17bf22f9064006438190838e89c1a22f90be6433521ed9383405fc4607871900ce28dd74376a1bb90d12068c068f03498322660560cf21c4c43448717930b4889f2d570be74d5da2e7c38ae1adc060721638d5e42f9d19ac872c439721bc81bdc0e7603a501d20386a303a31a4122217ce8cd6436b06055113e05b10227017c90bca0b9f0807210600b041c2e0607270c8166e872c439721bc81bdc074a03a4019e1218e065e0cd1040145f3a2c7c188e436e08028560466b239d91cee873c439f21bc81bce06f5037c01cb01c6e0e9706f782cdd0cf0882f455f810c450f412210db48db7434481a301a4c0d3f03768634845741394e06c223c08488b860b5904884244a158117cc8be7433526ebc37641b58434481a200d3c06c803668375c0b3c1bde0338a2f5832d285b4460781820113e1b8843252249d09ba06e6449f013c10d1a049e4388a389d0db00abe0379037b834428e3603a501d20173e0a1e48638188433442f9917ce866a466b2335c0cf21bcf42fa0303c37449b8846230323809e09b810cf104004200a2f9919ac864802fe2633d0c2a044e0dc421039132c04180278a4094105e87114713a13700de40dee0d25a1d140e9407480647a1a10218e0caf0ccd0be6433526bc836d419a90c800c87032106e890db48db7434481a301b7c06ed062ba6940338c12210912856045f3219a90bf88c0f0dc42137409e09a4b4388a19e40de40671471b0375d0ddc8a1e434483478157c1815435081279113e4fe217ce8c0e4ce7a69d073b416d10b64884f0b1907114379074a831e8379c161c0caf21b904f04bbc0a178dba06dc136e61f1a0c520c4f0bf907ca432286d3008a061d235541a9a4da306d800f60917c436d236dd0db886890346034781a4c0d3f034704ae4bdb4191436b08689035601ac41b0e06c803669a8c85f326bc43354100519ac86f1073781d28105e8678458f011e4197c2e7a17cc8ac6095ca1a791a7c9b430d4104e50d76212d0d9cc1a241a2c068d06e381ac81abc19d844f310cc8d0087118af18b378200210050910844e044f81758362c8689034401a780db40dd702072249d2f6404180bd306c78360889960583013c5204a07144417a1be0163c6c1617cc861502fe218200c948dce468f01a58457c10051b7c06e106e386be80c948642062ba303c360886600d5d24368218e874a437901c44d5a4397859bc100517ce8c0e4ce7a39d90de407110396013c108626af217cc8be7466b2182018ae8c77430a819e4d7341a240dc20dc7032521820d4dc2f58d5dc6ac435b68dc7434481a7825725f9e35b80c0e44cb013c50e228e274379037b80e94074835331ac919ad0be64335212d0302a868906eb861c9190e06420338a17f10cf20c0f05f3a33590bac1ac30607239d90e7886f2037a81d181d2e6a660b1c06600d5d2431d0e9486f203960160859bc5f042f9410050cd090da03a4237b81c4e04f142782132887141b691b6e86890346034981a7e12b9115d0be643148313c0bf886da46dba1b710d12068c068f034981a7e068e095c86444c2bc33d863bc6a583e44431c0cf08cbe0cd11a8946db236dd1a2c068c035901b100d9c06ae0365027980b3c04503447045034c90be743832383d33ee86f2037a81c440e7804f1427822658844c12d0113e1a7646e3a1a240d10069e322317c7115f06560cf106f2026e10af8334a32bc6074198033441914192c8dc7434481ab00d620d87036401b3413cc059e344705604627045f00f6c8542025a05f9c302c696e342a303a17cc866a46eb861c90c8006450643819080f90867142fe219e4181e1a4b426e01374ce7c158119ac84f04388a1bc81c6c074a050f22afc33c42f990cd4864a4cbca18200b4205fc4beea30b80d9c8d9e468b01a340dd806f00bfc0671833522f1c0ce28c87316319c1422a21c450de41bfa0de40dee03a501d2086a45be8096822ba179c19f608009a1a17cd05f245eb02f5cd0142f992db0864a43040c7783228142116ce861d0215058c84cb04f1833521b200d9a0dd702cf019c5190e16d21b4c179a0dc88d1606d385e6821484ad839221c950de40de7039403a58865c63206e3c1bc8392423584a742f58338c249d17ae17ca0c88055a0a13048943fc83f1824f410050e0c8e0f437901bd40e2206f4332f066a4c1e8dc7895c85f2834085f2863799e7835601ac413cc1426331a1c1a0c52325e17cc8bd60683a30dc2dac1598257299dd192d047a0a6d06891a6d11060d3d10eb0be5198802f922f5ccbec2f990acc12b94325232591a7e86080346036dc2fe42f9d21760c0e4278a42b873b41ad0523419a90d5806b106eb827980ce28644141f06440ce304f142782137485dc2b9833441bd11bde86f5037c19af86f322e5d1bce1ce20de286f446f7a1bc80dea06f803a303a5c0e7c0be7466b24369218e0660065f019a5181c86550cf1040145f3a3359193e065007c3a333d0e8c87484379037b80de20e2709e3082f837901bd40e2206f4039e013c5105e84cd181d0e76181d06f20e8d0de71d1d0560428a814587bbc19a90dac86d8434481a341bae06e6305d195e044f865e517ac0488433522f1c0bc8576e09108be642f20249d0d3c8d3e4344834581b7c0dc70367019290c1005a1062ba30bc2d942f990d9a06da0bee05b2856381584298c12210bc805a10493a255c2d9412210cd48c8705e3817900ce286ee468f01a84c68c2f99189e062902fe21b691b6c8db74344834580d1806d606e381b380dda1945464398c78335219290c72067145eb01684c97c2f990ff499000c96a313c0c5205fc436d236dd0db886890346034781a4c0d3f0347191182f922c9c2d9415811fdc844e02280227c1f2c85150bdf8158117cc85420c7d05f490d120d2603708371c0c94860802fe230bc322086ed437721a301a3c0d17035085ec8457c12210cd49901063ba19c517ac15ae0493a34f90d408d16034681b381b2c059e0b650cf60cd50560432281908190e0f96428a98f9821a177e8200215810bc018da07f725a99089c089f0b55a1a241a4c18e20c7421bb50d180d170c72840e82b025e982030841802c101508c70c21fc457c10050b588730437901bc4105e84342fb7048845f3218a40bf88db74346034fc0dda17a6044f8927867b067185f321b200d9a06da02cf017f1185e2d9e0d125aae17cc866a4314817f11b6e868c0376983b846f8ba68c1e066a86170d0782b0226dc0ab804f04bbc050c833521a780d440d8703668375c30768400424422f9917ac05f242daa2c9c0bc80c2f0493a2ad8095a84290b19185707f7261e408ac8d264693a1a590d120d16068f01ab00d9a06da06eb81ac01b9c18440200a122517cc87fa4c3925a9930a4864503210321c0c92186e421a021b813ce05fc4417a30582d5686f444fb8253c0dea07c247078112024f421fc307e07fa4b53261b82fce1816036401b340db4059e2fbb04014244a321c30a48434043701668115c882f469321bc50de88689037901bd40e600e0f0b55a16b1129e45460db0868d034a88ae85f32313c0c5205fc4c0b06da859302e9c303607fa4c1f811591a4c86964344834780d9a06da06eb837383082064a42d097dd83352321cc1dc19a9110e60aa0d120dd705e386718244219a930588bd605eb8249d0d3c86a14344834781b8e06ee0325218e4338c16900b44608a3038181f45eb82f1c0b4805a20338a321c0c9485b44b3a8dc782442249d302c1a7a302c375e167e16a64bd285efc2fd88689069308ae8244219a9124e8446435021a850d1a0d1e06af01bb813ce0671454f09f68244219a92fea86ce46cf234580d1a0d3e037601bc02fee0cf604a3019c5124e8ab61a0f048845eb97ed824422d9d0b6a859e45eb836590d1a06a004a30927836401b340b3c17e50beea37392ba422ba190e17c105b3217800b12058202d62573059bc5d8c5f3430bc2fe4225c08a0177e47cb213700a1a8e36437901cc0be041001080284884244a15810d10069e02072249d0830093e2f5d04884b6c21bb91a3c09460350892785eb96ab82cc91b6836d236dd0db886890346034781a4c0d3f0347022bd2f6422ba0bca249e099213c60800848842270227ca6a420bd1bcc86f446f381bd41c6e0e0f085915078bcf066a843f81698169e17770bafa10942eea5e76190e4fea0ac08be64b7da313822f807b942a105df808ac8d2643448361c0d9006cd02cf05e241f2c864505b3a30bc2c64100509b804f04388a1c510de406f8071b039780a1a885e166f0897022803e5909b8050d4278242b871b45dd42ee85bee24261b6a0ac08be648be01ee50a2a0f9642280191408ac8d26434b21a241a3c06c80366837380b3c0b674325230bc0c1017f2080296c90b8ba10600842088e0211045e82e940f2e4b7da313822f807b94278a1c451c4e86f206f701c180e085b4a2df684004244a1581189c117c03dca13c50e2287124713a1c510de40de706f701be00dfc0706070b038d80e3c0724039b01d201cbc049e42e222e39166e8b8f032c816240b9216f4428c82b5815cc114f0a83812c11f6c8456422aa34990a18868904d381a200d20040e423808568200a1225105e86f146f321bd10de40de7037a837e80e1a0711039601cd41c6e0e0f0b7881f09089284a505c7250802df68c4e08be01ee509e28659134d08af469321a590d120d1e06eb83738b6c43138166e85c80cd1048942b021120093c894f0b74a11402d10541e08ac8d26434b21a241a3c06c8036681b681bae0dce02cf05b61189c0b3742c482d9917ac5aae17cc866a464b2325d0c840c872ba9048942b025b34093c84b521cd048942b0212d8094a243e0ac08568056b96c58ac0845682b025afd0830088f08bd05a603e1410050ac0882f4378a37990de40de70386838bc1c6e1507022b234990d1206da0b4c015812d1a404e091084a1120d0488433521a781bae13fa124f14d20aeba21fc2d16903207972259c2d24056042c105a5d111e07c24a10050fcadb41005105e86f1437901cc0a2bc2e9c2ce4872d46f381cc4a2c415080a80134a2c7a0f2e425a1687855f0f968200a12250ac08bae0b3381f09111e04480b3a212d4093c87064707a1bc80dea072c037a059c8417c1a24366c59942ce28b1e2ccd04014244a20bd0de286f4437901bd40e040e0f0883890e827b165b82c10b368200a12250e58872e4379037b80de20706038204238417c22bd28400d26434b21a241a3c0dd706e7049dd189c0bb60b23857b108028b07021081675121e872e46f707048244a1581094804b5024f21c190de40dfa039604f44224c259cb1b41744af141be072f41744178c05e20ae885f282c1058a80f8488af469321a240d10069e036d057cc291815f40f7304f60b08857b8115e942026910be64335214f428228689035481af41b8e09d642752325d192c860d061b018e813de05fc4567236dd0d0456d608028560440f01088115e9420069321a592b020689068f01ee51bae0dce093ba31382abe85d8039621cb91cbc86f206f701be01c3e0748038a045c5229013c60c6257ca189c155f4396a379c0e62515e189c57b20ba25726091285820aafa1cb51bce0dfb039881125094c16aa163c20be0910866a45e3017c90bc40bd705eb0249d0ce286a1468f06ee825a15b188030db78228045682fe231b8338c347834b412210cd4869e06eb85100493c1cc51bce1cb6211a20be0910866a43442345d0d12068c036b034fc0dda0bc602f925104493c12d4096c127a0802890e4487a10c088741a08567415083dcc1a300dda19c60bc406810ce3158d27f3092742310906844308af847702c782e64379c703410010ba2090642412231c11bc103a0e308de70e250746199f06d6434481b6822f851d20904868c0d390400436b21b610d12068d034401a54a24c1b590db08689034681b681bae06e624ef07304398a39990de40de7037c01bc40e0c0e36070301cb40e3455ea1a4c86964344834780db40dd706e713fb8aab81f09284015700ab7022b9115e844104430113880c455b8113e22ba1a4c86964344834781bae0dce093ba3138aafc1209095417ca09108d26434481a78178c249e0b0405d80b3b04014278a13c1132e04de105f08cf121f040142b0252d112fc151d0797254a80f729542429c029dc0a740fa747db213380aa20bb60417a27fd08ec0571121d048842b02539422f809d64a3601aa51aac88ae4457a1a240d1808970a3d81a781afc0927425101100159c937802ab03e590a28143a0802848942b0214580994054104ffa4534105e856d024f2239c0bb2243a0802848942b0253b40f72851602648132813fe914d07d3a20bd152c0acf024f214f0084a094f0a8221a241a4c08ae444b8143808a03e5a08008488434401a781acc040e4493a1180088008af4693a1a510d2a8d16034601a340d6a069c06bf828f911fe8ace42960518829e8539422f809d64354a1a240d10069e29190400424421b691b6e86dc434481a301a3c0d260354834fc0d1c08ae4457a273d28f6084e0493a1100207410050ac084b40a2b01f09296086890693022b9115e887f09fca1cc10e648e66437901bd40df006f1070f01c682968883f0417a10d009a4855104ffa11400a283e5a279a1582080284360433882f8200a12250ac08688034f01b6828be07b948be052301e5c84360433820bd0de286f4437901bd40e040730070784fe510fe04480457a127928d884b5029c029dc0a740fa747db211d0176c046a090b04004244214f428d808ae4457a21fc27f28730473321bc80df00706038d051ec124e844022e5048942b02253c113c049e47cb214508a6c2f991b5e86d8434601a341aac06e628cb04a8124f0be6434a21a590d180d1e06ab0373809d489d6464ba3259186c060d0bf90401421a021b8105e86f1437901cc00b0405e00b550401427b05080287e07b9421a021b8105e86f14379037e80e60144527f308ae4457a11300882103a091284494253016082d5417880bd819c60800848848be050cd0d120688034f0375c24ee8dce468f01a58a0ac2f991a4c06a906e3822bd192e8c96431c013e00bf88c3609d314114344834980d520dc70457a275909f0325e08008488436d236dd0db886890346034781a4c0d3f0347022b9115e84410443115a820022f990d1006da06eb849dd0dca868c06ab0275909d484c002608103909b017f20dac86d8434481a340db40dd70373045f093bc1794338c16085abc24f8493c1005121c870247032381d0e08870543790379c0dea0dee037c01bc40e0c0e1f071b01c780e4806f9038c0393c0e620736038e81ca80e680e27039701d24105e841809e584f4116dc05b802dc81fe91fdc8b070b3b046908e904f147f7414010ad827fa0a200512051301f090f7284ca09e3056049b6215c80ad2056c09c581f09276a13a442b284edc0f72853a08868fb6820024e7c2b0410010ac08be6462b0313c0c5207b942fe214540db486dc47cb21a241a3c04b4069301a389b8c12d00800856049c901ee50a2a0f9649cb2371d1b9c8689068f01a200d2c4dc6192e8c96431c018e8982448fd0982121143448371c192e84f8242d040042b0214500a2c0f9644e301ee509680c5609b784de009d489d6426a825f8081c85004344221fc909c10010d528d56434481a300d100694020721134457414e81f6c866214df12de42b104d780f84936442650133826be1ee60ac084f10809a1ee50aa20a771f4f066a497e04cd512fc04f103dca29dc09cc04c107d3a4d09269286da46dba1a240d180dc703768325d0c740c870ce3105c17cd0d26434b21a241a3c0dd706e71277820022f99192c8dc7434481a200db406de0207217f1162e061e465b1150820024c751b8e86e5434481a300d1006b106ab01039264807b9427824c28134e0f96432292e082b0214e81f6c84e944d38135421a43e5a0ac08c97464b218e00c74130407cb24c280f72853a07db215700a1889a70274a1aa50d1206da06eb92778278213c5136e099707db214e47d3c2f990cd48c860322017f10ce28db7434606ed820022f9918ac0c4f031481ee50bf884f04278a1b691b6c86dc44d38265c0d120d16068f03e9d1b8e06b20347014e4081c8fb644db83e5925be86490226850a8322864a8200a2f992464897e02110211c24c207b944cb8132809e08fa7428c81f09134e0a97095b2313c0c5205fc436d236dd0d12068c06af81af41b8e0d3f035704ae4159c92bb04fb21929140c279e18ec11b60ff50488425902598493c1221255084b204b30249d0d3c8d3f4350a1a240d180d1e06e3836dc0ddc49de08008be64335249bd0d120688034f01ab01acc06da036f0375c081c9277437221b991a2c068d035801ad41afe0ace42ab04a0025128638031d017f10ce28b170341061e82442429113f489e74557015640a300927449f8a3e8335232d80d0005360338a3ed90c740aae04f390a485f3219a9192e8c96431c018e80bf886410ce30be6433521af41b8e0ace464ba32590d040638031d019c50dda868c06db905c82b023158246e123f03e1227fd152c0acf092721a240d5206bd06e3813a1159c8c9644d3814140a183e5a17cc866a436d0375c13ac8d564346035f80dca0ace464ba32590d0406714637105c88f9a1a2424228638064ba27590dca868c1aad0488425902598124e91f40d3d04f103dca315823f4887f025a01581242c07c24809a15441f4e88af46932349d0d2886964344834580d180d1e036d01a941aac0dce04eb23259130c411623fc84c10908a1a241a4c22be08008be6434401b68081c85fc426c02c5c09d486aa46ab2355d1a2c068c068f01b080dca0d8f0816903f84eb235590d180694115f042444ff015e80f8491e508f921a240d52275a17cc86da04eb235591aae868c068f01b941b1e0c97464b240ad0c7041fa08008be64260847590d120688036d010390bf884d8058b813a920568d57468f0d8f86e3840b4161e1fea085440ae22be051a07db245a41f4e853902c282cdd0b3a8b6e02c691bc82442357c0d7a09f645672279d155e0d5e4493a1a3435041a2435ec192017be0b77425a0289c234205e00b590bd7124f0488434f01ab0124e89e70443013e908ac86b0468b0d2785570191408a00ace435ea1a240d9006cd02cf0b678200a12250ac0887f021102238111e049e43e121554152e117103dca271c12fe118e07cb22af823161432155c04d40322916d82b0219200ae40a2e48b3a1408112e045646932349d0d120d16035601ac013ce13ea17cc862822210400436d21b710d120d1e069301a3808ac844e081d05604278a277d0a2a139208a00ace42852424c35ec161422c62cde0ac086480573a287c517419640b8c85c8228f0d160d99115b028c915c85bb859d83311158833111508493a1130207415810a6c8ad60cd106d6487506d882b0215484a742f3c24f41964667c15810aba452a229615820d1836be154e27fe0cc414da0db017ca0ae44436080285604381238190e0a86f206f381be00de2072203a4820bd199c846802b70528834421a390d120d1e06e381b7084641a2020743359218e0669433421954197e19e2121c87024382a1bc80df0074a03a490d4836e2347834741bd41d2e431e17ce8def488d81be00e7c303a19ac86f1437a243690de406f5065f81d181d2e0678432a8669831505fc8487a11a4417c198833441225121c890f423a0119824f411d424f41a246e3c35b91ade8689068b0371c1b6c423211de0bae121d10f8084621b690d1206a909d506e5434603558275431d8218240b60dea1c66080284cd0266020bd0f9c84de029c87d6834486d6834481a340db406e621190475121d04cc04cb83039137e20be1afe8c97434686e684fb013243df439fc30a420bd0de286f4437901bd40e8c0e97086386688863866982ae050c85f321ac40db405fc430b01860507c431c573c1b99159c868d1aff0560466b2343c1a1c19e20a3414a61b8e325e214413f2132e04cc216f0e0f460721bd439e4100517ce84ca04cb020bd181c8def437c073e83790e76855f049e82fe21a2436d41c4427841bc8388c10051cec873e437901be00e040def0487a2118417c27d9192e86b0468b06e48477090e83448d6e864ba32590c7041721cec86f20e050de71c6f05fc464303259141e8dc7434486b184d38137021161f1609ba303a121c88e7093d107d17cd051103228a0f84df8c0e85f3a18c00c5c303a2104325a1b8e325a0c8a325a17cc8b2f4597215f00c3417f2192c8c974321031bc2fe41370278412210bb819aa09128be7454383bdc1e8c07de07e383f3c0c5a0c5f0607239d90e7886f2037a81c081c1e090e4487a11d4119e127a17cc8c96464ba416d0c1806420bf9048845f3219a9165e859642e8018680bf88c6e0637817702f342f99144c0c96464ba41150be8060d04eb213a50a740645136d0be642fe230d809d284ea453b84c88815a2cb90ba016060910866a466f819c0493c12210fea07e0124f0be7430884d1834486c58543056084bf89d685f3a31780c58303a0b700c76192f05b9062b0596862f818b460741c111bdc389e17ce86f146f7a1bc80df00711039f013c518be303a105e849e437a21bd4707c1001091087e507ef81ff0804c2f9d19ac8c66031a813f83e14100109108f6603da03dbc081c8927468ba1a3069fc100109108688034f010390fd8249e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20987 25082 == pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20987 25082 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124)) (b4 : f 4 = false) (b8 : f 8 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 65, 79, 86, 93, 97, 106, 113, 120, 128, 144, 213, 215, 249] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b32 b39 b43 b46 b48 b53 b56 b60 b64 b72 b106 b107 b124

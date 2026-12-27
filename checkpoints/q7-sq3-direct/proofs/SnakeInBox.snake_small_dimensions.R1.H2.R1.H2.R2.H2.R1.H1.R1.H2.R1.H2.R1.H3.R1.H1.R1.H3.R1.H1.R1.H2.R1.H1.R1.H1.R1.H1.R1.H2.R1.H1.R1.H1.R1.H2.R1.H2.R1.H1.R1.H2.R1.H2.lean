import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 118482109704489460334379140))))) (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 42333143932933)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 25840603750407) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 114908697043081)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 100615985488007)))))) (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 119309428007063) (leaf 101715094446217)) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 119309428007049)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129505521691)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 26940786663461))) (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 130304812884139) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131404458746023))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 91882494582086001678942224) (leaf 106114751783057))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (.fork (leaf 99517816152213) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 135802102669463) (leaf 105015642841255)) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))))) (.fork (.fork (.fork (.fork (leaf 132386453901670706190794902) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981))) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 56630151012359) (leaf 127007486173319)) (.fork (leaf 137221566992417901101244610) (.fork (leaf 137221566992414602499211398) (leaf 44535120453701)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 57729796874309) (leaf 44535120437257))) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 58829174317131) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))))) (.fork (.fork (.fork (leaf 51132727140365) (leaf 59928820162573)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 61029271330891)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491847) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353681))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510599237829) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 65427317907539)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 142662397308512430458568904) (leaf 142662397276985583665217688)) (.fork (leaf 142662397308512430458470552) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928797)))) (.fork (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364353055)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 144476007398866557538582734))) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538582686) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 123709890961617)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7718330435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136905372803241) (leaf 147498100659037338362216648))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 148706731317236538923385004)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 136905641074869) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785)))) (.fork (.fork (leaf 66528306077785) (leaf 66528306077753)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114816755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 70926889607261))) (.fork (leaf 68727732084829) (.fork (leaf 114852675792886373586534460) (leaf 2089087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023825015) (leaf 70927023825007)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4309253) (leaf 4210951))) (.fork (leaf 4276487) (.fork (leaf 4227337) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4227377)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4243795))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4276583) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4456839))) (.fork (leaf 4473223) (.fork (leaf 4505991) (leaf 4424073)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))))) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 4407731)) (.fork (leaf 4440499) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4489663) (leaf 4555199)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4538847) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4522487))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12214255627) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080)))))) (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 113259361976336) (leaf 116557896908816)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))) (.fork (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 11543207980)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 113261241024556) (.fork (leaf 11543470124) (leaf 123156845821996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206)))) (.fork (.fork (leaf 109962840309806) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 113261777895476))) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825065019) (leaf 13825957966)) (.fork (leaf 14227767355) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))))) (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 14227824724) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 16309190740))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ff8c17a84f202a102a1827daddce458f983541cbe0732073701ce00e78073e073fa1d000e2009ef039a3830039d43ff8c17a84f202a102a1827dabfc56ee722c7cb38809ee07fd8395c1d7c078903e481f601fcc0ff603d0a1f89145405e81906dcd187ff18148b35c85792cd9966f4c10c851102a001504bb9c8b1f304f963e1a72a511155e82af18165c0ade0c1e2952db3880ffb072b83af80f1207c903ec03fdafde43ffcc0a00a36304981fe41c9c0eb603c281f101f5407ee2a108ede87ff0af18c11cd9c42e9e8771b0280397c0e640e6e039c01d000e2054210e630ffe07ff98140c0a8606d072f81cc81cdc0738039e039ed1cfe87400388177acbc368af7058f981c1b528e050302a5fbdb02914e54b36944461ffc6050302918150c0b258f86ef58af41578c254b6ce21786d1ff60e57075f01e240f9207d807fb02c7efde58140c0a4605404cd1779702743ffcb6863ade1ffe5fb60f0d0fff2e9187fa87ff81888bf96d3882ce202be80ff20e4e075b01e140f8807c507d501fb81fbc0fbf43f33758910dc05920200b779cbfdc601345e381820496c8c0f02f6017a8181c264906f7237bd0df0a549035201a981a9e06b00359036380d9806d8036e01b180d9c0d7a06cb03868134ee015024928c7008a0847c422225a9aef3824592cf43ffcbbce600e4807a9fe43dc5779cbb9c99035340066b0bf9c27f90ac497f3c0802dde70249211b808f8dffb04d5a26a9107e098e08290d8e46c7a1a900d4c06f103589779c0b30846610bba5ca445140b5b34f90fff2ef38351d0d4a8d4e435521a900d4c0d4f06ab036381bfe0dfe070d01be8201e131404d5a26a90f7085b86ef389ff4131e04c502e621758097406094302229691044839c2285779c1bb6a67e1bbd0ffe07ff83fec1cae0ebe03c481f240fb00fe603fc2952dbc36ddee458f82cbafd9c3ff8a19e511143cc22cb8b7aa3f6a1ffc078a6ce20e6687ff0266827da59ae42bc966cc57a0abc602da02d9c16cc5fa543c522bec7335779cbdd0d388057d8397c0e640e6e073781ce01cf40740038801ce91cee8a972fbe210b05de688ef235da351d0d4a8d4e467ba1a900d4c0d4f064d01b700d820d7a070d01a4473fc1ae7451381cd91cd6dc380249214b02515779cbe2cdf5c46a3a1aa90d480d5606c701be8262809ab44d522578bed68a27039b29ff4735c16e1bbce19225cff21a451a4e8c9a0328819d819d6073644fb09ff4131e5e291cd704006ef397cb832448bc702f30e7f90d228d264693a3268193e06510332819d819ee068a069b81a841a7e0ceb235daf16c0e6c89f6134017cdc1cd68c2e06273046d0b400a461e1202c1d13fc8416096d04016ef38231c0a4c5eea423e22378be388976082904016ef38289c0e6c8e6b53400231c0a4c047c446f0105112ec5f1c04d5a269d26288a1713f78dee86c7a1b210d4c0d4f06d5036ee6985779cbe0287365340066b0092489371386a11b873fc8625023e21a451a4c8459064d0327c0d1406620583a1684836d7bfd178e648abbce5efc29cc0492aef3824dc4e1ab9fe4348a349919340c9f03450198820da9a5d0735b7ba91b1c86a403601618039b5779c4ffa1cda11fe8ffe2ef383fec1cae0ebe03c481f240f9407d807f383fd81cfe87e247ed221b8152e5e5f2f3c08cfd178e05e61cff21a451a4c8694464d0327c194c0cf70345019880ca446bb6f5ca351d1a9c86a406a7836381af40492449b8122934ba07b053fe87baaf5521a901aee5e99424921ae50d748d7643530353c0d5206b106b381b24bd3e26ae1ffc5de7035801ac81b1c09ab6f4f812491af48d4f037c282c847fa3ff8126e24190245269743d8423fd1ffc5de706bb81249126e048a4d2e816840f60d38a47ff0363d0d9086a606a781ac41ace5e850a37847c820021005bbce0459023282c1d0828a177430a0108409b208174415c53187ff1779c144e07ba43d8379842b1227fd46c72363d0d9286a4035301aa41aee06b106bb0124908dc052c023e285e808ca85debbce0bc74fdb05b847ff1779cbc888a2703dd21ec1118e05262f2789ff5178e27a845d301750aff2269ebbce0d8e46c7a1b250d4806a603548351c1afe0d761073893682dc23ff8bbce233f45e38e7f90d228d27464d019440cec0ceb03dd227d8bc488d47435521a901aac0d8e037d026ad1354a7fd04af0263c0f6085cc4617027f909740521615d5de72f1021ae1a71835da1ffc5de703dd2839c2b1211421ffc5de72ee721504150c100f464b966b91c2e8e1a438723fec1cae0ebe03c481e280f9207ca03ec03f981fce0ff607fb839fd0d480d4f06ab0952d1aae06b806c7035380df006be2ef72424c0b2408fe423f374380f30db7445e38c114b74a124a1ffc07716eb0539582a1012a4b35c8e7ebbcb0fff2e9e0fab87ff1776dba4604a902540af181cbe0732073701ce2e8cc3ffc0ff207fa072703ad80f0a07c407d501fb81cf6d8f860cda253eeb143ff81ffe5d5e07f703fbc0ff087f903fd039381c9e0eb6075b81e140f0c07c403e283ea81f5607ee07ef039ed7f8a58f860cdb66b915f407e66eaf9758910dc5da8451381ee11ebca73f1340066b047b6124abad85d9546a3a35390d5486a406a7835580d6006b2035c036380db80d7a037d011f909249314049fa7788200b760d0d7086b9435d235d94cc606a403530353c0d520dee03588359c0d92131404d5a86750bbc100511fc847e42c9175c4b6e88d8e46c7a1b210d4806a606a7835dc0d620d6702492843cb37c85de1ffe0bc72d5083f5d152f724e1ffe4ce043520351c0f7084015340023f908fc88c637bf0fff076f228aece043ffe0a143ff8b3845b432e91974f0ba728511053f966b9b3662bc62ea8367101fcf7532ba9a0731558e539582395cf887ff167101ff60e57075f01e240f1407c903e501f601fec5d3d03b8a28d8ba0c1e62a425433e1ffc07d96ce2073987ff174a41cbe07320733039b81cde0738039e039e80e7c0e7e073fa1d000e205cdeb5290ffe2ce201e280f940ff72e8b5d2087ff01ff9b3881d061ffc5d0f072f81cc81cdc0738039e039fd0e800710b5290ffe0239173e1b38807fe03c501f640c45707608028ffe2e83214480f7487b0446f0119420a43ff80c445cfe07ed36f88b3168a86053fdc1d87ff01ee9145e5b40454316adacd743ff81cbe07320733039b81cde0738039c81cf01cf4073e073f039fd0e80074103880325cb9bc8511053f828d8b35cabc942bc8af41a1ad35a60c445b40073bb7340b31693ed44f7828a80e688591039d217a091d83e88b409057915e822bdc0e748594054b96f5427da0e676e4322458b9685cb65779a351d0d4a86a4035301ae00db80de70379023ed125e092e0a0b0b6a823f29a0039b41005b9085c922e4da1a901adc06f106f704c50b94a08fe46bb29a000d5206c92995092e2dba21b210d928d4f0354836ec1bd40d762cdc8544835c0363811fca3db2dba239ad178e0a2726db17b686a3a35390d480d4f035c01b701bce0e1a047f224bc125c23a316d55c766e41a10b2e2a571dc09248d7746bd21a901a9e06b806c7035380df008fe498a5b74939f8736ae30011f90d7086b9435d235d94cc606a403530353c0d520d4706bb81b001bdc06fe06fd01c040d92131404d536a044d5cbbcd1a8e8d4e43520353c1bbe0de706bd03868092490a708390b6a8200a2138b862857915e821ce90b280a972dea84fb41cceaef346a3a35390d480d4f036e0377c1bce0d7a070d170f0092484a0b36d5c37451381cd91cd685262a055c341cff136d82b141a4519340cf78d77598b49f6a13e414545c2446a3a35390d480d4f06f3838680b22405930790401420a21ce910540594054b817a187343ff8b3880ffb072b83af80f1207c903ec03f981fce0ff62da003f69b69284722def24fb513dc0a2a03d0b6f88b800842c03f121650152e05e82476131bc2b156fbcb7e08aca2df8812491aee86a4035801ac80d7008fe6df981128228c1005107611461ffc51beb3f811fab7d086ba46a78359c1bd40b6e424c8451847f25a3d092c0deb435481ad0228c15e457a0a54b42ca5bd487ff166b90af22bd052a5a1650152e5bd303cc228a80bd166d61334086e2dc7a2458b79acce11a8f04016dcaa1ae10d7286ba46bb21a900d4c0d4f035481b681bdc06ac06b3836ec1bd406c92dd296edc135489ab6dd6db968200a16e1178e27a842ea0269db75a04144a5682318a6dc2638098c0450424c012640a888b6a43230a5f8200a16e1b7348bc713d421750134e8429020a223180888536e080289aa44d5a10a44908105208028ffe047f211f9118c23410829040142dc23ff8b6a85b6f0249235dd0d4806b806c7023f908fcdb7445e389ea10ba809a74214810511054046503d82289c9b6c0abe42b12155139ec1005135489ab4214820fc20a43ff8126e284945e38e7f90d228d26464d0327c0d140662084d269740f60db56435ca1ae91aec86a606a781aa40d620d670364890644d5c11f909409d521a8e8d4e43520353c0d700de706bd011f9092484a0160d0b6a87ff01dc5a19e8a2b0595013e2a0a43ff81d7ed9c40e610ffe2d57b67101ff60e57075f01e240f9207d807f303fd8b65a07716867a28ac09f054216cd722cad2a5d6b59133404f804370efc90af22bd042be0952db5e05b1b46a3a35390d480d4f035c035e84f0e124a080285b86d85166fd11fc847e42c9035dd08cc06a4020a23638085209aa44d3a2f1c0ba89ea20d7086b9435d235d90d4806a606a781aa41aee0e17035881b641ace0dbb036481249126e0c7a452f01511b5e68bc702c9282b84d5226ad4832a81a0b70891605a38119011fc86b8435ca1ae90d4806a606a781ba80de20dda0382036ec1bd40b6a42d8219180a888afe02931425d0b108bae18750ffe03cc228a8b59886b8435d21a901a9e0dea2d5b40fe856516af4212659bf447f235dd08c80466035201ac00d645ab62cc5a114513dc112a1a8e8d4e43520353c1bce0e1a2d59a15e457a0d0d64a970ffe202c81fa1a1ae1f8a1ffc0e5f0399039b80e70073c039f039fd0e8007102d4a211c8b51eda20427c84c51b35c86f8437d23038181e0d4f06ab099241af406aa1779d9bf8398b4e79145604f92309d42182391688109f259ae457b969e90d708d76435201aa41a8e0dee03648bbcd30ac16e10924907513af817314b3e05e20c1304016d378bbcc11fc847e6cdfa11981aee84144352010a60954351d0d4a8d4e435421aa90d4806a606a781aa41aac06b006c701b300da806d8036e036fc0dd80de706ff81bc81c3e0d7a06cb038681b4e0dd7037d16921122c0b47023202da911fc85b0432202bf80c12c632a12f0aca0249368b1086c088f0b9481511b46e0c7a50ce2293d186e08ce04bb823ed0a0a846e09f905b8463d216b0b45e0c8e4304a17e009c9010a0b7085fe13c459bb82dc223f908fc89ab4467024fc0a888a4f463d212e80b9885fe44230e674515167dcb316d9f3429f013d813de59d8473521cd1168e59fc2d052351d1a9c86a406a78379c1af405b642d60492839d2f7bc91d85a0242160abcc0b244c6f98dd59bf63fb8164898de0e765f443050835c21ae90d480d4f083aa72082bc8af410e74bdef99d5598b4279014f813de07346cec22d1c18f48e17470d21c390d480d4f06ab01ae01bce0d4e035f166fd0b6c8492421602d5c0e748e7642c90f7bd83042db91bce86f446f521a900d4c0d4f06a3835dc0d620d7f035d166fd0858073a5ef796714092485925ea704649f6b04fa057dd9ae9fe08e412cd742c9aa10c84d0200c20ec22843ffc7208393e0c0c0601960108fe4497850545b54429c5b5536da7d342cb8c1e43ff81ffe0ff747f7a2bec73f416e11ffc0fff2cc5a2e3c0b9005c905ef031dc0c780729072b03ae80ebc0f0f07c703eb80fe00ff747f7a39f9192e04a90851237fd0d480d472cc703cbd98a00770484990709df901dc1ad041f861ffe596b454393070b2f407fa075b81e180f8a0fab07ef039edb1f0c245525b21290094d4f021ffc04a90254135ad1cbe0732073701ce00e780e7f43a001c400e748b2b0515d3a8ab1f16248b1f0d8982c6f363a4192e59562cafa3bdc0f7c52000f23595b2caca3a98b2a61ce60e8c59531ccd520028d1a3a3eca9c1e100fa852001e5758f94200a16e1b12a854502a4015240e3c075103be03de81f4e0faf07db83c990f9cd90e42161646cb23a8b2e023d01f45145405e826db02a5c7d101a5c0d44131b931e830e647cfb31bc89f00f3a43d621494b24a84460ea321a900dcc057642d8af5b8249235dd0d7c86a406ab0377c1bce070e9d1950bb09a550c0849b9572111fe8b2e03e8a28a80bd013c6054b865f80ac0b0e66c7e048a847fb42a8b1eed571449b82cb80fa28a2a02f404f18152e3e880cbf063d061cca13902452aa3d1176044105551977ac75d8f2a9c7d8c487ff963a0b1d658f229c78edeac4c16379b1d25111464b931401e4d62560ee8cc500ec958e108030401423916311b13058de464b96375082408262900071887ff58bfac62a15140e3c075103be03de81f4e0faf079321f39b18407ac428904325a1748b2e03e8a2a5c0bd013c6187326970353c98f489f15895a4870fff03c355eb87ff16260b17c078aabbf040142dc362550a8a054802a481c780ea2077c07bd03e9c1f5e0fb7079321f39b13685250864b42e9118e044605970229d274687d14359216c4145405e80352136d87d1006e60d44015d87cfc3ce909e80a2a85bd05b842e502e5a900d56bc0efc52001e4f040142dc23ff81ffe099a2be4a1514172e071e071f81d441d4c077c07bd01ef81f4e07d407d5a3ebc0fb28fb703ee0206c082005c6039ca325caf9857cd443701f39b0748bc72c2fa3da9b0cc8526045321ac90d6886a403548385c0dbc540a114c86b24352035dc0d8004924237194983d62289cb07c0f6a48381613d114c86b2435a21a900d520d77070b81b7809248a4e2a0508a64359235990d4806a606bb8385c1bf40492685d22cb80fa28a9726db05ed81f3ed57818f50937286126aa4165c1f46afa48b2e059781f45152e581803d62289c185c1070060ba305920420bea05fb026a9135684c004af041a10d480e172c0e03ce9139404e40453a31e90d6886454beb05211e3606358a78e9472b01e1070060b240841354906903628385c25ac1332afd00c17460b24084135489ab4262812e0829257f9293fa41a108dc052c0352069b41b5606fe13108efec0a1c978d46810526046395fb40a888dba46dda1a981a9e0daa035d01411142c11f2142e0509023e214116b961ae6159407004380a1c091c0c86a606a781aa41aac06b1036401b781ad409aa44d5a229d0970044a448b0149827b28a170a895571285d149fc09249095182f563f1dad0511051b1508476b410051ffc0fff2bd22104810ee0711471301c580e380e3e03930393d0e54072c472f10125192e06b246b3a35a90d480d4f06ab037b80d900e06098a0305d0e42d7a74288828d8a6361c528216d6820437071487ff02b28acb8566c6b7c0397c0e6007320733039b81cde0738039e039e80e7c0e7f43a001d040e20073a6b7d95bf1ae342ef32bb0a2f1c0bd413145822837b91bde86f868db01a900d4c0d4f035901ae00db806fc06ff835bc0dc40dce0379035e81b940e1a231b212490ac818ec6bb5152c016d6917a424d13d102a255d9111bc0ab608482180016ac2bae08028471421516adaba795d691bfe870143520353c1bdc985a182e8c166baaa1a900db9494a1bdc41af2085a363d0d4c0dfa4b3f05b845c315c7d0d480dee037f0385cae8c51b6ae650401438021c051c0c86a606a7835580d6c06ba0364035a8135489ab425e025dc08288429023f211f1324e5b4615940c17460b2f87036acc10b496b01811165c0d8f4364219100c8a06a606a782dad0de00dbb291705a682dc236381bfe09ab42eb0c1782dc2351d0d4a8d4e435521a900d4c0d4f06ab01b701bce06fc06ff837f81c3406fa098a101f087800c17460b24b584b3e8b860302219100c8a0b6b42a221268ca5d5a08398c1444146c531b0e6305b847ff159ed172c060c060f818400c24063a063b0396c0ec20ec6078b83e5c1f6c0fea03fe02e1c0b8a063903ff359f9ad020fc76b4103b99146c086e059703f6d152e568745e3841a415940d4706b7035dc0d940dab036d0371c0dcc0dee037f01590ad808a2707bba1ec9ad0c846504bb01415238e36aa0802cdb61f4405ed80fd490701caba447c36aa0d6646b3a1a981a9e06ac06bf81b101b3406e00378037e80d7406c82b4795a180828d6a4024922d5cbc3c1005122c569245a7059f90aa40aee43028180809b00a5f24080151123920526023e225fc0852269e16d697d10497847c8200210050818082a040ba2aac2c568b4e50c70acaa3f5040146a3836ac2bc4105208e552a615940a3705ed5247ab0103b99a9523f1ea486d5af03ef01c801df60f7e075383f181f36075407df03dfc0efc3bf22b1f8ed787ff81fe40ff40e4e075b03adc0f0a078603e201f141f5407ee07ef039ed77e4563f1dbd0fff0807b4cdc1c2e8e1a43520353c0d640d4e2b2783adc0f0c39571cf70ffe064b83fec1cae0ebe075f81e240f1407c903e501f601fcc0fe7073faefc80ee28a2ba829040147ff02c7cabded5fb6b192209c1c5c078a478d03999192f57f21ffc562703ff01cb01d7e07ca03ec83f9c1cfebbf205938771864b958691c7e0ea603df01f500fb8073943e735870164c3b5a146c086eab755609448f812400e228e5e2024a1ac90d688d6a435201aa41aac0dee070b837ac1c0c131436ad46146afe218e818ec0ec62b0102c9c773428d810dc50c20d98841e89abe124aab5f56d61ffe07fa072783adc0f0c07c507d583f781cf6bbf2076f22c9a0cdc3ffcab8a55ea29c7934843cb5577d192e55e2471f83a980f7c07d42aee0739a9000399d0e31571e1ffc07fe03ecd0d4aae3a15140e3c075103be03de81f4e0faf07db81f701e4ccc50076b342ec0f9cd0c046f3a1a901aee049268555571a90001e6aadcc10051ffc0fff0413838b80f0c878a478d03999192e55af0efd5571aa5b52000747953c0164e3b2a1efe0fbe03aa01df877e40b271daf55a6451d03a781dec0f862ad4148003c854918785f4fa6ab388752077d03dec1f4c559d692314fa5145c1ed2a4001e4a0800d58a4205011500e88074e03ac1562d77e407424595828aca48c3a0f421605a95145c1d32a4003a3a080285b86a8f212a812b4095b0257038ac0e8c0ef7078381e100f10078c040f81710171c0592aaef06006001552203ba331400ec8d52e4216556f849b8245a908c1888145405e82ab50bb1477fd54d0aac48de746f521a901a9e0e1706fbd5569f4404f1898dccc6f0775b55551aee86be4352035581bec070e02f7190285651552d0bdc8df6435201b841b8e06e6070b82ad8828c2b28182c8600063d21c311c3686a6035481de10dac06e206e7038381b960a2f055b018840ac84b8f050f2124911de4fc4a4eb0dff435201b841c2e0ab60827be1d8838552ca85d10c98311028a80bd0552302f703059aa482b891dff060020fb10201bef551f451b021b92a9552a43b24100111fed4fc4204021e8087c04880389038dc0e4a0728072d153f513343c5d4595828acaa168a2e1c6d3f681caa14d200e44857a0453210b059a40c1645fb06b9d154c39fe48420572a9000e2faa54148001e5c0ee7079503cac0f220e8f2a76a2c7ca9e00b26a2231bc10e062289c78f552a908e454ad2a7221444145e1c0c447b93a28c90d534187fed4d44849a21981a8e86a546a721a900d4c0d4f06ff81b881b9c0dca070d1057936f9530520d40b2e9a5954c0136f841c0a9828b2e2a61934b027760c166127a460d0d480e1725ab06f8504ea11fa85d1b968849a351d0d4a8d4e435201a981a9e06dc06f381bf01bfe06f206bd042c99a6889160c86a16c1149c420a56ca2c020849ce7aa888a28ae98dc2668a930874503bd03c18a48c398529dd95268a93239541caf2e020a8b8305aa6908a2e1ddf05922a47952191d3e0f870db201da5a70a8511a84b0b3603ad01fc44a9abe314288828d8145c52f60edd08ff462db51910b380b3b03ac83f7c0fe83c5a5df9028aca48c0fca42bd15198a77654722a38a2fd872ba305a0859498a6c6a3a7d42aa015c11a0c8d07464d0193819ee06921cff256e85e3949c498a550e077e4545e4288828b8a71c3b3e72a85348a84554440b52a16e13910886706a3a1a951a9c86a403530353c1b1c06fc0363038684b3e92d605c30175809a8bd37426622458a87b4f920de286f2435201a980db8525243529c888249214b02d4a886b0433bd4d8200a22b8115e0ebb2a1383a19146c086e0838011f10d708d76435201aa41bdc06c9098a41298239028ae9a2ce550a69052821f68d3e7aa0fb4e503f0c3ffca8345414475bb4eb43aa43ff81ffe07114727a1cb1a71c1c861ffc0fff2a0134eb41fdc07f843c301f141f560fde073db500ca80a8afa28ec07e6a9a2a2a1e122c2f1e9425066d1ffc53f645438403d192e0e1747fb039fd0d48522512a5906887ff14fcc0fb34efa0f9c0f7f07df14fb94a961cea0efc073a425494918a790395429a40229959a43808a77305b85c040e579182cd3af04532722110ce0d474352a1aa90d4806a606ab01b600db806fc0379037f80df4259f496b02e180c08bd374322824582f681512145c3dae0d228d26464d0327c1a6e0d3f107b121a82492847837c439fd0952254ba487411961e01c888e44221ac10ce0d474352b0f000d4806a6037e01bca16443869700c9fe61ffc53a807fb039fd09534e5ea71c07300733039bc0e720e7a039f01d04a73cab1ca73b4c501ccf04f929cbb19d97dc4842c0cd60736a9c2b47615e8531415e4c3ff81ffe0ff747f7b4e3873f43ffe995c12a415f74e160d4806a94f1709ab691389aa87ff83fb915f61cfa16de8c5b47ff03ffca68a8b7e05ef017c00e540ebb03c403e3c1f5e07f107fb21ff01fdc873e427d0325ca68c8b2b292303f39a6d68a2e0f73395429a4114b488f0491345e38e57970100c164453216e13910886706a3a1a951a9cc3c0035201a981a9e3af646c701bf00de40e1a046b8967d25ac05d607a7a135108983d374260024ddea641ac97f7c5c4a98a03cba1ffc0fff2992a2a18201e8e17470d21a901a9e06b206a714ccd1f568c970fb30ffe07ff81ff9192e1fea1ffe532a464b8393c1d6e0786073dae55c98a01e5a1ffc072c075f81e28a1a039fe1ffc0fff298d81ff80fb20ff703fc239fda19e84f8a4870fff297d931401e560791074783cbc1e4c13ed03cb21e680ee80799059314c2ca50afde67dc49cbe4326232790ca48c9a064f8329879b48d37069f81a5078b639fe031432b98314c13e4165652de451703da816de8c5b47ff83d9ca50c860c060d0306c183c072e03b101e301fd60ffa03fca1d01a48c07e942bd14b7d10b6396245e3bc529df5400687ff94b3d09220a3e051f838e81d3e0ef703df01f150f900f9a0737afef10858679e1ffe52c40398039980e720e7a073da39f80e8007412942bf98a96123ede94354ad1178e52b5295ea1e3294254aed0ec54a12a572860ca509398548512ec597f7c37fe0e5d4a1208028fff294fa1044082404900727a39581cbc40495fcc21ac91ace8d6a421601a901a9e0d5606f701b201c0d04a61ffe529743ad01e101fbc87f203fb0f8c52a6d4a1ca5288762a50d040142dc34a3112b4095b03c60fb890858954a0b70c2455caf22f987766fe620c183ee25e258fb897d1072fa36e086dc4d253f7a8565012491aee86a4035801ac81b1c08a744d5a272822550a9d16dc9b56424c9d4c9669037b91bde86f8582281a900d4c0d4f03590379c0df80dff0379035e8952a229e397c885f042d81931193c8652464d0327c194c0cb6065d033dc1a6e0662069f81a51d9c416e11b1c06fc04d5b042d0bac06f846a7838684b3e84e4259d51eb18ad39852038101f1cabc3ff81ff60e57039603af81d7e078903c501f240f9407d807f303f9c1fec0e7f686a2266877e40771691222c7e916c12682a2428ac94aebee24e5f21949789b2b6212ee097643170ffea2570ffe03f1228ac1656521802db2379d1bd686a403548351c0d68e55e169c3ee24216072f92b94855c95b10ffe5bd305b868eb21728172c060c072d81d841e2e0f9707db03fa80ff80741640701fa9a3fc079a6628142266e9d43081dcc8b2728ec0fc7883421a901a8e06da06e381b980dfc05640838022991acc86a60812040841bf4577a0e1087094385238590d4806a606a781aa41a8e06da06e381b980dfc0dfa06dd81c040d921c8802b215de8515946ddf7143ff8a3420e5f0399039981cdc0738039c81cf00e7c0e7f43a001c40a346d1b602db26e5416ae04a0073b21ce90b2451bb5779811f950928bc736bb0731451581ce97ef2bc4b56e10de746f5237ad0d480d4f03548351c1bdc06c8038104c50182ec10b42160bbcc0e62873a451582cadfbcc399d98a143461594513002db2379d0de88dea46f5a1bd90d4806a606a781aa41aac0d4703708371c0dcc0e17035881b200d680dbe28ae945ac0ac8517342391433d98a00a2b03ba038bc0f320f2e074701e401dce0792240701e511e4e8b2b1fcc210b0397cbc4e5093040142dc345b1103e0b8e055b12e3e88846cc6888c10050b70854502a4015240e3c075103be03de81f4e0faf07db92e3ca1b43e7e080285b86861145050a8a054802a481c780ea2077c07bd03e9c1f5e0fb7076b32e3c145650d507cfa1511a28408a751fb81f3913568b2b05e3ab7082164b4d8200a16e172ae84aa04ad0256c1c560744077b03be81e0e078803c601d91134e8a2b02164b3587ff02d5ca252078a03ecd0ce82160fb883f1543bca20651100dcd1444598a00a2b03ca238bc0f320f2e074701e401dce0792079502c9ca226107c0bc922f1c56e03c9e08583ee21e4f4dd31d9504aa077b03be81e0e0788077fa1dd198a00a2a03b2343050858416b0efd040142dc34308a1e084aa04ad0256c1c560744077b03be81e0e078803c601d9114560b2712a9210b259a46e55debc15140e3c075103be03de81f4e0faf07db83e7da1b4d0c2076b228ac164e50dc083e05e49178e2b700f9d042c1f7107ce8793228a80f9c857a02c94ce2908e8c7a87ff01e61a19e501e9ba7395707ff50c38250816b018f48ffe070d241f11a9e2ed506a701dc539104c500f31086e0d59167f82db217a0a1784fb61f3f0b5797af0916a1591333685921ae99f1e0d4f06dd837a88c302dba2d1e88fe46f5a12580d5206b4114f07ce6854a28bc7b5542591bce86f446f5a1bd90d4806a60354835581c2e0dfa035a01c081b7c484f063d2a9110c8abd5608c82c3e16dc8b47024c81f45152e1d4643520385c80b20f9f42c8015e8154c4bd60b708ffe280f21830183e06100309018e818ec0e5b072f01d841d8c0f1707cb83ed81fd407fc05c3817140ffc874166b4a325ca08250526836a6cc484b46cc40b6c8a2a20a79415121268d4746a721a901a9e06b0035901b701bec0dff0384035e818ae049242f710e7109420c1742a22272c229441e8358a59fe159450480d9892ce516dc86a402d32351c0de09093238f1b3105b721264a0841b9b6638109385178f77858f82cb81fb68a970515017a061cccdb60d2e05ed831e83e88263721fa989f04c6f03d923d190a34052528122231c0a0886d446d521a900d4c0d4706b31b2ba653822990d649787435202d5ccbfc10051ffc4ff1443b821fc123e04900388a38980e2c071c071f01c980e54072c43970103880928c97234221ac90d688bc7035201aa40dc206e6070b837ac0e428a2a27fc22c7c165c0724454b936d82f6cf8f60b6c8c7a42c902d587d1013c60d440e4687ff13fa9201e8c97075f839fd5dd441f29fc44fdf474f8245c1cde8a2a20a786d54db841d681cf49b314a9b0ffe27838397c0e600732073701ce00e78073e073fa1d000e204d69639da2f1c9f668b2e27dbb3ee10b240a2a1f44084e48fee4fc4024933ee5822c1190168e0b6e46f3a1bd10d4806a60375035fc15fc3e2c36a1414f8c6f05929e150e7642bd4ceb85650ffe5afc439dd152e0590278533c5c14544db627ae0c1149f124f9c073b215e860a0864c464f2194919340c9f0653034dc1a7e069464331a5c1f440c39931e84c6e4415113e01cd6851a27c7811f947b64f199ed106b8435d21a901a9e0e1706f540598c1e269707d1030e64c7a0aa3d98dc882a227c015481cd6851a029293d759ee84f6f46f721a900d9806dc06fb4f4886ffa38190d480d5627b42097a7b222d5831b0cf68435201b301bed3d1608028d47020a2237839b504190d4806cc036e037d80a88cf449e8b4e940e6d042c02b0215890aa4057a073b2697061cc98f42798b13e011ee0e6b429293cdd0d4806cc036e037d81bfe054467a2045e89e8631ea14b41cda0b708aca03862386d0d4c06a906e70365c1b9605640b2422ff9ffb42b281b8e06e6070b8159032022bba08029a5c1873263d0105444f80735a14689e3688c7279021a901a8e0e17020a30165109cbbd208028d5f035c010e1109c23ee8c6e8d7743520379e153c2cbc0a381234539c8c3945dacb06306f722db90d4806b826b3b190e323c1cd109e80a2a65574e1a26b4b39809cf44e82639db3a289d8a2122458f82cb89dd80a2a21a49053c3ea28492483801a900d788d7a437e01a981a9e06f2037c06434907410050b708916088f882749a588a7b0517811e011ec19274359235991ad486a40353035581a8e0d5a06bb81b140dc206f1070b81ab01bf40e06254a84e8d218eaa445afd018040b98855a04cb01750174e042048134ea0276122cb8de5c16e19d428916052701118114e86b246b321ad11ad486a4035301aa41aac0dee070b838781afe0d9a036f038184112060a42e90173118f485de275284db4906429dc424491c90a658c8ea0a89b96828d06f050a4a17c8083802cb8219288c7022308274274685b1241d04014249333a41aee84144352023780d64695a159405a68cd30aca045321ac90d480dc703730418d0ac8ffee1ffc0e57075f01e240f9207d807f303fda73c42cbc0a39358a1ffc0aca0515017a00b244ad809e3084e4351007e8488f822990d6486a406e381b981c2e405942b202cb81fb48a9702b021548b56c3ff81594042c04330424d1a8e86a546a721a900d4c0d4f06bf01b701bce06fc06ff81b881b9c06f206bd037281c340564271303fec1cae0ebe03c481f240fb00fe607fb028a80bd00592256c04f1835104c6e43f4331bc80b287a14597011e811ee0fda631ba2a5c149c044602b021511126c855202d8842410c8a2bae20ae10b2451513885122d34d20924990d42d8229380c8c0544447b9c0c8200a16e11ffc04540457022bc08b0071203a283a780ea40759075d83afd0ec4081e048d1149189ea8bc7058f82cb8165e44f403aa23ab91d568a970515136d87d101a5c0c7a0c399353caa8f627c131bc0aa40e9743a4a14680a4a4de9435201b501c0e050445d3061c856501b141b5606da06e381b981bdc070602b2104190b708b56057722ff80c0405cc44cb818840ba80ba6050f0297dae9c3ff81d8e077143b701da41dac0ee603b501dc80ed00742076f83b6c0e280e860398a389c192e4d69457d91ced178e4d784216136240b244d9d0515136d26b842dbd98da316e278c491303b63369c0924bff325c1035dd0d484bb8453d829d85fceb51616ae040166d0a1a907c3a842850c70d5f035912014972e10e624688dee437c21a901a9e06b0035901b701af4049266c5a14440a240ece4767a14b00a88852587394d706018aec6848b028a80b244d704223135f19afc13c6248981db17fe6114a0c54271708a5062209e31244c970c1db220d412340515135c9122c05929adf0592182290c9a1a50ecb9f4404f1835103fdf0ed904a802548731876bb359439d45a3c358a11fa1ffc254b26af07e28d98841e836dc9bc516dd0c97077d935681f8f134a321e0b2f039003f181f360fc705151104d9a6490934433011e81a8e86a546a721a900d4c0d4f0359035f81bbe0de7037e037fc0dc40dce0379035e81b940e1a082b842b50b624d34448b12a54321a8a4e126d04924250aed5a1a4934b8864c15110a14281e413a10e102dc241c020d086a403788c874241c85b04322018290ba44dba1ffc0fff07f701fe10ff207fa07270393c1d6c0eb703c281f100f8a0faa07d581fb81fbc0e7b476f2253c99e485410807a385d1c34870e43520353c1aac06b2035c035380d7c109312c501f991f7e85e8267c22c7c0af49e1611fc847e518e03ffc0924846e0f710fff266f215e415f40fbf43f3217a0145405924f090d4746a721a901a9e06dc06bd0f3a82a2417a13c241a900d6406b84779424545e390830999a842c21a493341124c4cd22630a1468282e8f6e1ffe0b1f999f414f372d0fbf5f44213987ff83efd1ffe4c97458f884f10a344cab448b0231c0a4c3e8809e3131b998de1b55079fa1511088c4c60665b2424d21ee7b86114e93a34359235990b0a06a4035301b441c2e0daa0a80a4b187ff932a05d8a1f9a372c8aca0849a21a810cc0d474352a35390d4806a606a781b881b9c0d7a06e5012490ac931fa1ffe0aca263e1053c372c90934435021981a8e86a546a721a900d4c0d4f0371037381af40dca02c9012490ac8213c49e31244c0fccca9e4250aae887ff82458124c4c6142c90fa20278c4c6e663783cfd088c212c4ea38d47827a31b48d4f3152867ba33ed19340651034881a781a743c5b1946218a532880c2b4ca90fff83db0aca04638111898ac08a64849a351d0d480d7e06efcc518565035990d4c0d7f03780169049b43ff81ffe0472028a13065150e0542261a03fb80ff087f903fd039381d6c078503c301f100f8a0faa07d581fb81fbc0e7b661a90915178e4c1d1f7f0fff96cf0ffe02548397c0e640e660737039bc0e700739039e039e80e7c0e7e073fa1d000e820710261021ce908632c468e768bc7039d210c6407c3ffc0e2284a91c9f4c0f443b838980e2c071c071f01c980e54072e257907218200223fd1ffc0fff25b82203c08100409021e021e8087c090f024401c410e240e2b071b81c780e4a0e4e439401ca41cae8e5a072d813e8192e0afb236a22f1c97de84310e414bd6439022cac97a68a4e2359300c415944b9e0249235dd0d788d7b435f21a900d4c06a906ab037d81bfe0dce06e581c380ac8ffde8fee124a971c8b1f25e911ab439052f010c540596039029ce41c8ec031054b81c899226857a067ba19f11934064e068301a048d751b06278c0720648981c89973c3ff325c10ff40159406cc06fb037fc97482fec024921af11af686a60354837381b2e0dcb026c0159035a805ee463d217f9ffd418080c14845244e3011184212124a16ae4b95435201ac8114cc80520d6ab3802e52b7da0802a86342060b3f45138852c1c6d0b570aed4b7f039022cac8d5a93c6248981c89901c3ff325c1101657fa0379e0e1c8d56035f3d0a891a21c811bdc86f8459301a901a9e0de7070d016d980b20b4e039131b0520ff244e1ffe4b6107f701fe41d6c078503e203ea80fdd2d8a0af20afa07dfa1f9908632bfe84bf06ce96ac8b3603ac03c181f0c0fa603f883fac96ae84311f7d41b21f7d4b4c42a281d440ef80f7a07d383ebc1f6e425f20d907cea5a1228e80e9c077a07bd83e1c1f1e07cc212f906c87bfd2cc909540744077b03be81e0e078803c61097e59ac2b281bbe0de702d30b6e8593903bc80d61dfa1ffc4b1c422a01d141d3c075203ac83aec0ebc0ebf43b103b180e608c97057d813e88e768bc705938fa2084303ee10ea94b0e072f81cc81cdc0738039e01cf80e80425f22f71203c39d415e457a0caff0e750ffe257f215e44a96abc615e822bec08620ffb075f01e240f9207d807fb4aff826c09cf8593452c87ff12bc5192e0ffb075f01e240f9207d807f303fd81ffc07e24218c190a52a83bec164e4ad46571a18300ec20f9707db03fa80ff918b616de8c5b507b4550875381f781f36421847bf03ff80fc487e007e312b55178efa221ffc0ffb07fb3e88827d4ac087ff12aed178e4acd427d03fec1d7d2b261ffc4abf1e2912b140f9207d807f303fda15452b011f2e0fb607f501ff215441f8639dc3ff81d740ebe43b0c73ba52ba13e81d4e0f9b07e30100595100f7e03ef01f801f8e07e1254d2103094ac840062c992a281eb48f6b428b12a9095241e9214ae04c9254f21a901b360e1756e506dc02a2214940a4d06060802ca56441501051835a409e09248446024cbaf784f38bd8811dc84180268a19a5193406607d33045c22ae88ee8200210080fbc0f7e03f00100194e6898604239164c08ec8cba465fa3268194c069e069d8f16c65188629461f4125a5381164c94dd29b609e8353594b1455d2ab340ef046b90a3508ec8538065d232ed197c8cbf464d019380ca20ca6034f0199819ae0d3b090d2267d0c528c2712df04f46be90ffe0fc5421708010ffe02189290513dc09eb027d03fec1d7c078903e481f601fcc0ff603d0a1ea1164c41b017b10abcc5ed111c608008b6f47ff1280512ac0957025603a1c0ef20782078703c3c0f128f16078b810180b7c473b45e38267d0cd28cd74336232680ca20ca6032c819800ce20699034f032f81a74067e1df382c9811fe8ffe04773244c3bb20efe4245211381dde8926045b03bb96518c09a490a014940a2c0c3b05fd128100a8886dc43520385c1c3cab9a0a500a5704ed0776820022dbd9004c9d542a302a380ea007bc03e901f581f5c07da07db01010101c0b7705bd91c39178e0b2602b0233dd0cf88cfb433f232680c9c0651065301980199e069e0333032f81a74066c1df3823b9812e84d91e2d818a5930489fb12df0b6f462db27190c180c1a060d830780c680c6a063581d801ff4473b45e382c9a00342dbd18b6c92745ef02f7c0be005f102f9018d818dc075c03fe016e80b780c5f031911ced178e0400447fa3ffc164c4478248983f390c444035426c9257d15564973465d232ed197c8cbf464d019380ca20ca60326019640cc00ccf033881a040d1c0d36066b834ec102e8a9a24c0a24dc09004982441782b6d167e0b46457f8ffcc909e045245b7211180b328492484a0ddba4a3899f847fa11380914c7b64220812c815b685a1030d018a514cc053804eb81310268410013bb2496c040ba2a687d329909917b08ff43262327985420c9a064f81a681a6e066224432ef9c0914a1360c3508ff42b022a5c1534493a0eec92514551e864c464da32791934064e064f819940cd2066803310ef9c091488ee445b0fea112de04c444f384d1846b8556990dc88eb45378251c82208c9a065b019a490de118a08008cba464d019301a1c081742bf0108411ae3254643722d38126e286358648c1d40d48049246edbfd48200223fd921a88aa045581218121c0eba03b08201c8e768bc70593023ad19748cbf464d032980d3c0d3b9225057a663d12141fdcaf16c155441250c5348f845e38f8d10d228d26434a23268193e0ca6065d019880ca40b26047fa776491f4848204830251dfccc4294209d17fe11fe8c5b6424a12240904048403188319c164c4883245722a6a475c13d1906c1001917a8c9a032601980199e0cfe034892338551e8cfb433f21944194c0cbe069d019b04e4c48d304772106009a2bf11429c2557829c829bc0c5084d0461f84c4855302aa8158e106044b38f9e41ffe3f115f96a19a919ae864e032881a381a740b464615c8868200232e80cd20cf7069b81581916404d1420c0db810b1823ae14de0538023b21630314410011ffe081743262326d193c8652464d01938193e0ca60657832e819ee0680068d834dc0d200662067f81a508ff00ac702d512245152e054c0acb22aa882d42dbd1ffe0560590902aa8110e1060644322e6c18560b4615b70c4f4314a1631f17c1001080408d705559217d152e054c2434121b919340cb6065d019a41a6e155a4475a14e414de04624314a27ec268c3ffc1a1c0d17068f815f80b542c6e0af425f40e672416919ee8c3f064d034381a2e84d616de98f44c9b864c019ee8cfb464d01944197c155a429c829bc0c5284d04268a2e7e2c1c379d1bd686a40354835dc0d68f42a11fe8c5b6407a2cdc0b380b3a059d81fc01fd409060242818c018cc0b261ef321364906443cc192a23f2919340cba1f7a3f55820022dbd08040a9a21e603f297eaa8cba465da32f9197eaf62064d019380ca20ca603d3219300d220681066b833ec1a7606021547a154815541d0442e12110012ce0adb4268a2e6e2ea4293918f42c99f70c2d5c0b6c8de746f5a447d0d4806a9167ea1ad24024ff44200c10053948447e1ffc0ffb03ff03af80f9207d807f303fd81fee47f18fe1057a41e50d77435f21a901aac0de703874059858fbee2a3c722c98836004005fe411f051336476d464d032e80cca0cf7034011f28629c857a23eea10947f4a556a080088ff45b7a205d193c8652464f832980cc40cff034a0ef9c158e0476447722358823e31fc23b9101d820022dbd1534041804b38158111dc85dc20893be7820022dbd8f6a8402054d111e00ac085dc1f3c8fa15202afa660882d9620800c7af44238109478563c2d7da1040045b7a3ff8102e864c464da32790ca08c9a03270327c0ca20cba0334819a00d18066203448134577ce09e7023b223b93bb2412820ab813110afc07e845db8177016348b4e8e9b4746459311db519340cba0332819a40d0041b00200223fd16de84d0427a029bc11dc84180aad0205d193c8c9f0331033fc3bb2415702453047c158e092a024a025bd0a9805ce15b7064c0330034381a2e06911df38f8d07f90475802bf02dbd1ffc44780d4401fa18e9a8b4e19268c951551e8967651d040045b7a2a5c8ba48cbe4328833ec0ac08aab055509afc40bc10050b6c8de7488fac1d50d48040c59fb0b2620778f8d0133e8669466ba32680ca2064c0330032f9fcd4100116dec70e236a2255812ae0e2a038b01d140e6484a9077da28a88e568b1f0593471aa38db1ca08e303b1e87d843ff059703ba91dfc8780427a015e8154c05e8054b8267932102afa8e3244d21d8f0472021890ab41dfc857a02f40267d0cd88ca60553019f82b0c100116de8546054702a3c1c760e3e03a801d480f7807d203eb01ce109520f9b4515017a08df446d54595c6ec858f91bb00ed4c3ff059703e790fa097b6467ba33ed19340651034f034e8cbc423fd08e404312156815811f3c8cf7433e233ed0af40c9a0327019440cc00d060340832f877ce33890477212290928092a15af1c0c0ed50400447fb1aa5101e08770487812200e208712039403968095207206360028a88d848b26235e07030713c15e883cc2c7c145446ac0713a10c635bc15e9bd1c2b5d169c0b3f16d705e82356af11c831846b1176287229ef7237fd0d482fec809b3fc60e3343ec038ca13d219ec2dbd18b6c684460d0306c183c06340635031ac0e5c076003b1031780e8084a907e331a39163e3c52051511a400ee4c3ff03f4a63c8d63c11c80863001a8d0a8472028a010c4164c3c52215681fa50af511ea89a41dca8bfe0e5f0398039b80e78073e0388828a88c68073460c610f0087cc467442528253824951965163e073a6334060f17bdc8dff43520385c8cd285b18ccd104f16d70b2e232d07318565039dd152e3def0c1e2fa20278c3dee509c815811bfe85522f9904317ef71b5d05b7216d98ca20731459381ce90863038a08e44614232322d1c0e74849260a78128008fcbdef02164637873ba1ce9152f190a122d18a20802bdef15e8918d9085846374497823ed109c0414441530e6978b8492982285a3c2494136409e91856080285b8456502eac10741546843086525f44232980d290142080284924497812688c3088fb42a230165109c070c470d21a981a9e0d6f108921430238c2458093410825fd7461242c9073a8595873aa3082f7bc39d518100e74b331588221294129c049246bba1af90d480d5606ffc150a3010ccc439d412a00e6284310e7504014254913c889b684540457011601d3c0759075d914910a284528212f915fc1d2ec5ec602822c9e077c2dbd164e459322d99174d8b7445d7465d232ed197e8c9a0327032980d22069e0333034ec78b6328c4314a2e7df70411d90800be884e3f05380c5345268ba108ee445bc2988200316e809a2899f427a01d2587cc05b645a71170919340cba023b2211e10bc10010c980d0e068b8205d0afc084702128b1b8334a335d19340651032601980197d09c60800840222d0116b50cd2beaf19af04d144cfa14e08b4a3e881f4cafa15187eac6e16de8cbf46530f9e51a76775e0800895e0258010600e9288ee42928bd881d34874a428b0295c4dac281e16de853905378ef9d82208660433123268193e0669069b8349809a284d0431422e7d85bc100116de864c0348b52ca2a7115d108b80b270200315747d1040ef21422205d14de5566164e40561e20827d88aba08ee45350ef9d822084fe433021989198c8616025903268193e0ca60332819a46dc08d2603503ee085b7a316d19748cbf464d032980d22069e069d8f16c41ec328c4314a18e10c3c4e6a080088ff602821a451a4c8d27434a23268193e06510653032e80cec066206758194877ce09f62299314cc11dc86240280227fd0964052220588817823a42578593bc2b87ff01a001a5e0bef0add042c114d40ef223c02a987c681586163e452580af40ef873104310ea904004743313d5163e0b2e227a03ab90ea88eab4515017a0152e3e8809e306970427218f402b021589102e8552227c03a5d0a34450a21a5074982dc22b287bdc852506ffa1c010d4806a606e381b981bdc0daa02b201411140e8baf02e622ff8577430b8328488be320944d1371b0b1f226f0754871301c700e4c072a2024a1ac90d688d6a603801a900d520d5607232385c1bd60e06060b31371163e072142bd017a13c2c42382db51341163e44d6428a02c9a209d135189a41d0a89a40a2a89550a2a3819051238190b6f462db125c894e0a2a2209b12a987d843ff2255a2f7c0be005f107e721e813818857a027a02cb80fd885e8054b82a982f6c8cf7433e219f91934064e0653019300d02066c109c815b109a0844266c3440f87fb0768076f83b6e1dc423fd090c090e0753a1d700e84c3ff0755215e814541c0c459701d590bd00a97055316848200223fd16de8472028a1104d086242ad2240a22a81156075c0755223ad0af40cba465f232680ca20691067d8f8d1075c316d88e08636063703f390af405e805530158519ee8cfb464d019440c980660065f0ef9e138c23fd18b6c3fd42448120809080631063381f010af44414426c8f11c8232c3c021f3017a041e43050467ba19f119f6867e464d019380ca20ca6032c8333c1a0c0d0e034881a640cb00681034701a60197c066c13930100116de8ffe07ff82a98886a0b4602bf110810a980a9a02e122fbc102e8887192a2261815b48adf4ab304004200a2dbd1ffc0a97221022cfc16d68b4e0229220d808288421040ba226c11740ae7447722fed14de05da09a104524200a2dbd1ffc0440041b04e6508288bef4210816e40b9cfc46813a3cde1efc0ea703ef01f821dc41da187d80f37427a10ffc0f808f7e6201870783782306042161bcb8597017a00f84b20d2f6f407c0849c037847fa316d87708b3702ce02cec120c048503180319887d20edb4e0622c7c0fbc85e821f5304658780424e86943cfa08e443e1459307de86f3a37ad0d4806a9038141af87ff10ef909b24119421601f79855a0fca42bd0aea97c688bcf0348a3268195e0680069782fbc15ac8ada454d088782bd0aea97c688691434921a511934064e0653033dc0d18065287750d475fe6c30c879f213d00fbc85e8692304005926ba7fa1b8a37fd0e008702470321a900d4c06a906ab0351c1aee0e170358837ac1ad44386423910e8920e0c059421602c7e156d0e5c16dc85b6483830e647f92840145650245976250dcde855014207fc1005163e08a64216109617a1489162155903bc80a0428d44f381e9114b60452441b041d561cc41c10802842c084983b5d86eec059458f90de9122c404d0e5240439e8503b2d09e90b7a86e40b6e42db2ff25122c41d6163f0c36182e8c1661a427031163e0b2e21aea424d10d40d474352b01f0861806a403530379c0df806f2216206434859423fd8232403721a49093d124c434c07dd23eed869c048a4331265f9193e0d2680a105a809dd935b82f40c2a109e8caae122d05de859442fe448b10c180ed8c33c208c83b2d1dae84f402c9017a1998c10b0861e432d21992379d0d480e17096b03b5d0b24d8be080285b6483aa1a900d650c02080285b85e23906bd0bf0430c03520379c1dae85b642bd01910154c0c7a422923869106c0d4f020a21be0084205cc42ec016480800aec65f1a22f3c0d28be71426f0b1f076ba17a1763435390d548d4f06ab038680df5060e0802c070201baf8717bdc06a40229220da0c0d0bd1806e86021ef710b010ecc8ecb458f83b5d13cf0b7a0ed8c2dd217623b5d85340ecb427a10bae16f50b40200c1005858486f446f5a1a980d5206e006ed037e80d680594179390ad876d417a1955c2c7c859a842c208c83b2d1dae84f402bd0caad17960bcf02ae0157909bd05390924840c831f0ed7614d017a1883d098908590b0e858804924c868f1602294245a0c0c2c9e158416d90c88bfae0802c070203b8180016dc85b645ab81149106c049982610b47183aa103036a60452424b0b16a15530aac855886228525429a836341b07f91428c2147303be02842b2816dc85b642d3241d50d48377e11fe864c464f23268193e0cba033127629e2390631e854100111febbe70245223b93914d7f215bc4070203b901f2070503bc7d110a120b7084f404f383ced0f4885f8030082ffdef442dbd84e03be72138a32e9197c8cbf464d01944194c069e066b834ec78b604d05946248500c528bb7824b40f708010b6f43302331919340ca60334834dc0d4004d059462486978b60bb709728629a08c900dc84b2c2184329232980d280b2720283e888593906c612ac10017b2504361e7684f420779093180a035353bb3040160a7210320a0d014011feb5351afa212c0605e1aab09a30ffe07ff83fb81fde07f843fc839381c9e0eb6075b81e140f880faa03f7039ed8426854004a781290094c0ede4249235dd1af486be60c601a901a9e0d56079fa36381bfe0d4e037c01c3814560c17460b2640825ac0f4e44f3108500f2cc2161f7f3bf808013e88102f05e80595c1528e44410b87ff90695122c09262104b083014563b7a1ffe3bf20515079687ff906d01dbcbbf203cb3076082320f3f47dfa41c01ffe0c16601b907a94272864c464f2194919340c9f0653034a81a6e0d3f034a0f8d083d641ec0e428f5e828d41e4858fb230a0ef214980a3441e4458f817a1854c8f6d2fd486b8432201a900de22d7e1ffe0f5e60eca2c7c0bd072160bd084ba1ffe042c04330424d10d41f9206a3a35390d508fbf43520353c0d5206b206c381b500df80dff070d0369c182ec18305f503cfd5e4e403a027a0114908800498024b105501ebc9cd94e6bb00ec337506b083368b267dc531076077be3486f70385e0c1c7374200d066d397c8652465301a50165639fe7d110fff20cd01e5977e40ede45159066d16563ee24216414387ff8fbf8200a3ffc82ec840c20c0210b010cc0a2a076f23efd164cfdee1aeec18c0352418186bba35e90d7c86a406a7835581bfe06f803870305d8218305a159500f61ffe4141449b900dc0fcc8a2a20b083ffc1dbcc14f4dbf0a2a07ff9059c1dbcc14f20b4210b02126c07c07dfa1f990b24057a02f41ae7936fc14e87ff9057c829c8937201b81f9982b284311f7f0fff0216105340fccc159449bc14e87ff83efd164c3fa31f1a2b63828330528507410c59e6c14460a7c1c38c81429dd7614c3242494100580e0407c5861051609f905b85793a2ea81bf6861c46a787058b52a28b83dc42b2809248d7746bd21af90d480d4f06ab01ac00d640dff037c01c38114e8c17460b304302254bfad18f4c07020392385d7f9af7ba1b1c26aa8216305e11cc08e7045bbc0685b7a316d0d22069e02e12309c31c4100111fe88b6022e101785b7a545462dc41c0182e8c16483421a901bdc0e17821906624a8805c2829c8ef9d56aa18a608b8205e350016e20b7089aa44d5ad7dc0bac173215940dc703730385c0ac80c7a43000aeb9f4440fb85b7216d9168e41d60800997e1df3903d408ecbe994e3f0cba465fa3268194c069e069d9978820021a451a4c86945e15a3268193e0ca6046b832e80cc406521f4c8817839d2f7bdf70d01a880c04094441510270182e8c1645f502fd80c043957204b8100111fe8ffe07ff9027c813440b0079da3c9d1d4e0fc603ef01f8009e8403845e7101410d228d26434a2f0ad19340c9f0653032e80cf4068003428198819fe0652057b02b1c102eb53c0235048aa056a3a3975bc1d22815085e81e2903cb81e54f86e814cbde61e550b6f462db00d518340c1b060f018d200343cdd1efcbade0f2104014e521070877da3b9d75bc3baa0f248f9b5d6f079c8229222997f948b560c3802b287c388c17435201ac01b7e06ec06ed81bf008949b53179381264092c0b6e42cca162915fcbbec1bad0d4746a721a901a9e0dff77d70de746f5a1a900d5207027c390aca05ab40478359235a90d480d5607033e1c9cff3ee185650f11c7bdc8dff43520371c0dcc0e17202481591ffe41d141d3c045403a901d641d76076280af0c7a45ab05b69f710754833b233b91934064e0330032ede18c2dbd17940bce0b850492483822d5c3d1ab3f60802887e08a50c7a470ba1a900d60811e159501020b988bc609a90700435301ac5023c1ac00d64811e3224f8d20b7085d6097d35356b2b10701fe608a69f70a1e811e5c84f46a1d0401456510034803a923446f7237bd0df0906a435201a981a9e06b20371037381b942fec02b20124916aeb3a608028aca1ef72f11c1bfe9070435201b841b8e06e602b20bfb009248b571f0ea10a1574435dd1af486a406a7837fc0df012347bdd3f985db50313d1a6e8d3b464d03298197e3bfa5db3bb6e863d2180016ac2bbe080288365fdb1c6118f5060202e621360d6a42b280d648d6646b3a35a90d4806a606a7835581aee0dc70373037b81b340df70703012490ac8044610449648888f822990d648d6743520353c1aee106343770124916ac0b6b42db22d1c2ccc7290453411490d48044632ff06a41bff06b243523e1c9697acfd88338452849b82459907413d1998c3ff81ffe07f8427d0e7b87ff01c4509f41cb20d480d4739110ffe074f8fe603e5432e9197c8cbf464d01944194c0691034f033ec1a763c5b02b0218a50c50854c0667019b1f70419a4564084f409a13be74d643eb98348a34990d288c9a064f832981974066203290ef9c7f0c100216de8c5b5fc2a306818360c6a1db50fe3d178ef08e08008c4f469ba34ed19340ca6032601980197e3e9957f73f79471d03e1c1cde9b70436e21a901a8e3f7a03c8a17a1f70c7220cf3423fd18b6be541f7122cdc0b380b3a059d82418090a0630063301cf17bb4bf6742f403ca972a8fb4616debef41f3783ca97bcc84d91faaa32e9197c8c9a032881a4464a88cfb1f7e22aa80b8489677cf3040047ff0fcf90d22869451c723268194c0669067b81a001a5e0d3703290aa3d102e8ab71fa082fbc4dd42b6e12ce3f19453784d185b7afc411934064c06678345c64a88a9a1f968aa3d1634867e461f832980b84866c04b3bf11820022dbd155405c244b38fc450cd48cd74327019440d020d3a1f8ca14e40c50862942c602e6c11d6882e15b7040045b7a23b908ec882e02c602b6d1736313e4e4cf9ca16de8669067b81a001a6e3de503d3218087df885520555074110b84844002a602b6d173605ce0314a14e0268c2dbd551e8560464da15300c9c05c24346158a820022dbd0804324d45558c9510d188c9a0327032e819ee0d370349055690ac0853902a6085243144f9b87dbafaae16de8c5b5f1185c285b7a2aac11ae154f5e158f0b40a980a9702e1215f8187e13f50b1d398577df08ff45b7af8b87d72155a465d232f95ec40c9a0328832ac0cb20d17067d815810a980a9702e1215f8130c324d42132127844f42dbd14de3be74330232680cd20cf7026821581130c6b5a193406510330032f9f4cc100116debe88040ba2a682a9e8aaa1f4c232680cc00691034f0170978b63e99465fa32981a76fa26606223fe11fe8b6f465d034dc605e1dd9024521989198c8c9f0653034980d4005c25e2d8954090d419315b3cab9431e508ff5f3c8c0bc3bb2048a4330219855ed00c9a0327019a40cd0f9ca19748cbe57b1032680ca20ccf066b813104cfc3298153441e2730af97a080088ff5f2b0e7f90d228d26434a2f0ad19340c9f0653023581974066203290df20245416e172a8395e460b2efbc74fa85f81f1d96a59cff2235de15c100510fc087f0388a1c98081c04524359235a90d480d56037081b981c2e0e061f1f22f1c73fcbe1c1e238f0ad11aeebda56e00e464827aae88e44235390d548d4f06ab038680df4474616de8bcb05e785c286f3ae5486f5414e423b415e841e4f8a2168e0a4e04470233c49b415e84d66ab63467da8824e4541878176e063842682267d18549afa15945f2e1c2e640a08008fff078da1e3913cc05e41cff21a450d248d26434a2f0ad1934064e064f832981974066e03400346c0ce40662066d833fc0ca43be70563823b97bee08175817822e8088436441ef8ae04d0a6410017b24084702110f62d0a6013b21534044215b705e81ccf05b8460ba30590bf0060005ff031e953ca17326c483cfa195e0669034002dbd3ade09e702e1213450ba005ce04b3a121820023f290af436351eda0e9f5102e84d9054d0f71d178e05e81cff23ca90d22b95e464d02fa80d002b5a08008b6f47ff0afe04adc867c467da19380ca20681034c032f815ae8ad6441702fbd11dc8b9b029c8629820022dbd0aa83d9c15fc095b957540cf7467da3ca9193406511caa034180d220cbe0846a15c10ae2854c02110170908ec85d9339d0bc702f40e7f91e5486925caa01938182c8d0705fb05708348a349919340c9f065d0198877ceed4208008fff1e5b0f37508583cda1e99a219c10d61c885caa0351d0d4a8d4e4355230590d4806a606a78355817ec06b2036c01b700df806f206bd038680df41902096b0f54c1fdc0e4e075b01fb81ebc8f4e5cff228ac0bcc0b2b1dda01a497594bc2b479fa19380804046a04238108813cc219a4339014a82764f4dd122c0c7a452f015112f68a90408a50b6f462daf5090be20fce42bd02a980ae484265e4086849e9c223fd18b6859c059d02418649a85e4034621939b0b4f0adcff4124908a484460c86bc58847fa3a381e5c0f2a071783c797a1884d9051582cac73fc8691469321a5178568c9a064f832981974066203290f4447a3404924493320086bba1af90d480d5606ff81c3832043a7d4210b0c98200223fd126e048a5817a71f878daf11de84cbfb0249428ac165639fe4348a34990d28bc2b464d0327c194c0cba0673819e00cc40d3f03290ef9c78b604524200223fd088c04451e7481229605e0f1f440ba10845208b0c902960492847fa3ff8126e093a024e012490a748d7744f521a9079b08dff78a73c801e598f10957f43c491e3d0400447fa28ac0bc80b2b1cff21a450d248d26434a232680c9c0c9f0653032e80cd0067203310336c0ca43be7026b072f808ecbcbb040bac0bc0914893a7861040042108211c5208852813b505b845f30e578797c100111febca3421e021ec1c5e872804030e57917d405e602f20e7f94b04069148c209bf9e4f8f2751d1cbc2e1d2d0f2e5e170f5f8200223fd78960a2b02f30179073fc8b2b0348a34990d288c9a064f832981974066503370198819b606521e240f208429888860221012293914205e6c8825ba193e195a11fe8c5b459b82cec1fbe07f0079521eb90a32395e4b520e7f917d408a74348a110019340680056da2ae856d4316d73fc8c2e0348a349919340c9f069b81a841a7e3c5b0627230f80c7085a078490e2f5df90e278d268c5b87952efc876dc100508880499020a26b385b5c2fd860b42dbd18b68b7f031a3c238329232980d28e7fa73fc90ed397d05161e3f0bea4bd305b84359235a90d480d5678693c3b114d0674467523268193e0cba03313c3182dc21ac91ad497120352035581e368dee070b83818d414ef9c4774261c4ed428b87b341464b52c343978521a220d228d26464d0327c197406621df3847685f70c7e85b7a316d1ffc0fff02e00183018340c1b03070307818d40c6b072d01cb80ec4078c03e603edc1fd60ffa05bb03fed0ff28740464b812a409f40afb1dfb0fc68200223fd11ae08d60245219810cc48c9a064f832e8193cd7f620f85e4a1eec85160f63085e042d08179df881dc977e405e80f33086e325104720515bbe68b52a72211a9c8d4f070d190282f401e65145c3dda63fc23fe080085e803ccaeda8776407b1428c8e55072bc8c1645f50ef450804085f1deb07220b52c35391a9e0e1a1dda06409d7b4eecc77948cba464d019302d4abbc8391104005de1abfb86a72353c1c3419021da387e9847fa3279193e06620b52a72211a9c8d4f070d06408776807a25d7b2ed313914699a40b485ea08585a9676ce3ba31db9a1570397c864c464da32680c9c06761daaa1a300a4209ff4473858e82002100511fe8cba465da32fd1934064e065303dd90c9806600338833b81a760a2e040ba313972a804210533029ac0a700c1644ffa27f917ec08b604af01229126e3b7f0e44010512b1219ac27dd0d4746a721a901a9e0d8e070d0135125ac1902026001ea539b01fa6080088ff4477222d82ab4d0260800864c03300ed4040bc23fd128c094776b1085f022e0ed7119768cbf43270329819dc0d3b04ffa29ac627423fd11dcb02f04a3014e40914ab556fc70665033b034dc096c397d189d08ff4e45023b9116c122a0c98bb40464d029ac1a6edf8e0800881742aa0556911ae0cba4909058e83262327919340c9f0332819b819b6096e42993b345d9801e511e54ecc61ffe07ee03f32e7f92c44e7f8764ebb2b43930ec9039e4eca54b10391a764825881ced0ffe07f3096203f44325c15f63b1f47f5096203f54ec710eb225881d573af91d8b0ec451e0e0fa7136f0fca82dc217200b920be612d4395e9d87a96207cfcc86475fc3b0b52c40eff847fa41e833cc1b7012c403f2c608a0492449301188091488d604a308ea862da83d80c70a653430b1b3a851703dbd7f4464345b5c2dbd18b68ffe07ff8e83c759485f002f8818d818dc072a07fb21ff01fdc873e47e721e81192e0afb027d015e875ba3a340797217a1b124100111fe888602210205d0c988c9b464f232680c9c0c9f065d0341c0cc4048a44a3011d91276049c15cd0400447fa2dbd18b68ffe07ff8e9f50c180c6a063581cb80ec4078c03e603edc1fd60ffa05bb02de818bc0ffb43fca1d010fd287a2464b82bec09f4057a1cb122f1c0bd03a105cf6222180884081743262326d193c8652464d01938193e0ca6065d019b81a6e0662066d81a506fc6848a4533029ac0a700539023b212701eec8a2e1cbe2e55017d40c1645fb094e4135c07a944dda131414ae095e026a262f9af8c205d1534de8e1ffc0fff1d2fa15e40af40e4603f501f990f800fca03cf239d90fd084fa064b8e99874d43a341b123a108200215a00884322a102f040042f40e7f97420b9ec434a2110883bc100111feba4842f40e7f927da3a104348a34990d28b9fd464d0327c194c3a1e065d019880ca40817422081108105c0f376c6f040047ff03ffc471c3a33438e01f110f928f97073723cdd0f808afb064b813e86c6a081742210e8d06c481e421334e7f6080088ff5d0ca266827da39fd5d0f0e88519ee8cfb464d019440c980660065f0205d605e082e6c6f0b6f42b12db0cd6b410011f948f3e5b1a8110840bc23fd18b6ba105883a16701676048506330aea87e544fb5b494100111fe8b6f4455022ac0eb807600755223ad0af40cba465f232680ca20691067d883ad23aa2dbe0800b9ec03d103cdc0f400f3e03cf215e86c6a0817454d0adc116de85e602f20170971381a4616de8c5b5c6422f7c17d40bee02fb0e6591ffc0fff1cea21cb80ec4078c07db83fed0ff2874043f4a325c15f6057a1cb122f1dcaf410011ffc0fff1ccc0e6f10e380e9e077b03de80f888f8e03e4a3e5c1cdc87c0457d8325c6c6a0817425a03d590a32395e566916a59cce22a68736a26bb42f20e6a40e78d91211fe8c5b433e233ed0c9c06510340832f8605e36ac459b82cec56bc3ff81ffe0bc702f20d9110e4c0759078383e9c0fdc8fe655e30325dcaf4100116de88175cbc90ee87ff03ffdcc943ff81ffe39011cc2215e40af40e4603f501f991d560fcf073b23bfc1f3e07e8464b8e57959a495f60800b956040ba1949194c06941cbe396f853589fe85b7ae5e00b8485e472cb0ffe07ff81cb80ec4078c07db83fed0ff28c9772db07401b1a8e7685b7a3ff872ca8bc702f2017091ff68afb72bd39621b1a83f29329c2dbd18b68c1a060db714860ba37fd1c0c86a406ab0351c1ad41c88114d0a9a1b2c394c86ffa1c050d480d4f06a3837b80d901c882b9b08ff45b7a316d72783916459b82cec15ae86804340a32680c9c0691033e017090bc89aee16de8c5b47ff03ffc0c180c1a060d830780e5c076203c603edc1ff40ffb43fca1d016e288c97057d82f1c182e8dff4380a1a901a9e0d4706f701b20391015cd428c81ec50a42045c04ff2106919de865119550b6f462dae43119340691034f017090c7085e4030f232b847fa2dbd19740cf7135da17900b84b7161a4d0ffe0388a2bec3964100111fe8b6f462da3ff81ffe0a3b028f01c701d3c0ef607bd01f111f1c07c947cb03e5c1cdc87c0457d8325c0af43635040ba2a6871a88bc702f20305d0b848dff4380a1a450d480d4f064d0351c1bdc06c8065387220083495cd422e014647ab41589470c067c43270195019bc0d36020d226e91174045c029c25e8847fa2dbd18b6b7c71c5ba28ec0a3c07c607cb01f01137e857a0337294b5193405e602f22c69820022dbd18b6b7df1c4d217c40be4063607e7215e8713c866e466f2337d0ce08c9a032701944194c064c0330032ec1a3c06821ab2081784dfa14d026f4326819eede8e11fe8b6f462dadff51534382e1c46a2cdc167607f41b0622b6d0bccdcf618b6b86c1c37231780fd2857a1c3d0e1d519748cbb465fa32680c9c0ca6066d033781a76214c4535b7e384a3014e414de37e349cdb623847fa23b91174386f464d0198190043ffd28fc2dbd23a8e16611fe8fff0348a349919340c9f0653819b80d000d1b03310336c19fe041a424528531117438390292251d9c23a32681974066e067b834dc0ac0856242bd0e13914d4859a08ec9dd90825a3319194c06a002c6328c847fa19300cc00cda067f094f80914b8391190ad9640cf88ac7032701a042b643ffc0af41dd94563832ed0c9c0cde034081a384298b81315b708ff45b7a3ffc16f405e41b060e01119340660066d033f80d3c048a5c09215e8158e1dd9465da19380ca80cde034081a380834a14c456da22e80a482d1a18b6b6c351c3019f16518864e030f033780c70852442990d7a483d2353c1a9c722216de8cf7069b81581176c2542429c0628820022dbd102e864c464f2194919340c9f0653032d81974066e0695034dc19b60d3f034a0853114d633b0454b8df8c6c1c05c242f20d83190cc2dbd18b68c1a060d8c4e820022dbd18b68a471be781381137e89e602f9026b919b48cdb464d0327c19740c9e6f9104004337233791934064e0326032ec605e205e080088ff45b7a316d6ef2848204830251c6f2437b242f8816e81f9cb77e42bd032680c980817454d0c0bd6e9415b208008b6f5bd122dd80fd2b77e42bd032680c980817454d0c0bd197c8651067d82a9855fc100111feb644040ba1931193c8c9a064f832e81a6e06a11bbf234fc11dc85e604953223820022dbd0b780b7a02dc817906efc8c9a032601a78102e8a9a1817a32f9197e86510653033ec1a7632970ac10cba03328c0bc11dc88b612dd36fb0200223fd18b6b765451d814780f8c0f9603e0215e86c6a0817420c025ac20b48691464d032e80cdcdab616de8c5b47ff8dd250be20636062f83f390af43755464d01a001a36056c456d22a5c5a34100111fe864c03300205d09148a9a020c025180ad888ee57378681847fa2dbd18b6b73b459b82cec0fe80fca5b06215e80bcc0ada42e1264483404100111fe8b6f462da3ffc6e268c1a060d8183818bc07e942bd0dc791934064c03300205d09148a9a020c0251811dc8cbb432701a041a2c068e02b722c185a34100111fe8cba069b831390a7208ee420c3409864f8198990048e18627c100111fe8b6f5b220205d0c988c9e432923268193e0ca6065b032e81a6e0662069f81a50091485c244a30179812d408ee590c8462820022dbd0b780b7a02dc8dafc0f800fca1b56017906d86b6dd040ba2a680830056045db0db8119340660034f0412d65188946069da23b9194c32fe19740d370ce708ee85b7a316d0c988c9e432926a8519340c9f065301878176c0cb6065d019941a6e06a1069f81a500ac0b219031c22a680acc33b0032409ae463f42dbd4642856145db1aa18200223fd18b6857a1b50228ec0a3c05e41b1a88c85102e867c467da10600c9c0651066f032f84dce26fa080088ff467ba33ed19340651032601980197c0817424521060e58c100111fe85e41b1a8d83046428817467ba33ed08300c9a032881980197cd8de08008c5b47ff03ffc0f2c879a079781e610f220f2b15e481e511e540f1b43c803a381e5c0799064b815e86c6a0817422102a686cd885e405538afe04642abf209cca33dd1934069e1946218780c708c7b60990b6f462dad9106cb0365945f502fb80bec2bf242e122f1c1a4c8c17464f837fd1a7e06a4031c2385d0394d829b2b411685632c0be16de8fff1b24817090bcc2bf81190a8e490cf88c27032701a040d1c94761ffe069150ada32680a48947e080088ff45b7a106012d605c24348a349919340c9f065d01988605e08ee44a3048a85b7a194941e48ca602f201798b93c1da01dbe077203a101db10ecc8eca4765a17a013cc0a2a628504f46a570400447fa316d19360661066f01a04102e84de454d014780adc8b3709150b6f433081a48209685c242bd015500a986af20bcc0c2b0ba30fca42bd2536820022dbd6bf685e602e121a450d28a15b464d0329814d40cba0329023b91174205e471c947218f485fe60010448126d05b845df8178860b423fd6bc235ec640106ca06cd8385c135e12d613bd040045b7a19810cc48c9a064f819a4193c0d26026828521a964100111fe888605238251c08ec88ee4495022dc6b54b5c84334a32680c989c7e08028458074d23a5d0a2c35ca4282a1a9036a41a986d541b141b56ab6a08008b6f462da1341108e081743262326d193c86505579832680c9c0c9f0328819b80cd0068c066d834fc0d1204c444d7015f8155c0bb704df22c6917dc0b4f0c7104005ad281341108e30c1102f0ffe07ff819a50cd48cd6464d01938193e0cfe067b01a040d0c0ac7057b02b690becd4f2080088ff47ff03ffc15bc35771aaca19a50cd48cd6464d01938193e064c0330033f819bc0cf6034081a18102e8ac7057b072280914888605238d4f10bec04b109c10ffe07ff81108096004d14334a19a919ac8c9a03270327c0cc00cfe034081a380d0c0ac7057b0c0bc080088ff47ff81229128c08ee420c822e80ad88ad745f70b468200223fd16de84d050a40d52c102e89860423872280b84847646932251cc88c23fd1ffc0fff03262327919340c9f033d01a000d0a0662067f82bd8158e3200447fa2218128e08ee4495022dc153e2b5e08008b6f465d232f919340651032601a4419aec156214c170a080088ff45b7acfb115bc350e420502058115408ab0243024380eb807600475a32e9197c8cbf464d01944194c0691066b833ec1a7604d050a401709176ecbea080088ff45b7ad2dd0a8c0a8e0547817040f7807d203eb01f68101c0b7705bd8158119ee867c467d233ed0cfc8c9a03270327c0ca20ca603300333c0ce20699034f033780d020d36033c832f81a74066c0268213453d5634de426d026d815b69dd902452251d9c5423fd1ffc34d11a5ea2218136e048a44a30d31808ec8bfa024e024e9a5f423fd18b68bee026e018e1698c048a44a3823b9116e061a367508ff462da251814ac0476429d212700c8209d7098908ff44df229a8148e0476446b048a8200223fd16deb4111a50a25580958077903c1013450cd2866a466ba32680c9c0651033003378197c320044430291c4dd423fd16de8c5b5a160d244691c84420258013450cd4864e066f0137913748bdf051db2ab862da31bc1fbecaae080088ff462dad1ad147607c6024101210641a314e5a3a815810a980a97056702b3c686ab31d064d013410c98066003488205d130c418268e404d050a434278334a19a91934064e156fa33780bec420608008b6f462dacaad17be05ba062f8d171684e04d04334a32680c98066019fc081782002d0d51934064c03300205d68848cbb465f232fd0c9c06510653033781a6c0cd7067d834ec3d56056142b022b3c152e09be430d029ac314c100111fe9c8a024522218148e094704df211d919bc88470327019a8268432d81974066e067b815850ac08acf054b8cec04df423fd16de8c5b428f017c9955c100111fe8b6f462da1770084a31be040ba170920b4064c464f22f7c0be40c9a064f832e80cdc06620eec81229110cc75216de8c5b42e00306818360ffa19f785781a044776480bc10010c98081759f6813413e1a04c003d4a3dd90c040a570278a366d0d4806fc06ffaa448200223fd0848042502682335d0ca20cbe0e4533cf825801345274a335e16de8c5b59e6a2dfc0b800c6a063581d800fd2857a19ef26a794c289ab919ef0400447fa2a980ac28cf7467da19f9193406510653019300cc00cbe03360c80840bc1229128e11da08008b6f59a38ce906758866943352335d0cd88c9a032701944194c064c065b83378197c067e19d6a15e860a085624d4f0255809580a9719d8026ed0ad426ea14d405210523b2fb877f3359820022dbd09a084d14f558852012ae04b067090400447fa2dbd0a8c0a8e054781ef00fa40f9e42b0215e819ee867c467da32680c9c06510330034180d020cbe19c481229110c0947056ba24a8477423fd128c0476424e024ec2b8c100116de8c5b59aca15e860c0a5f405ef817c00be205f2031b0317c66c28425040ba1931193c8c9a064f832d81974066e067b8346c0cc40562454b8cd95110c31fd20cd0fff19ab226f9148e2d1a08008561467ba32680c980d06040ba21182b941f001f9c0fca6209040045b7a316d0bb80425040bac6f80c9885c2464d02f7c0be20fce4340015e856d4100111fe8b6f420502058115408ab03ae03aa911d6857a065d232f91934065103488335c19f604d050a4015850bb8170a080088ff47ff0caad0878087b024401c411c56071e03948395d100c040502408241c65ce8431197ab3138553056183352335d0c9c0651065b83378197c09be45350148597dc2dbd278c32f102e122aa8187e056042b0a2a5c159c32fa434e234e91a76864e032883298196e0cde066b832fc137c9eab0535011884774ca310c50869e432403269925c17d8096221484c7f84de8348a349919340c9f0337034dc1a7e121a429202fb84df4389d38188b2e0723a2a5c278c17b603912cb5c655e8691469323268193e0d37069f997882dc2176015540c3f02b024fd40858106a02e62cae11a6e869c469d232680c9c0651034b0337819ae32bd04cf2137909840bea038d21809224c16e1099c0bba45fb041c0b16c3ffc2428328c469f219380cb8069002d50236858f42dbd0b8485f60258a51c98a10c83464fc3264454d010c0088404b002b0213450cd2866a464d0193819fc0654034081a381a56329608350bb6651908ff45b7a316d651a8b37059d82b6d0bec0aaa0b850ac765150c5b4d268628847fa2dbd18b68fff05550c74c0b8485f602e8a2b6d1254063e168d04004348a3499637c8c9a064f810b80cd2066e034d034dc19b61eab10a4013413e1a042504d7015810ac28a97056702b3c137c8a6b029225e8847fa316d1ffc3203459b8167016740f0707d383f99120c0630039e2c8f81db6843164a73250080104005925a32680c980d17040ba235c15562c6e16de8669034d034dc3d5621480268217090bb80bb702b02313d152e186a08e41c0c459703f59152e3212509ca193119340cb60345016050b048c2e117f2d9e490d215300bec04b1061385d183262327919340c9f069b81a841a7e2d9e490d217d80a480c2703240c7e870b822993204904f24190b6f462da6a8532880638432001879884c2dbd0ac0993005552aeb97602bec820022dbd19ee867e464d032980c9806910336084e582acc6d18af41341108ec7fe3bb2122a08ec894663df046239630400447fac7b90cd28cd7464d019440c980660065f0205d3bb2155a44a3848a8200223fd16dea148026821709130c0aaa05db875bc102e8560432623279152e0ace056783268193e274543370198819b608d604d701229148e26fa16de84300221012c00ac084d14555019a50cd485c2464d019380bec0cfe032a01a041a5605d14563810690b002b6e08008691434a23268194c06690329084e4102e84b009a3040058cda1a451a4c8694464d0327c194c06690337034dc19b60d3f0329048694272052405f701345096008174c7a27c34159e09ae137d0b6f58c2a2a680860044202580158109a28aaa0334a19a919ae85c2464d019380ca205f6034f033781a7404e04292121a820022dbd62ec8d37469d264dd1934065102a602aec0c980cd702e12205d130c134208008b6f58b3084e4102e98f442a601709130c0c3f0268218a10cd28648064d01a7890d42dbd6182ad9e4c7922aec0b7204b10613a39285b7a6a7862a4864c56cf263c9193405b902a6012c4184e0d3747250400509c8205d1556158608008b6f4218815890ac2854c156fa32680cd204d042ee010952e3415e860c0842c0218884e50c988c9b4328232680c9c0651067b81a300d12312e589883b6d3c242cb84f0897b71fad0401588b0c4390e8c0ef7078381e1010340e6643b224b902cfeb115423486ac80d480d77055305ed909248a970999a15f8169c2c6e1f4e9e12159406b0035901ae01bce08a74b47844a87ff09e111fcc873c4e060edb82e1230ac314cc2cc62082ec50f3d0ffe07ff813d060c00e46075583bfc1f3e07ea07e581f040fcc8fcf073b21fa1095204fa064b8c2a50a400a7b183c0c36c0ed89c0c459701f91605c0a97185b04f1945ac35dd1af486be43520353c1aac0dff038401be00e1c5fb6618230ca07ada149860048d77435f21a901aac06fc06ff81c3860008c7a430081e955ec4c1ea608e316e08028d7746bd21a901a9e06b206a70b0c045342dbd0c9886524d50a3268194c0669034a0852009a08bb70b850442025806ae0268c3ffc615c84f418300af403f343ff81ffe0f3f439a22bec3d0cc29c57121e7a1ffc0fff027a0c1801c8c0eab077f83e7c0fd40fcb03e081f991f9e0e7643f42c22c0ed887b658258c0b860f007a5452b815110dbcb04e43548219881141ed96096307c03d2a295c0a8886dc436f21a900d5206ca06cd81ad0135e2ff1114d2f6215798bda06086c1aa126e091617aa29988200a379d1bd686a403548351c1aee06b4020a212490888114a11fe93c60eec8c0d152ba048a5817a922836e236ed4e6c1b7a08008b6f42bd083c860a08cf7433f23268194c069103360852009a084d142e1212c085341001399c6a7e0db89b39603d063e0c530c5b43db214581eb69c9c43172fff849b824595f641001152e2a96040ba5c983e1a85604334a335d0aac0c9a03288ab7d1a7404b1472108ff49e30a4753bb2048a44a3955b8dfb22cb80fc893c6054b8158152228aaa0258013450cd28cd7464d019440d220d3a496104004200a2dbd0db886de435201aa41a8e0d77035a01051114e882a02220c0090af420f2040ba733919ee867e464d032980d22066c10a401341130c170a1f9607c1092510a254890b6f4f55a72710cd28cd74da32323c19340651030b01a441a7405c2430f0628852b8151109dc84c95b830837126d044608a505b0463d28e003794adc03db42d585fbe0c7a470ba1c390d480d5617ab96ab8200a16e115940a7617dd812491aee86bc46bd235ed0d7c86a403530353c0d520d56035801ac80d980df606ff81c201b9c06f806cb8372c0e1c05640bf6859210c040bfe026c0173108a49ad45d8709260831a1a901abe06b2036a036fc0dd80ddb06f381bf01bfe040142dc22b2808a48836024b01264088c04394da982db90842042817d02180888f416e115940c7a4386238691c3686a606a781aa41b9c0dd6037c0372c15fc0564057722ff80b988b9a17c1abe1c182e8bea05d5017597b9416e124680ba602c50599820022dbd0ecc8ecb44f38abcc102e84b00268a19a50cd88c9a065301a440cfc05c245552a8f85070bdb81e6c9ae51e8f08ff57b10776409148662508a819810cc48c9a064f819a41a4c9c9a19748cbe464d019440c980691066ba726849b235fd0d4c0d6608a506b2036e072342a24bb0177143ff85e2e84f2029e04fb513340a2a1792839f81cfe84f604f7839a90e68aaf3179d22d5c1cec857a0d442983d0cfc84b00653019b0268c1cd908dc2f2f161ca1a901abe0de7021c216d9165c2df6307904014415020dc2e4c2ef54597039dd152ea4460b708aca23a704fa0849a351d0d4a86a403530379c0d822f1a02db223bc25143ff816ae2b890fd10ffe1779039f81cfeaf095786a16b03dc22ef305150e6785150399d5de69a4a32970401577122d5c329686a406a38ad641cd4aef30733a279c59fa882a041b85c980e6c846e177aa2cb8516c39de0b6c95a211f72ed808030aca0849abb551a8e84a103520377c1bce51d61ffc100f464b838691cfe877146a783538849cbb195db484a1176ca424d1a8e86a406f390b2976a8bb1473b410d0086c1052165ea4361ffc109346a3a1a951a9c86a403530353c1bfe194b4360838680940257c48510ff783b6215e8d73c1149106c112a145e0a36365504004200a3ff808e42c0f16f40b76d0a220a7f053b8b8641f9e0e7643f42b9b9169c05ac02500ba705c6086a406a3810513910082a03ca21ed90a2c0f5b54a804f18355208174555863d10a9856860802842104338213c0f28ae804220011490d6486a406cd81b441b56070603db216e10a30051607ada27dc52a013c60d5481441536a062143d2a1781090410010f6c851607adaa540278c1aa9040baaa3d536a045c055506ac5421684c44653a3268667c193865dc10055c8c842102060219c109e084e161ca1e51094486a40360a1b090d6406a606a7811490da40dae022001ed9080088ff428b03d6d13ee0510461d86a84102e845c1085a329d0ca88c9a0327019801976048a44a388ee971821a901a8e0d6e03600385c1c3c1c88025121e5108d20470428b014201eb6ab6f0d5484f18536a0c7a52d5a18043d2c100515940d5f035801ac80d9806d806ff81149106c044a420a210e51a9c86aa44d3014641a9e0d56060b2305d1c3406fa40890ffe05ab8b8555a0c3fde0802adf617022b82d106c2dfd06af81ac808a42b1c08752ce0167ea1a901abe0dff021ca2698c81410051ffc0e7f56fca20d808a486b24352035b80d802c685a172cfd56f5a1a906afc10051594084e0214012890d828d86435301aa40dc806e82f930ffe021ca28b83dd410051ffc0a860807a325c1c2e8ff7073fa1fa10d480b570359072916704b3415b4e8b5702d60128009420fcf073b213e85b949c884352a35390d4c0d4f0360838692be410055b7c2dc343520357c0d641ca4087306c0070ba57c8200a1b7158681b7a0802840c042789ce80b708aca035801ac80db80dff022921511089489cb02708305d0c148c7a45dd81c310d4c06ce06ff17528200ab6810a7804fa027c839f85a9c39da5a142d065b3b277e16df040142dc2b5441cec8a2b16b821a901a8e0d6e0360037b81c2e0e1e161ca72200944840c041b01e5108a48d6646b525e1d0d4c0d56057f837e81c0c047049e3031e918fe291302e62b5d50bf02a4443cf24b5852681e960c14860103d2a983052681e7a08028aca06af81ac00d6406dc06f3837fc08a4854445b5a20d8089489cb160d2149409c2060a460ba2bfc1eb6acd203ca2a5ac087287a544278180409dc8c7a51c006ce8200ab4d05a902d4943520357c0874840c10ed2c680e6d040156a18b31408028aca5a7f040145650b1a10d4806b0035901b701bfe045242a2220d8089489cb1670064043054b4b13910886b16690351d59c006a406ff99028200a16e15a2c840c020e01cd958d086a406c7037fc5a3804d4460b217880c002aa118f505ea098a237bd5a0886a603710ab68200ab0e50d480d5f06ff821bd59c2842803000b4102628305a08e0128a14bc052c16830b41439b4b3e07e7cb3c43db42b281bde86f843530353c1b9c0dca2f93040145650351c1b8e06e659ab05b845f3817d021448aef46ffa1a903734100515942ce5435201b841b8e06e602b202bbd0aec8bfe02140ab68200a1ac808a48836063d210051594070c470d2386d0d4c0d4f0354837381a9c0dcb020a21590085015da3910902c26290ffe07fb839fd0fd08b571630828ac5922257207ff0b2fc3dd41a901adc06c0161ca1289081811c208028ffe05650b1a1584886a4057f8357c0d6006b2036e011490a8893c6041b011290a4a04e103d82a540593407984433872210d4a8d4e43530353c0dc40dce06e5038680ac80c7a4577a15d9180c2ada08028ffe04cd0a6d4087287a844278a191422e13ba1ffc04f2029e014f827da89ee027c027ac0f4287a855798acf80f7487b0563421a901b0e06d406ed8379c0b6c8b6b42cca100516de8aff02c301614141c93c614ae8257808382a8f4268a12f91554066945cd032680d22170a0b708aca036001b841b8e06e6143228568200a3ff8587684f2029e04fb513dc09eb028a01e850f5087ba554c03f690b2c2c1802db269fd0f608de746f5221380a421eab44af81a901a9e066943352a18c0e140c9a0327031690ce80cee0613027d84ff43ff8585e1eea08028d47036001051109c128a0d4806a906a381ad0394810520802852c1612216580b6c8de746f5a1a900d522c1c435a1ca48200a5e1c08a48836160e21a901bce2c1a16d70d470360299b85650377c2d341658186c05b646f3a37a90d480d4f143301c2862d423fd0af420f212b7233dd19f68c9a032881980197c048a44a3828ad5ff4351d0d480dff08511c828200223b908b4155a102f0a2e028c87aa8200234e9470c86510201033ed35c42dbd18b685f605f7099d54cb06a4e1ffc2be547fba39f9192e0afb027d1703958ba144414fe0541053b8af0d578c2bd055ebaad8c57928a2e0d9922bec39b43ff857a48afb03b8a28bc3dd41cc5145e1cda1ffc2bcc073fa2bdc73b43ff815f6057c0fd10ffe0733a2bec3cc43ff81fcc8afb0e792bb845a702d5c0b582bbd15d5ab9095dd0adc020fa39da11feabb318b708ff462daad885724859c059d831981f94857a15d6a28b87b7c3ca957541c1f1db70ffe0218883c84d668cf7467da19f9193406510653019641a0c0691034c832f80cd8272613730226c0ae28ae645538bfb864d0309d2d3c4f1857102b8b15c6228d8145c3b3e383e3b2a383e076c42bd278487ff0adc01cec87e855b881e51086207b6428b03d6d52a01aa914da81e95114c86b2435201b001b360e1702512283c25ac13c6145c1eda0af4962211fe864c464f23268193e0cba033101229128e08b611d50a37028e0eca82bd277687ff02b785138073c073faac7513342b3f4218ab5885652b23831104f1856a81cda31a21982159405160735aa540355229b507352180856608a0f0278a366d0d9c86d0435201a981aac0df606ff81b900dd262e2383e1cc611fe85210f55a72710cd28cd64647814a819340c9f0330019e4091489470a750aca0301012890d8086c146c321a900d4c06a906fb037fc0dc806e831710dc70373015914ccc19940cd2096f133f0e674517073683302634431441069354432ee1ffc284914cc01cf01cfe8e76464b82d5c15ee2b04451504fb41cceab08153f0731851301cd91cd6852c545f0aca1549213c80a78053e09f6a13d813de0e6a439a2ab910d4806c003708371c0dcc056455d50b6f43262194919340ca6033481a503ade21480b8507365432015d92f622bbe18f486004b5706d406ef8379c0b6caad916d7040045b7a19300d221abb102f0997143f0400462da2b280b4c8aff0597016140b0c0731421884f1852ba2ac443170485131e40d3a440ba194409600cd709a30400447fa316d39380e6b45072257809a2866943352335919ae8c9a03270327c0ca2064c0330033f80d22069e034081a381a560679069d0205d551e848a4563818e108840aaa052382fb92b642b280e188e1b435301aa40dc40dce06e582ad8be4c2a5c552688ba0221012c0d3845c99488ca9ac0e62aa6a55170400509c8205d153415821594194b435201b000dc20dc703730159015de8bfe0251215d911b62ada1594194b43520371c0dcc2a7742b218d98200a2b280dc20dc70373037b80ac80aef498a063210aec8bfe33a52a69429607368200a16e115942a1b552021a901aae06b0036e0377c1bce06fc06ff815110b6c8b6b4292816990892058402c30a91117fc0600063d21c311c34873643530353c0d820d4e037c0173150c8041444bd842082dc230590c1485d24b3f040145650351c0d8006e106e381b981c2e0e1e02b201cd95336840c063d2180052260ab615d72a2602a221b710dbc86a40354837b81c2e0702339b0525150e21a900df80dff14f3a1800182c860a42f6259f856518de8735aa7501cceaa044352037b81c2e13140c8121c010e02870243530353c0d5206d9036401b78135489ab42a22293d4ef4996608028aca06ab836380db006dc06ef8379c1bfe054442db22dad0b4c8a4f42c20161853b629e74300030590c14a9e4498a213901bde89a74353021581b9c15e218f498c84d418e1a860b218290bd405ec04e581390084009a74819261e8301030590c1493144271037bd4c5c96460b708aca04cd010c4534c86a4036c01b701bbe0de706fb037fc0a888b6b42d32293d15fe290e09e30a540536a0e6a4301030590c1484e202fc096450bdc86d045df211982002279c52ba08175190a117009641ab14268a13080cd49ccd4327015a40ca8842e080285b845650351c0d8006e106e381b980ac8073654348100550c810520c042bbe50a428ed464b82bec09f426df14c521280094208a6483e01ac90d4806c04af928f103b623f28530a16a50f290431148622bfc5300852c0f6d294b07adaa5ac0f4a88a64359235990d6886a4035301aa41b360e17036c81b780a888a4f463d297f50c0204e209e104ea04f381001278c295014ae8205d4642845c0d3ba12c83562856902611ccd87ff82aac3e1a98f44334a335d0a980c9a0328856851a3e0d3a090a05aa8326263c9193406480615195d88348351c0d8006ca06cd837b81c2e0e1e0453212890d6886a9036f01511278c0525063d21e79135e0c7f149a01e950c029646080285b847ff81ed911be2913020a2173110540b9a148eaa48915561f0d4ad0a19a50b548c9a1a3f0400440ba11391936864e0cb5040045b7aa4450a98291713bf0817855587c35098208d735a1062002ff25ab820022dbd3260a42a0b2c27390b6d07e4454ba9078c7a075bc429043be2f0e08a7422028fc8200a2b2808288d47435201ac00db826bc08950400447fa4f182a9e997e0cb1063d01554048a440ba22dccbbc2299513886b2452f106487ff03f980fd0857c05ab8a25851ca8a862d5505b845650a35027da08a6544e21ac914b60a5e03520371c0dcc06fe02b202bbd0aec85e1180f040147ff02b284ae6289c4279014f813dc09eb03d0a1ea1515286a4035801ac80da80ddb06f3811450b6c8b6b4225210781076082a0b930a2d00ee28b2e07ed22a5c31e865221ffc04720218816650b0a0a0e03d827aad39388cd749d212148200a16e1159406c003708371c0dcc04a242b202bbd0aec85e102150ab682dc22b28114c9a6d435925f4542d42b28192c288c0453235990d6886a6035481bc01bd6a1fe0b708ffe0565014f013dc07ba543e0128911be285a05650377c1bce05b645b5a16582d3410050b708aca036021b050d848d86435201a981a9e06a9035801ac80dc80dc60374011450ac8044a4577a15d90818a14e0d802863446f84a282dc22b280dc20dc703730159015de857645dd8ab6835201b841b8e06e602b2015d915de85e1156d0a2a051584fb4509a8c974d330ffe03f421dc50af8520e1ffc057a13bb83f981cfea82b45430403d1c2e8e1a43520353c0d700d8e06a701be05066a83453f6828ac4f0e1dc61ffca0c61ffc282f13c4a8cfd3c3c3ff8145407984ac107ba847fa316d1ffc27ce53f909fc514dc0a67051504fb40f308a27051581ee90f608771429609fe4165c217a07ed21e85152e0aa60bdb233dd0cf88c7a464d0193818fe0660034f032dc198e0666066f01a041a2c0d2b0351018e1091485a005f7085190b7c26ad1354897704bb1032870ba38690d480d4f06c7035380df0560a4fda0ffe119fa7a582a221a9036e42dbd18b68ffe0537014c4145413ed03cc29ea117340a2b03b8a2cb81fb48a970bdb233dd19f68c9a032881a440d3c0d46069d01709187e0626430a018e117ee0b4f0c85279d53d522d38094004a1055309e700b708ffe13d701e614f508ba605d3857290b6427bc4515a7ac87ff09620278c07714bdb211f9152e06b8435ca3f690d4806a60375037691bd43ff84eec0771533b047e87ff095c93d3c95252f3c3ff84f4825890ee30ffe13d021a900d709e1a1ffc06c00a3784a293cda9e149f6c3ff84f2e8a2a0515a79487ff096204f08077143cc29e1d0f7486b846bb21a900d520d4706f701b24ac1496203b8c12e82e643ff828de11fa14540b6f455304f1825ea9a8842a60194935428ca6061f972784bb012e4527c90684d5c325d386c100111fe8431028a083c84d668cf7433e233ed0cfc8c9a032701944194c0660033301a04197c066c1397848a82452251c116e23ba080285b845c3012f00bac04144304a131808520604452f04a28200a2b2808fc88fe446d8105108cc083f04d5a363d0d9086a606a781bc01bd495ee193686504327019440d180689426b26800237047e82002205d357410ca0d4841d61bce8dea46f5a1a901a9e06a906f70385c0e1407022fdb0947023b223b908b408b6049501250102e88474e3d040045b7a7c343ade09e71360081786f505b6846b881785b7a1341133e84f404b7a15300b9c15ba0d648d6746b521a901a9e0d5606f70385c0e140e062fdb0400447fa316d4db28b3702ce02cec0e788afb027d09b7c1db68a2b136f233dd0cf88cfb433f232680c9c06510653019301a0c0681065f019b0397c08a64b8903ca94dcc0817454d02b5d105e082e0268a29bc477410010aa8057144230108809a08a6f08ed171c2f9126bb135c283c9086216a51e5526b2136789b4d321415111b5486a61b7507364296011b84cec999a08008b6f457d813e84d6a17c8135ea4f18352a1a9e12fa0205d354297b6461f9ad68268a259c2e1413d04b7c9620765414942a242a6810be158a185425ba08009cbe0d4a081784cd0962134cc6a55190c29b80a620a2a051584fb44d34a699039b2399d0e62a6800237011f908f88b2e133ca11641cee867c454b816800c28064e068b0b07934aa2bec4d2c16a51d9517102f910c5b439b2399d0e62852c023709a0008fca6794597033dd33c08c9a132081a781a8c0e6a431c230f8169e05fc0c8506b846bb21a900d520d4706f701b24cd2c11f9165c17b71cef14690d71267242aa0216c2b0c2dbd18b6a3861190a327941e48c9f042f834fc4ca6863845cd9b3a823f22cb8320c39de0d708d76435201aa41bdc06c9098a026ad135484b9025d218b867ba32680d22069e0f7005c2820022dbd18b6881751c708cad193c85c2464f818791a5c1ae10d7486a406a7837b80e0213140c1325880e630a270515839ad0e6c87314262811b8463626334607026a91b1c86a40360261a8200a98b4082886a54278a1a98367413c51b3686ce46cf21a900d4c0d4f06c701a941bde06ae0a44158282dc232180bc0181208028414426628740352c28ac0e6c87314237146783640560839b41001080404b01190a6420268c10012e4c1a95102f040142dc21ac91acc86a403530351c0d940dee06cd0105109b005cc4222825e84e7c22990d648d6a4352035581c2e0e06096b060a8bc88544820021a450d288c9a0653033dc0ca408174d4a815504ab43b2a20e0305e0c3418a61ffc0fff07fd8395c1d7c078903e481f280fb00fe607f383fdc0ff0a5c503f429729122c25c412b9816e10c4425b04352037b81c2e0e1e02e622eec0bbc96ae4b9086224b8f254b4aa3057a4b81238e0b85057c4aad100f464b0385d0d4896c20b70a5b043520351c1ab40d7706f7012490b9885d805df02efc134e86c846a78359d2ba416e11b1c0df604d3a2efc5edc31e920ea323a085210524b4c95f60c9065760b708fff05f303fbd15f60c97083524ba856505fa86070303c0802845052c8026bc42ee840c12c8813310a58054452c58a4f852d84f08200a11144af48414426304d8918d0c7a857d08a6851582a98278c241142b0a30fc354272fa16de85c244b721a451934199620d44c5220e4128a0b4c2daa1ffe09ce4292829d81ebca2d918f5257108030ffe029607ba82282111049e21052397c1a9446430b6f462da485811fe8b6f462da3ffc0b84854c02e8a309c18560adb431c22d190a540c8f0493853a8e5f0561834b030fc5dd430fc314416e120d405cc45df840844d3c41a92a7c309c314c3ff826281f8a0b3c0b3e16d70ffe057d87e282dc2257809a424e845f309461181e5c4e0cdc0d370270229ac314410010c980691040ba153928e419a00ce4098709d908ff462da2cdc16760eaf076da2b690d00a5230d0308ff462da28ec0a3c0e9b079ba1da1137e866e466f232680c9c064c033e232183400346c168c15ba16de85c25258230ace91410050b708ffe07ff82b281ff60e57075f01e240f9207d807f303f9c1fec07f843f1293b50d480d4706ad0371c0dcc0dee02b2017310bb00bbb05df092000fd0857a127b0105149de93c608028aca025c81078463a17e6084224bd10af0ffe02c907e2856501ac80df8045044e505f98200a16e11ffc0aca122421a901a8e0d5a06bb81b441b560dc70373037b81c2e100f1257092d949568976020a2108449740ffb072b83af80f1207c903ec03f981fec0ff702e6215900bb00bbb05df01f894900085743f4215e80b240ffe125908d043b8c16e126288afb05f3a44987ff03ffc1fde13140ff10a2b46ff04fc0a090b6f51c805c287ff01fc826283f9e0b708ffe056509138262805cc47fd8395c1d7c078903e481f280fb00fe607f383fd80f6085d805eb02eec0bbc0bbe04fb815900fc48a2702c9010051ffc246d4493092000fd0a47f03b8a8cfc490804144af107ba8200a1030083c17da08a1057c15dd0b6f462da15e846c0238611c7017090c2c06294647819200c70869e469fa3268193e0cf7064f23218200a124948a20414441f810781ffc045046b3a353c0d740df7122d01dc52e3888fe42bc815f0482e1fa21ffc2455057701fa10af490461ffc057902be090443f443ff810ae88df0f7505b847ff02f9c1fee8afb0838060a87ff03ffc0d6006b2035c01b500db80de706fb037fc1c0e243847fba3fbd192e0afb2145040147ff03ffc47e6891b048b09064482007f842f504c511bde86f8437d21a981a9e0d5606ad81b881c3406aa080789069127e08a6422822be8083c041442ad085791fc0544825c025d90bbc3ff817b68a27119f817600ee2a21246ff0ffe11fc090200a88852c045322bec3dd4215c20a416e11ffc0a7a0807a325c0e188e1a43530353c0dac0da6037c027dc0b9885de050d87ba8228210051594041e04e3844a87ff03ffc46780ffb072b83af80f1207c903e501f601fcc0fe707fb01fe146ac892603f128f69163e0ffe0595816500ee2a32c1fb508c711fd05b847ff0188817b685d805dd82ef847868a27051581ec10f7487714463814982da4847c447f216d0165c054442850187028243ff8477607714b69215f00fd0a33f118e08fe91bc88ee10af2229a08028ffe056508e8908422360020a21fa10d4a8d4e42be01a981a9e08a746e7037281c34049802b20403c15d696490a890b6f47ff08e18471c05c242a608e60114e857c11bf87e887ff011180f42a392461384f191a1418a50c908e2232880c2b47110691434a23268194c0cf703292321862da5400d9dc34dd1a748c9a03288193019f68c860d4c1c3216de93c60bdb28c850a9843ba15fc2c3a0800840145b7a3ff810540976025c810780f6087a14453a15e40af807e851b00205d0c988652464d032981a54069402e1215300c2c53e20aa8085b02b0a33dd19f68c9a032881980197c1c8a213504014249235e90d7c8d4f06ab035380e1c100f11a50867420a434fc31c4100508180aca022821129138e05444a809b328c792321846f07ba8503047c87ff02cb8320c3f6a1ffe1314437c2353c1af40e1a080786dc0465c049242cf02cf81fbc8afb16d7048c11948450823208fe8d5086a4d190c12600a88a325460708a6830522bec18f48fff21ef0400440ba72f902341118274483d06fd41258228411b8cd24100515940c0e098a22f680bd40dee46f7a1be10df286fa435201a981a9e06a906ab01ac00d640d8e036e01bb01bb60ddf036081b180d9c06d6070f835e81b2c0dd7035501511391005250293026bc0b4a049250bba103012ec09a74200a3ffc08a084f0041f0133145ca19a4076f228ad171c12801434323a1ffe04a246438143915fc059a028102a982a9e8b0e2e51040147ff827e84584931446f721be90d480d560359036380db006dc035501511391021e8422821114138e041444d3a26383dc4289c08028fff0565089d81dbc886e1145086dd45440544436e236e91b7686de50bb21a900d4c0d4f0354812f01a8e06b1035d01b200d68041444d5210a408a0847c424b044a82dc287b8135689aa42eb012f0453286a40359223e8200a351c1aee06c0020a287e0085206094322012880924849804970114127ee11f243b084ba02fc026ad42ec0d8e4364215110d480d4f05270351c1aee06c006b381c0409248609508781910251416e11ffe225042160722110d620f206a3a1aa90d480d5606c701b600db80dff037d0151144b6a25d02e6217f80c1284e4026a240c83dc412e80bf0878a08008b6f50dba293d1734092610f3072ec0b8488174553959987ff8887d447a07b84ac48891c0a8886dc4ac38dbb8200a87b8135689aa425e0263808288d47435201b610f4410051ffe04ba02fc026ad42ec0d8e46c7a1b210a8886a403530353c149c0d4706bb81b000d940d9a0380812490c128601032201360139e8445020a2128911be1ee20b70a1b7510681511442685fe02e6237b90d4806b206c7087444d5c88450e142a98accc86ed09c806a406ff8609836e236ed42ec86a4438f0651197d2203435201ac80db006dc43df0fff06a3837b843f6054446dda353c0d9087e643dc0fff0ac107b8838021c091c0c86a60354835580db206de06b5087a02a24363d0d9086a606a781b641ace0a4f424c0450834a277f1194c0652397d089f0e442351d1a9c86a406a781b301bfe0d96108a09cf90e7a1a900d640d8e036e026ad0a8889c708a106a60d8d05b846f7017310bfc21c302a2236ed42ec8d4f025c81b20431626aa437609ab43642353c1ace07010304a272c228413900972060950c599d08200a16e11594218510ce07220135689aa50d0a1a901bdc218b42e6210780bfc045046b3235a90d4c0d5606fd0381909ec10050d640d8704bfa1078228416e11594859618b68691469323268193e066503370198819b60d3f04b70404d0c70888605f7214c8200a16e11a8e0dee020a213202e6416e115940d8e46c7a1b210d4806a606a7837b81bf4070142bd0525025c085d82a242b29097c1b711b7686a406a78351c0d901c88135705a20443031f90adc8614054d0118412dc092b453784e086a3a1aa90d480d56037e037fc0df405fa02e6217f8304c10010d228d26434a23268193e0ca60337033dc19b60652055fa1550102e84420270226fd13cc26ba187e170a09e804b109a30400447fa2fac185e139942e8a2c1d105e0494117f05fa0c130fff07af214490974100108604592322a2dbe116c23ba0afc163a11fc847e4232011984218124a089411421ffe21011ebd1093028d0229d2f90107a06b3a12491a9e08c7035d08fe8de09bcb84438adb826504f182492353c6bd429780c8c04924d8705b686ab01ba42bc4367d0d52361a193e327a0c12860109b106f80385048d03164100511b6101e08a108db082904b2054d041a835e21af90d4c0d56036701c3809e0852e18f50fff0f6f83b79129e20e342bc82be80fcc8fbf507904f18f5dc1920185418a60d4c0d6608a10b6f43262194919340ca6067b81a500ac4856142a602a9c2e141005092c04440def847c901d08165122c0926106ca403d1c348d4f06a70424c83e47215413a20990e42016e11ffe2071060b2182917d405d207dfa17310bb00bbf101e03cfd149c20b94849a21a811ee0d4746a721a901a9e0d87036601b700df80d96070d1c4c8453a1ac91acc86a4035301b281b360e170362036681bf40c7a5055025f838944dc20800882a04630205d2746864c459f832680d4218f2452301920185431fa1bdc9f924352021988344819420e0825a1ad4649e0b708fff10388229d0d648d66435201a981c2e0d9a104203cfd350285b845dd818140b9885d439850400462da148409e8095f0f55a19a50cd48c9a0327019300d3c0cde040ba110809c08bee031c231fc63d43ffc39ae8446079fa7aad17dc0669466ba32680ca2069e069d121a87ff8424d11ee0d4746a723efd0d480d4f036e03868387e4b3a0c8a31ea3ea4909344350351d0d4a8d4e435201a981a9e06b0035901b701bfe06c106bd038680924900f408b044a08a50a9a0ac5204308a509c6407f0fff03dc228bc08dc5cc60b7097b40d6a11d1827a0257ce66c1001084204020fe4880343ea490934816016e11ffe0aca0849a21a81a8e86a546a723efd0d4806a606a781ac00d640df606ff81b381b9c0dca070d01590201e0c164305248d00ba405cc45df811490894964804e301f9913be1cce47a72279cb9343ffc122c09260fc903efd3fec909344350351d1a9c86a406a78361c0d9806dc037e037fc1b2c0e1a08078721511ee1c3f3899040142dc23ffc15941fdc43520351c1b8e06e6070b87f4508288564080781110118c1c3f09d1a43700c1485d202e622ef8278c1cce057707e68200a1ac81bfe08a742220735d08288bea06a7218291a9e5b4e08028d47070b81051201e0444060b26b00453c2dbd1ffe0bf60fc4a24983f241fb50f5587c343b300f3f47a7211180c0407e64ed9817090d228c9a067b9ebc847fa2dbd0b708fff0334a326819560660033881a4409149f9b02e622e680b8489860fcf01f990c040f4e44f3814a4112c13b2112e05580236042687ff82ffc17fc0f4e43f32279c0982044c029484ec8200a37b90df486a406ab01ac80d5404144849923f87ff87c650cd2866a4336232680c9c0ca60330033680ce20691034b033780cfc1f4b079fa148409e8095f0fb4a1be10df48d4f06ab035e81c3406aa02492403c21261f4d2f9108ff45b7a16e11ffe1f5602e122e680bec05cc44dda138117fc09ae444301f990982044c0276214a424541760130c1f524f9c90938834835dc1c2e1b6e4807829dc145e6b2608028b6f42dc213643e1604d60f9081731173405f802e1226183e720414484987c31088a097a3dd30fff0352a35390d5086a606a781aa40d8c06d606bd0369c092489f707dfa1558399c0bba43f3230ec0c0407b844cb828bc0a58286e1ffe0bff05ff03d390fcc89e70260811304eb42dbd1ffe1eab079fa7c043e161d9802e121a4519340cf70f5fa279cb8ec7c10200c10051bdc86fa4352035580d6406aa020a2424c088a229e1ffe05d80eb7826181e9c899f4300825783de48dee437d21a901aac06b203551b2b8200a16e10b9885f80f7081051212604450453a1ac91acc86a40353035dc1b341b6e453d84e988bc8d4e830f0638820022dbd1ffe1de30f54a1488116c09470477232e919768cbe464d019380ca2064c033a01a4419dc0cd7067d87aac1e7e9ebb0f5aa7758102e84210f56076600b849d6f07a7218080fcc9cce1f7f040047ff815e415f407e64d6d0fbf820027ac83bac205e16de84210f56079740b848966394b1e99080304f404af84d182002100516de8fff0e73875583b940f3f4efe0785c3c808421020107a300b849e5d46f721be10df486a406a7835580d640d7a035501249082884a402228452820022dbd18b68ffe07ff8259809a2899f4537814c80a68084604238109408ec8cba465da1979197c8c9a03270327c0ca206600332019d00d3c0658067701a040d1c0686067d8404d127c89f60443827f90c320b9b05cf018600ac0063845a3016a415ec15ba080285b842ec026180b98899f42fc025783c9686a406a3835dc1c2e041442492403c088a04a43a7504014366037fc0c148a7e0807a13a51c34844506a78353820a4100116de85b84f13017090bb01dd6040ba3279193e06620809a24dc09248d7746bd21af90d480d4f06ab037fc0df0070e02e62403c0bf0182a12cc04d1429c014d0080086160314a34dd0d388c9a03270193019dc0817422e05018200a2dbd1ffe1dec0efc8170912cc1d984268a37b90df089e703520353c1e9c86b206bd01808092487e6425201149088a0fbf420a215e8084273f611fe8d264edb1dc4847fa2dbd1a9c86aa46a7835581af406fa024927660126e05c24d64048a87ff875bc1e9c860203f3277953b323efe1ffe1d8b1f7f0fff04930129839ce0f3f4223075583a9c9d480ed28fbf84a30235823b42edc314412c808b804d14537814d011dc8cba465da32680c9c067406771ca58334a335d39d08c9a032881170e5a410010d228d26434a23268193e0ca6065d019880ca41013440ba251808b823ba3a3e8c9f04a3191082dc23ffc0bb009860eb781731133e8f4e42fc02578398486cc43520385c96b410011ffe1d904201073a03b301cf302682279c1e9c860203f3215e8ea0416e11ffe0b9a04b30173109a28bff04f38f4e82dc2756c3b1605cc45cd1d6d820023ffc3af08c9a032601980102e9013422e072ed128c057a047721f99197c8602032883d3919ae75be1ffe0669067b875bc1e9c860203f3215e8154e158613ce04c209a1040045b7a3ffc39fa85c242bd01a450d2887e6464d032980c040669032903d39102e89e7025904d187ff8176017fc1cfd42bd07e6820023ffc0af20afa03f323efd3a801cbb3a8b1d4b4807a751c70bc75203a7a1d39182d0dee435201ac8229473f5102e8aa70326241f82b0c6a5519ee9ce119f70fff07dfa74d80c148e0646ab035a82294100116de85b845f5017480b9885d805df0742108041ce80e8ba29bc0a701d1f02e12185812cc054c0314a17450d38864e1a570691469323268193e0cba0331011d908d4404e08008b6f4e66a134112cc084702e121a451a4c8c9a064f832e80cc4047644a3101387ff873f50af407e64565011490d6486a406e381b980ac82bba08008b6f4e5d8205d0c988652464d0329819ee069435af0b6f47ff82618098205c247a721a450c040c9a03f3233dce674728c200413d012be1cc14268a19a519ae8c9a032881980197c722e08288d4743520357c21cc1484e67c226827643ffc08800446079fa148409e8095f0c8004d184af84e082bd1a958268a2dbd0cd2866a464d019380d220d2b02e1218580a981746149c13a60a4204f404af9cb082002216c10be205e08b80a9a02b1233dd19f68c9a032881980197c101344a308ee8200213450cd2866a464d019380c98067406770205d08b809f609fd083608a50669466ba32680ca2064c0330032f8e464316d0a4204f404af813450cd2866a464d019380ce8069e0677027d80c708c2a13fd049808a508174809a11a8128c11da080288670435841482391c7986ffa6ce48384351d1a9c86aa43520353c1aac0708070d01be8bf6c18881ffe0aca0e3021a901a8e0dc7037301bc4212605640c9401e5920e01c200bf526d79092c08a746b3a353c0b5c8b5e46fb81800b2441ac81b0e06cc036e01bf01bfe08a647ff810b010dc086a0849a1e591f7e8d4e46a7836581c341c3f0e100151118f485b84565019140a5c0c164305213600ba4097e02fd211182734100118b68fff02900293818f48f3f463f813d012be04d14334a19a919ae8c9a0327019440d3c0cb7066f033b81a7406384324030a817dc06294280a13810b28082e08c10a2f32070a2f35ab1c1c43ad1bcc8e0706f043796909346a3a35390d480d4f06f3837fc0b6c90a2060b2191084846d8d0bd01d5208029bf64457022bc08b0048e048f01d781d348a2f047da1ae10d7486a406a7836ac1c2e0dea02db259240a1c8c8718f504014de086f3037bc8a3e051f83d9d145e0544436e236ed0dbc86a406a781aa41a8e06ba035a0424c114e88fe423f220ec11bc10523796886e0849a351d1a9c86a406a781ac81bbe0de706bd016d916dc9b71024926e6909420a2f3655059e368b19280de226cc436d88b6e451781264dcdc6e6914ee0a2f359b0aca028d06cc40b6c8b6e459f06eb1122e1b70436e236e91b7686a403530353c1a8e06f0035d0424c0b4c88ce11fd1b9a4d98814980b6c8b6e424c86e6d21268d4746a721a901a9e06dc06ff838680a8890a22c9313f82d1f1b3102db26e542126107a36dd0d4746a721a901a9e0dff06bd03868214441ce080288ae045781238123c075e048d03a5d0a3408fb435c21ae50d7486a403530353c0de20e1706fd036ec1bd4070102db231e90c8c0b5602a221494c86c2d1c855428f8147e1512325017c8092509160d98816d916dc8b47024c8126836886cde10dc67b6080288ae0747a28d810dc141711fd06b8435d21a901a9e0e1706f501c04211e16da0db89b2f0dbd05b84565047142a8c16e115940b6e437a21a980dc00dda02c422c3d175c15463682316e36622dba20e00646085110c78334a335d19340651034f034e80c708c8f0c5306a406a3909388380229d214410c745ab139587ff07ba86f3a37ad0d4806a906a381ad02126229a1ffc1ad54216023dc08f207ba42dc23ffc15941b10460f81844170e07fa43a0a21a821268d474352036fc0dd80ddf06f38154416dc85890b4d1b0d44330736884a0de7839b2424d1a8e86a546a721a900d4c0d4f06f3837fc0dc40dce06bd037281c3410a2078fa3ffc0f7085b64d79a2f1c182c8644063d217a07bfc6b980f721aef43bd107387b5a3d981ede0f67082b81ed90af405920553159787bd90738290813d012be04d14334a19a91934064e066d03378135c26ee0ac49a95054d081782b1215302e143d9cd66c16e10bf00c1742ea09ce821326af8334c69e46a3c3ff835928ff74b818e7e87bb9ac6880a0d2689e31a888d620736825004928d45211e01ffe1abd0f710d6a46ab0e06864d0cab8d5910c988ee8ae782ab05c2865723268326419a50cd48c9a03270336819bc43220940470e11fe84b20d53a10c00882099f424526424334c30b8152e699609640a9a02180267d34dc106a0c9c19520c98999435390817454d010c02b14316d0c988c9e464d0327c1a6e0d3f3519042e02aa0561862da33dd19f68c9a032881a781a7406384647862887ff869e03dc410010af40aa60bdb264142b0c353c37c43059182e85f823a305b646f3a1a901aee06c00251049283520de78a3590c9854d010c02f6c1a6843d2a12c813ce041a4268a61bc32a42d5c114c84a2435921a9036043d5c32443d6e110c122a080088ff4cbf0697034ba048a44550115858341684cf7c1a291a2c8c9a032701a780d3865e2333419ed0cf222f1c0bcc05e40d26228bc146c3c7e191e5a0233c698e7349306a41a8f0401447fa2dbd1594171c072f839b80e70073c039f01d000e200e7742e122a5c0d228692469321a511934064e064f832980d14065c0331034fc0ca41a1343520351c1aee0dc703730385c09248564049b812290b4219ef0735a669008289a14073b2640916ae070142bb2353c10ac06c813550aa6340f040142dc21ae01b1c0dff023e226a913568c17441f8175820641cda08008401447fa316d1a8e0d770249224dc091485a10cf7839ad3348041442108205d11760b074623018500c4a063845a7823689ffc30b808bc2c1e147c0a3f07cd039bd0f228a3602a221b712d4436ee33c408a61ccf0a360c73864a01cbe0e6e039c01cf00e7c0710073ba2a5c339413c60bdb039d933981cda156c88560380a42004d5414e431444c50c81466b032a0124a11fe853605338289c0e6c8e6b4cd601249126e052c0ca8039d92f6c8cf7433e232680c9c06600663812290b421469035c01b7008f88544422c81494125688860e690d7746bd21a901a9e0d8e06a701be02628560a08ca0976023e21ae11aec86a40354837b80d9213141357099a02f4028a833228a9704530e77864d019201a6e18a2114c0e5f0737039bc0e70073c039f01d040e20183c473ba4f1831e819484218015810aa4195c0e6d0d7709250660466323268194c0d3703500651090d42dbd32da8d37434e232680c9c0691032a0170912ce106a16de8c5b490a065100c7098fa069fa1069193e0967069305c28326263c919340648030a034dc314c2b2832a00492435e235ed0d7c86a60354835581b9c0dcb03871051829602d5c094486c043520377c1bce5ec20a58519e08009937040ba63c90c9006140c5304004617064ec0c5286480c79063e8c7f41a71326e864e032a18fd8200234dd1a748c9a03288193019f664a608008669433623268194c064c033f063d040bc28d8b8e42458122e18ec45178229839b44f18bdb43ffc0f200f2a077381e481e5c079643ca22cb81e4e857a055313b789db2170919ee8c9a0d230c9f0331048a87ff82cb87dfc16e1159405b04322111e864d066083362329833f44f18bdbc2a688b2415a0583c3ffc3dc430590c0031ea09c098b70cd508174218012c8117c106a194e8654464d019380d3c069c2435042e0555856083262327919340c9f069b834fc90d45fbd165c0b2f064b86399114c1d0615941866445301ce91cee98d80bf9a1a901b8e06e6070b8159018f4860015df0b5608bd18d08555030fc17748c4f434b2326869bc61c031901064035c01b7008f8892e0c5e91c982dc24c50182e8c1645ff017310bac0c7a44d5a385d0d48363a1cce85e80515062b4316c31ea0ac859220c9c337a08028e17470d21a901a9e06b806a7011f1118c10520b709063435201ae00d98047c422c81258118e0e6b46170622c182c860a42e901731177e0bbe042ba2b281ab686ae46af21a981a9e06a9036901b901b6c0dcf06d78383c13ee056430dd05b8430102ff815d40e6a42e62279c31020c1742fc187d82dc218140ba804e9039a231e90a42095f0386214050d4c0cee46ad8193810ae866a0260099e88320dff8327066a8c362295c39b4297d15dc840142ac821580c42287a30ac184b46ffa1c050e0486a406a781aa40de206ba036f037ac08f8892f08e4a50545b5c37b91bde86a4035301ae00db817f34379011f10b6086462393181e4c19060f1114e9683424b012600d48047c437881ae90b608d4f0323036ec2a241cc81cdc0738039d21cf00e7c0740073ba39d92f3a399e26280c164322016c10de286f246f321a900d4c0d56035c036380db806a506db811f11354958208e4a276c52fc22980e640e6e039c01ce90e78073e03a0039dd1cec857a055302a5c25ea0e67498a030592fe686a406a381b683000047c435d2353c1b760dea05b5a424109344b36125e0b6b46f521bd91a9e0d560364036f81354958208e4a276c0c8a297e0d700de7023e224bc5b5c3ffc114c39ee24680c1749888c16883d012491ffe08a646b3a5f691a9e06ba07dfa11f911fc97d1023201f991fae85922f3b040143592359d0d480d4f06a381ae8082888c611fd04014565010a8114c86b243520371c0dcc05640aed0fff048b05ebd0940046e045321ac91acc86b4435201a980d520e170378037ac201e17b00f710a9702bd02a9855f416e1182e975a182d0bfe156d0aca28eb0ffe07ff85e681ff6078903e481f601fcc0ff603fc21e61290607e84b3fa2c7c165c0fda43f122a98152e057a25eb1784464b841a12cfe8b2e035201b002e065e4220e0423e0d521b7a2f1c84a128cf1787114d06b9435d21a981a9e06f006f5162e8565035992e041ad21ffe0fee07f781fe41c9c0eb603c281f101f5407ee03cb241a415940d4706ad01b000d8a06d106d58371c0dcc06f106f701c181c2e05640807822991ace8d6a46a7835580d7406ee06fb8381808f8847e458f85d58182c908e2e950c7a4527a17f80bf017321ffe0bc7091a05d447dfc13b8302410050b30846604670105113ee17490b9484a287ff812842e868b5a0b9d22a983f3416e116b6964845dd82ba80c040621042ba14384cb416e11ffe064405ad018290fcc85d202bd045e097ac2b280894972902512151113960c7a4322060a852f0c7a854b8fd7834a05c28200233dd0cfc8c9a0653019300cd8081742170130426843ff81ffe099a0b69224dc122c171007f781fe1114c86b24b4096a4856505c350940520220d086a406f70385c201e167f458f82cb82df896fd483810a2835301aa40de00deb02d30b6b898a1466862da3ff81ff60e57075f01e240f9207d807f303fd81fee0fda43f12520c28cc8a9703f422f1c154c057a0ae522af9169e0cf7433e233ed278c8c9a03270194414dc0660034f034581a74109a431c216840c280581458b8626870d100f883816d08597046887ff03ffc20f8100f0b6483fbc2d4a1fe21ffc0aca0b5481e240fb00ff7083d01249114c86b246b3a1ad10d480d4f03548371c0dcc06ba06f5815902d1e8ffe058f81f892d4e8552055301fa115dc908e0aed06be0925107c201f0c97085116a58b4f2325c114c86b246b3a1a901a9e0dee036415cd87ff03fd820f40492483e0403c114c8d67435a2353c0d5206ba036f037ac2d1a08fe44978b6e87ff02cb82b948b4e05b5a1268218e8544452d07ba89e30abe835901ae09e7c4318807c192031c4505c23f42b280d648d6646b3a1ad11ad486a403530353c0d520d5606a3835b81aee06c006d581b681b8e06e606f701bf81c2e06ac06bf81b800de00dfa035d01b200dbc0deb07030403c214405640b2c23fa82b9a3caa08028fff0b1581e590f34163502492590408289642023e211f92392892f05b5a191863d416e1182c8aee430521748177c17ba11bc3c7e118c08fe4597058ec182c908e25ab05b84906231e916ac06440b16136d848b058c908dc3c7e08fc8b2e0a33a1284214e2dae182c85d20c15040142dc23ffc159415cd4306018400c240f9705c3817140c7207fa4aef22f1c2bc604144b04a24582c14047c4233011941fb685a603d922a5c16d68a2705ab84f180fd4857a157d046e1eef0c5b456501249118c0444047f211f1165c04690238a15401fb68420454b8257809a404b904bb0286d1e8c87b2453b01484144e0c2e049b24ffd167e0c3e061f854000c70864805f7018a518fc869c432706a287bba2378131c287a19340d37189f04014565026a913568c17460b217e9097204e4020a21511131c085602630297d0c0884a10aed131404d5241204d5c100108028ffe07ff83fec0ffc0e57039603af81d7e078a03e481f280fb20fe607f383fdc0ff087984abd2153015340a9707ed25658102e84210ad081dc5146c0b2e045321ac91ace86a406a78351c0d740414423308fe89068dea85b7a28ac11ae13ff461f817090d2491891a4f0a2b042d84f182b0c2dbd193686504329219380ca20ca6034601a240d28057e02e1230fc58d41ac91ace86a406a78351c1bdc06c80200a16e1135489ab44c7826380b9884bc0829040045b7a3ff82a7e077145158553d0bcc05e402e121a450d248d264693a1a511934064e064f81944194c0cba0346019880d1206520aac04269128e155a040ba217c08b423ba10b608d708ed0400446b02518163688ea423b215f91174085b102f040045b7a4f180ac0885b042f8205d0c988c9e432923268193e0ca6069b834fc0d284baa080285b847ff028d828e6857a03f42520c299087ba4a0a223782a1e049246bba35e90d7c86a406a7835580d640d8e036a01b600db80d4e037c01c38114e84144807820ec088a041e04d3a2858142e0bbf02a221731174c0505149f0c3e061f818e10b848d3f464f8d268200a53dd0d4806b2036e0229d09300444020a235391a9e0e1a08078151114b431ea16de869e469fa3268193e0d2a0693017090bec1746080285b845650351c0da20dab06e381b981bdc0414445321590088808c606b32359d0d4c0d4f0356035fc0d7406c8047f2536c134e94d642ea017782e6416e109a40bbf021022e9c2e6416e1134e85d404bb0173113ee0bbb05df0286d15d68a7602d8893684d5210a4238c22990d648d67435a252980d480d4f0354850501aee06da070b81ae80d9006de06f581249201e047e423e226a9118c11c94497840a816d68b5614bf04014222012580828847c46a3a1a9035c410050d648d67435a21a901a9e06a906a3835681aee06da06f70385c0d7406c8036f037ac0924900f023f211f1125e08c608e4a2dad082886460a4422638098c297e0b7089a7442ba1750177c17321594091605ab822990d648d66435a21a900d4c06a9070b81bc01bd6100f02db245ec5b5c3ff8287e89160a37211b83dd43ff80f74852c045321ac90d4806c0083a84a28200a2b2828aa86a4035801ac81ad606b806c70229d08fc847c44d5a20ec08948b2e025c04688200a16e11a8e0dee0453235991ace86a606a781ad80d7406c8023f211f1135689aa4597020fc082884684264025dc2e643ff828768bc70a0a07ba85b7a316d1ffc0abe467ba19f1278c8c9a0327029b814ce0a2706870345c0d22069e035101ec1283a8469058f22c6d187c0c3f0623815f90c7085c242d002fac63f441a10d480d7702492231c08f890200d750544432305b08a09041a49ff410050b7088de083421a901a8e0d7706f701051092484440453a359d1a9e06c804d5a26a90978098f0b9913f5163d0d7709f321249118c0444023e2229d0d748d4f1acf0b6f434624f390c9c05e602f201a482e1448fc24943ff827d284f8027d079887ff039fd09f2399e08028d4706bb810510924898e04d521b210d928d4f03548359c1aec4f3e1bfe8701470321a901a9e0d5606bb81ae81ad4049248cc047c868ba1a311934064e069b834f8243486480c510b6f462da33dd19f68c9a032881a440d3c0d3a090d23178974c30590c8805b0483486f189d78f1f820022dbd157c8abf45e7810c0085c43be0bd013ac454b8f6e85b7a316d25ea8abe460d0306c19f68c4f43288d3a8453a1ac91acc86a40353035dc1afe09360925064e0d3906160b85056e455f21a050c9c19f2080285b8456501ac91acc8d67435a21a900d4c0d4f0354835b81aee06ca06cd81bc40d880d9a06fd01ae81bd6049242d822db90c880499049781829182c88fa42e9011c50bf4881f0206010a412fc04f1026c04e6845322b280d648d66435a21a900d4c06a906bb81bc41bf406de0249216c10c880646030521511149c17ea08028fff090884cb10a8a077c07d5a3ebc1f6e041003e7215e8154c1348451b03c990b244bd61bce9094092510684352035b81aee0e170249222991ace86b446a781aa40d7406de06f582dad125e049a023e231e90a888a5a08e305b646f5237ad1a9e06a9035d01ad08ccc3ffc26200fee03fc81e140f0c0faa07dfa15e8154c0592097a847740f2c90684352037b81c2e1314060b22fd815ce889a096b0f4e82dc217a80bd8173223a416e2080285b84971a12a812b4095b077d01e200f18077e42bd02a9825c80592083421a901aee0492497a81dd1134e86c846a78359c1bd408a7424c8b6b85b7a17a014540abe467ba33ed19340651034881a781a74121a4324018a10c528c3f061385c28517877889290305d182c8bea08c1a2fd80d480d7706f70385c09249255093992cc83008c7a845321ad10d5206de06f582dad09340c7a432285448948215e80b2412b142f404b051e5c8a36093aa4120204226aa204606de06f582dad09340c7a4300819140a888a36077381e480f32078e48ee82268573c100111fe8b6f462da2af919ee867c467da32680c9c06510683034381a2e069e0351034e815ce8570424e02a3c158c0b1e458da306c187c057e431c216800c2806480314a299c63f416e11f360efb03f003f181f7691d002e6217580bf01268463d23ced187e060103d2222680a5209e6093a83c9d179404c205dd213b11a5c8c9f19cd0a36081089ab820022dbd0b708a8e055302ab81df607e007e303eed23a28b6f462da2e680bf005c2463d23ced0d228d26463f83268193e06a1069f818e10b40061403240149063f416e1232e8bab23a305b8456502f1c247c9197459702e9c0b6c8de7437a237ad0d4806a60354835dc0dc006b40249215450888229e24728dee43520379c213e2dae2468120e4919a28bc154c3dae239616e2241c8511051783dad0af40592055f233dd19f68c9a032881a781a7408a6435a21aa41bd60b6b459f84235158c121a4324018a50c283dba16de8c5b490a018e118340c1b189f0c8f061f0628864d0d17820022dbd0a8c470a2418229a1a9e1aea080285b8456501ac91acc8d67435a21a900d4c0d4f0354835b81aee06ca03688385c0d880d9a06d5037e80e0806ba036f037ac09248b6b424c81268125e0544423e231e90c8a052e052d0182909b00471427e01748081805cc42fd218700bd404e64282097e85b7a34191a0e8c9a0327033dc0d240abe42f2017982e142ea82fd4473c0b9885fe18f505b845d503159190c31ea17ae05e90b9908f60497054483530359845342eac174e305e223e16da1ffe0a9608dd046910f0c919703c0a2a5c3bf410050b708fff02a503ead0f9c8a9703e8a2cb80b6c8de7437a237ad0d4806a60354835dc1bb406b402492229d092c462e1ffe118a455303efd232e0efb03f003f181f76854e054d90f3847f21258453c2cb80b6c8de7437a21a900d4c0d7703750376809248afe023202d1c587c458c83ec19380ca2068c0344815f858dc326833742b280d640ddf06f38229d16d685b6424c82cb82d341be11a9e424208008b6f42dc23ffc0b988fbf42ec017a80af4054c054d017090f2c8691434a23268194c0cf7032901585085c205e0800840145b7a16e11ffe0aca088d844801fdc07f903c2844882276060a460b217481f7e854c054d044fd0d4806b2037e0229d0bf484460222812491af48d4f06a701be0082885cc421081760877c16e11ffe0dee070f10fa87ff82fd80c020f4e444d041891a0e868443270327c19360d0f0349034680afc112a42c90fbf820022dbd16348b1b461f811b00b848a9e102f0fff054b8fbf85b5a408c6f5c1829182c85d20bf50aca088821a900d640ddf06f38427d114e849902d2a2cb82db43ffc1aee0dee070f012490932049a0453a1ad10d5206de06f5843d821fe864502a2228bc3dc416e11ffe060a460b217480b9885de0647229683dc42d1c21c010e321d7040045b7a2abc155c081742e121949194c1a520b70860a460b217480b9885de0647229687b5c19140a888a2f1ed70a9703c081f4421a88dff470321a901aac0d4706bb835a821264332216410ca436e21b790d4806a906bb81ad009248499114f10c5218f107a092509ae13751064213f06a41c2f05b8484fa1a901aee0dee070f01249093410b50305230590ba405cc42ef0323914b43dba0c8a054445178f6e8849a351d0d4806b206ef82dad0b6c8b2e0565016990932114a1594169a130c205e11fe8f8e03f8048a82dc22f9817ce182a159406b206ef8229d0932169a11fe8ffe03e483f9824542d1c5b7437fd0d4835de0802886604350414870d0c7a860b2191063d433dd0cf88c9a0327034180d020570456b22fd8838c1a490c9c341e0c8c1512096226ee1a9e1b221a0c8c9a19ef0c7a44532409470bc41a46bbc2a982b8c194840bc205d194c194a1aee0e170249216b063d42fa8305438191aac0d6a114d08ff473701cf0245437b90d4806b2114d04990925054c0553906083520385c63d42b9d159615d211fe8b6f482d012291fbe07f40b850b6f43e303e582e1416e120a48ab645ff02ef860b42b280ac8057645ab0c7a847fa3e5c1fd4122a11fe87c007e5048a8200a16e11a8e0dee081d01051083c04bc0453a17311ad485e206ab0381860b416e1099008a642e6235a90bac0d5607030c178200a16e1131c098f020a217310d548d560df50401426301051114c8d47435206b2836f21aa40d68229a0d908d4f06b388a6822284148200223fd1ffc07c903ec03f98102e848a464f2327c331423fd1ffe07c403f7048a87ff03ffc200c0fef03fc21fe80f8a0fde03248c7a87ff01928192e07fe03e503f9c1fee31ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20715 24810 == pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| pos 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| pos 126) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20715 24810 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [2, 4] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 8] (by decide))⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 3, 5] (by decide))⟩⟩, ⟨(m.upC 1 0 [0, 3, 9] (by decide)), ⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 18] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 36] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩, ⟨(m.upC 5 0 [1, 21, 37] (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.sepC 9 (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 1] (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 41] (by decide)), ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [14, 2, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩, ⟨(m.upC 11 1 [9, 3, 43] (by decide)), ⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [13, 14] (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), ⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩, ⟨(m.upC 12 0 [8, 28] (by decide)), ⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [4, 44] (by decide)), (m.upC 12 0 [28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 6, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.upC 17 1 [21, 1, 49] (by decide)), (m.upC 17 1 [25, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 29, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 29, 57] (by decide)), ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 26 1 [27, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), ⟨(m.upC 26 1 [18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 59] (by decide)), (m.upC 27 0 [31, 11, 59] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [27, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 63] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩, ⟨(m.upC 33 0 [37, 41, 1] (by decide)), ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 36 0 [37, 38, 52] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), ⟨(m.sepC 38 (by decide)), (m.upC 38 0 [36, 46, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 54] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 0 [34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 59] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [38, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), ⟨(m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 33] (by decide)), (m.upC 49 0 [48, 57, 17] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), ⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.upC 54 1 [50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), ⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 58 1 [62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 57, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.upC 59 0 [57, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩, ⟨(m.upC 60 0 [62, 52] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 44] (by decide)), ⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 0 (by decide))⟩⟩, ⟨(m.bitC 2 0 2 (by decide)), ⟨(m.bitC 3 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩, ⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 22 0 2 (by decide)), (m.bitC 23 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩, ⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 35 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 37 0 4 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 2 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 45 0 3 (by decide)), (m.bitC 46 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 50 0 2 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 1 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩⟩, ⟨(m.bitC 2 1 2 (by decide)), ⟨(m.bitC 2 1 3 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩, ⟨(m.bitC 9 1 1 (by decide)), ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩, ⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 12 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 1 (by decide)), ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩, ⟨(m.bitC 14 1 2 (by decide)), ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 22 1 2 (by decide)), (m.bitC 22 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 1 4 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 1 (by decide)), ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 26 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), ⟨(m.bitC 34 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 1 3 (by decide)), (m.bitC 38 1 4 (by decide))⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 46 1 0 (by decide))⟩, ⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 46 1 4 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩, ⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 1 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), ⟨(m.bitC 58 1 1 (by decide)), (m.bitC 58 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 1 (by decide))⟩, ⟨(m.bitC 59 1 2 (by decide)), ⟨(m.bitC 59 1 3 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩, ⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩, ⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 8 0 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 11 0 (by decide)), ⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 28 0 (by decide)), ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 1 35 0 (by decide))⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩, ⟨(m.pairC 4 1 44 0 (by decide)), ⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 21 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩, ⟨(m.pairC 8 1 16 1 (by decide)), ⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩, ⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 26 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 55 0 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 38 0 (by decide)), ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 1 (by decide)), ⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩, ⟨(m.pairC 11 0 56 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩, ⟨(m.pairC 16 0 28 1 (by decide)), ⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩, ⟨(m.pairC 21 0 56 0 (by decide)), ⟨(m.pairC 21 0 56 1 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩, ⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩, ⟨(m.pairC 25 0 26 0 (by decide)), ⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 32 1 (by decide)), ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩, ⟨(m.pairC 25 0 56 1 (by decide)), ⟨(m.pairC 26 0 28 0 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 0 (by decide)), ⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩, ⟨(m.pairC 26 0 55 0 (by decide)), ⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 26 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩, ⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| pos 126)) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) (b125 : f 125 = true) (b126 : f 126 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 54, 65, 77, 87, 121, 142, 155, 193, 200, 214, 251, 252] := by
    by_contra hno
    have : (pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 ||| neg 125 ||| pos 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 251/2=125 by decide, show 251%2=1 by decide] at ek; simp [b125] at ek
  · rw [show 252/2=126 by decide, show 252%2=0 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b125 : assign p 125 = true := by
    rw [show (125 : Nat) = CertH5.slot 60 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b126 : assign p 126 = false := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, false, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b8 b27 b32 b38 b43 b60 b71 b77 b96 b100 b107 b125 b126

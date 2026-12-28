import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 18143619768329) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283)))))) (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479)))))) (.fork (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59927477723179) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 103915460059277) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))) (.fork (.fork (leaf 64324987412501) (leaf 64325524299813)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))) (.fork (.fork (leaf 134702859460787) (leaf 99517816152213)) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757)))))) (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015642841255) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926090784102505085681668)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 44535120453641)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))))) (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132727140421)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130306155323533)))) (.fork (.fork (leaf 130306960629957) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 52232238784583)) (.fork (leaf 52232238784527) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (leaf 140848787191137255437123730)) (.fork (leaf 1761367) (.fork (leaf 65426915254343) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804653068439)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789603))) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 15772442819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 64328477483107) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 57731273482279) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 67627280851043) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 140203773452463)) (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 70926084186193) (leaf 62129722499121))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028021) (leaf 139104664461493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 113038991888536552793096246)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440393785)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8523833451) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 141304358985951) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227337)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4210959))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4342047)) (.fork (leaf 4325665) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4342103) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4292991) (leaf 4358527)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687)))) (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))))) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4489661)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4407763)) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4489695) (leaf 4522463)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4407783)) (.fork (leaf 4473321) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1335443)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 11677425710) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (leaf 116559910174766) (.fork (leaf 14698266670) (leaf 123156980039726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 15772254284))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 117661971955796) (leaf 14698578004)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30c9064989b242f861f6b0675835cc11e6098b04a585e2c2bb225b09364c214c12a60ae3050d85dcc2bd53cc9840082a4c5e92081b04e085bcc429130c98bf5823cc19d629b097a4c2a4c157a0beb0bb982daa56931709042982a24152a175112d88254a4a9317091e988262252931f0d1f888288a42930a0b0f044f9262ee608aa9724c2fcc3bd631b105494e9263ffe0ab10af682f943fa53c499cf8886c258932ba104a94d12612961e789224c35cc3ed538498ef58206c1ae616f30b058282c73113789840085c242d020a310b1885a241b6e087714b84d626406236311cc4ce0c43c1129898fce87cf4167a3e8985498ba2657220a229b44c324c16fa1deb06b985daa65130c01137082e6c1b360d410428820c411b616db0b4d87e6c2f4e09c7157049c263d36099b05ed4ac261b0a17249984c29c47a11230985718324a7a13167105714b4261ae61ff29a84cf58415b525098450829e2721316950be187dac15d60d7306798582c10563a099c1887752541317e504c44c826194609529104c5a6c11b53c0990f08336a581337b10b054d0262f862b9105494e02610e209889404c2e6c1b3530098b848782c3d1609890458858624fe32c010b9a4efc62ee61e4b045c4cfc62e120a950b2a8262419921fd292f8cb3c473e31f9d04298324c1526097d0631859e412960d4b06b985dcc7b620a1b12e84b3c610a61deb0bf5835cc11e6094b060d833ac3cf217c30b4a8edc62c86095295b8c214c12e61f7306b9823cc3bd63db10b0d8f74252e33e3105044c5c612a60c630f994f9c61b021fb104c44d9c674e217c29338c35cc18353a71842987dac19d60d7304798306c2fd6095306318324a50e31e290f3c4c1c61b020c711fd8c7cc413112fb184b98dec61ae63db093d8cf6c41ae6160b1c18895442c113db18fb585f0a5b63169510d84d6c6188617c292d8c25e42cc6165894d8cd5443f3931b1855182ac243631f9d0f3c8252c1a960d730bb987dac3bd6166b1ea84f2c615260d3d0f6e4d2c63f3a0853069e8228c7e6209529058c29441a913f318b4a85f0c3cf21f6b06b98252a566308f306758b8c246630a1b04a94f4c63f3a160b0485835cc11e61f6b0ef5879ac7aa13e319b188e7425c63082d06114d8c610a61ff304058282c1ae608f30b798306c19d6081b11e84e0c62e1208690fd482622406308530b058342c1ae616f30fb5877ac123623d18be18f74619260a9306318974613a609529ce8c7e743fe637910fce8282c4aa216f3069e8206c15252ad18b848214c11920cc90eea85a5412a608a316084a34610021e6105b0836027ea31f9d04b982bcc1ae616f30fb5877ac1ad63d51854987b746aa30d3d0be149546101608f3067585f0a62a308a304a94854611e61e6a9f28c2174177a1fbd0f19499461a8217a10bbc4a94610ba0a39067e82f6278a308010fb985e2c6a420d809c28c29ac3db92851842e82dd43e321f4d0b5e828e26f231edd13c8c35cc14d53b918be18ae466a2217ea99c8c798c3db92391867987e2a7b230d730b654b6462db634110fcd82fb4532309c70bce4c64613420d0890c8c2e6c1a760d489748c2e6c187536918f5087f424d230c530f1d85cec2d360c5b0b0382b1c14ce17350bce82e7417da3ee09048c5c347e230ceb0479824aa6e230d4104688cc4276231edd04218288a66230ae10fe848c462bb20a230bc58d44611e60cea9288c8d041a9139118629834ec120e1ec7043389b841a920b9d06d487c742e6a16330b694f046120e17349608c7e0c3fa5341186298236c2db6169b0fcd878ec2f4e09c706a485b4c3e3a0b9c95f0c2e6c15b533e1842a85b4a47c30c01042e87ad41b6a179f0bf685e746f42174c90f0c266c108d3ee18f5985b4a5dc30b9b0f634db863e3a16d29370c7b1c10ce2ae1960085e7265c3085d0be38269c2c7a34e185c987df43f2538e186008217419d209e70f6b8323c2c9e0d7705fc8284450820bd91eb0c2e6c3f752d618b8482b242d921fd29cb0c7c54154a1dc498b0c2f8c17263e618600821742d4e0da70b4d87e6c15361dc7043d858f443821f59061c8a18615c20be106a04818610a622c113108288a6f432521042349e862ee60d4b053c4ae863cd608f30b0d48e862d360ac69ed0c3004158e3cc10b4d87b843fc2292098d0c7e7410a6097319508e8826d431f9d04298582c484232a186b98260c75013ca1842e85af43b7a1f929250c5a5414f138a18515858ac1ae617730fb58286c458231209390c2dc418aa0ba89590c2004680217089190c23cc3ee53d218fc6826325a43098d04e64d486153209d89290c266c2d8d392184cd85bea52430a9b06a04c4863f3a08530fe18308c130626218bd98254a7443085304b987dcc1ae608f30fb58586c6f81242184298582c1a160d730b7987dac123637c191608254c2f660c2295e0c87042fb133c18b34825a41a913dc18fed830ec2d360b9b0bd387b1c63832c0105ce4870610ba0c830b81858f26d831709042985a2412a52ac18bd987e0c144522c185d98308a7983085d056387b1c2d360b9b054d8771c18761fbb0b1e82c242e063141061c4ad062ee608ea99a0c790c3f8523418b4d878ea7a831edd06c0835ac2de60af29ca0c35cc3bd60c9298a0c300410ba08d9067e8350410420a389d20c2f242f392a418f81830e2648308430fe1489062d360b9b054d830ec1a821f7106844a10610ce2c011ac04810618020c3b0fdd8ae041612082105ec4ae0618020d9b061d835042ee20d089ac0c2b6c1a761ec714c0c20c43fa20b9d0bce826a43f920d489340c5a6c15353a818fb587f0a550315bd05ec4ca061b4a09030aec4f20617ca0ca50eea4d20618020d9b061d83424161217711f80c26c41a812f018b4a825e26e0316430ff285ae27603175906a04ac061802085d058c85c642c7a1dc70be38209c2d360b9b062d8236c1a76085b0fe88e8061a9208d106a04c8063e2a1e550ffc87c125803300106294d0061b0209890fb9823cc121530018639859cc2da5) (ReplayFast.packedGroup 6 0x2b558b9e87b7266ab17350b038341c2d361f9b13b285b6c1061295584c48e0c418e216089f2ac7e2c4e2a16089b2ac7e7414061ffd0f6e4a9563e1608a8992ac300410ba0ce9057482f6268ab38951338878aa70ab16d3142ac7fb45f29305591908586a40ab24490b054fe562f220c2897cac227413393795862982a6c1b36169b05cd8599c10ce381896cac27ec552a0be306924e656193a0d2d05564c6566ff21e8690cac580c3db93e9585fe85e4a5d2b0b9b04334da5611da176d0b7b4ea563ee60d80954ac776c13f60af104924f2561802085d067487ba410893895842982ecc4c41309586b985c6a412b0853046d82eec662937158fd8836024e2b0cf306054ec5612b21778958ac5bd41b0133158fe8820c418720a3904a887a4479c9391586a482b443fa131158f41830e2422b169505318324c3bd617eb06b9823cc2c161fcb1d044f056113a0d9c960ac29442e993415942082234702b0b9b04c34a0561ac2166113b48adc41b012fe5858e85b4a6fcb1e43051149f96105a0cf512f28308a67cb0c530fc985e4c106635e5865985b4a4bcb1f6b06b982cac19562d2090f2c314c3fa20ba90b6d87c743f3616d30683858542e693ce584f4832645e02370104a94e39611e617eb06494c396161220e597488a1027ecb17190b1e4bd9618b608269bb2c35cc2c952765860082a6c3c76336586a085e441a913d658422829142e320ba292b2c30043d3616fb06a085f04178208449732c21741a921e3b049d85a6c13361fdb05dd857ec12120bd9061c8361456021f7d0b924fe9610ba1fd1046d82b6c2d360b9b0f2d8321c3f760c61061c823f4101939a586d18250c3c6531a586008236c15b6169b05cd82a6c3c760c3b06a085e44178222249652c5cd42f2a16d29252c300418a60831046d8336c15b616db0b4d8266c17361f9b054d878ec2f4e1f3b061d8341c1a822c0104d8824241ae20d49050a85cd4185217951912c7fb42da522258484835c41a912c25856883654484b0d49050a85cd2504b0c01042e87b0c1b360c3b0fdd87bec144e0d41058c826c414722a5105ec824243d060a250f5e85912438b0b9b056d820c25d8b1f6d0eef4db163cca38e09362c7f6c2d3609fa9562c20044a121e789162c7e7410a609830be14d316179a1fcd04c64e3162fd215d89462c23ac2ee608ab0fd5877b42c9937458aec89d1611e6178a9da2c824414452b45851c8a944468b0a830b1e4f5163f3609c696a2c5fb45b2135458bac85c6417b13945860085e9c10ce169b05cd8236c1b3608311d22c21441a812a45840085c246bf217a906aa89fe4770a0a810b8887c4418ae3f859a24835cc3bd63c4893c2c7c0c2c793b859c188582c3c16090b0685835cc2ee608f30b79878ac3ed61deb0555879ac12360c9305498a6c410021f9d042987ffc2f86098304e98254c12660c631160834cc14c61edd0be68317c116a0cb5055a827bc14be1e5f05af8337c161a099f04b68314c3c860b9f05e68254417f21e110fe88236c2db6169b0fcd85e9c138e2c010b6982fb42f3937f98b4d85e9a4ff308010fce87da411d20ae71c1889e843c1535f9840087e745df21e010b80825742eba3618977cc7e7410a6347918bc8ede47f720b83052e835742f863e590fb5833ac1ae608f30405858243c121f31132c4ede6100217090b8887c4418ae0a0106808fea46c323b911cf84c5e6100217090fce8214c13063fb90b8887c4414020d011fd4897c46c313479840087e7412021f010f2e82d745bd13fb9840085c247c6216090f0489ce43e6208b10fa4823247f523e5915b88360419420aa11b448318c49722ab906b98b2e2557308530ef582a4c13a63468965cc214c18363b70925cc5f0c11d60ceb0bb9823cc3d163c510b0c884e24e73080104298e36467b23639140c8e42412a63c5915f482b04138221398b5c85f0c5c732b410f254d8e6100217090fce859543fca2c091b388bec4131224290f14821c418e20d81069c8570457921edd0be18912414d533d9862182ce45bb13dd9858282a4a5bb317090fce8214c50323f5906b98582c12960a6b0b8d826243dba0a950f14834a42c86097904a9825f43e6538d99b2c8cd6450322e591facc214c17961deb0eea82a4c2d2a25d099acc7e7410a617d3132c835cc2dd61deb054982c141a7a16a29f2ccae644ed12e5986b9899626cb337b1132cc5c242c16094b04c482a5450e13c598549877ac17d617eb06b985dcc11e6160b058d87f2c67e21dd493ccc20043d02378895ccc20043f3a08530b8087c04453209830b2985f0c3ed60ceb06b9823cc13d6080b0bf58582466120c92914cc20043f3a1edd1f18829ac2cd6160906b985dcc19421671053887c843bd60d4b0af58bc0446113d19930c8288a5a3308530549877ac17d60d730bb98306c16362e198fe98254a6c33178f16f44986677e208ea9d0cc2bec2df6169b04cd878ec2f4e1e0719e089fc270331e330b694a0662e120c1b048d835cc2de60bcb06858a9a277d30a9504c44afa610a61dd306518c5a415612de9840085c243f3a085317b482a042e221f11062b822243dba3e3116d8829ac3cd61e0906b9823cc17e61deb0b0d82a4c12a60ca305584bda63f3e27689bb4c274c2f852769840087e7410a60d8104b98fd441ae609831ed8495a62fca1dd49cb4c7f34173d29699104820c262d3170905f985fcc1ae617730b0585f2c54d30989054a8775244d30989059c85d443cf134698ff985bac3c1208b10b514c1a6100231a106c04fea63f3a0c5d052e859743cba095d1bc48e7447ea216090f048eca4100217090680859c414e2242904648c2a415261deb05f585fac1ae6177304798306c16361fcb15684c2a63f3a08a3069e8c324721226c906494eca61002170906c085c443e22088916d88b8a4154634b105588306c1ae60bf29714c214c15261deb0bf5835cc11e60c1b06758254c3f0617c29214c20041a021fb112a44c0a615360d9b0b4d82e6c158e086718e04ef264ce2095295e4cf3241146)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacb0fd582c6c3f960ceb04f9834ac141616850458832c41312089504388f2042f8a160904b18840c116a0cb50f8082384121a0c2d0ee18e92242071f9d0f6e87e0c5e922d191d24831341785320384b68777a44071ff30ef582a4c19260905046283022500708530b058242c1a160d73047985bcc3bd61f4b048d82a4c19261ff91afec328c459925fd8fce8214c3eba098306c1835742ca6176f04d7893f479fa1ed516048e0c279fb3d7d0ba28231451f924fd8baa85814681128fd97be8241415263f7d93be85faa5efb0c09040589df611e61fcb0f7c8775266fb27f50b8e8c0a27afb1fff0649877ac2fd60d730479825cc3be616cb0515832ac10d60ceb116285be412aa17c50438829c43ce2252d068e87d447f79207d8f7c886f27f7b28d10afa82f326f7b15c10f0449ef63e6209c90ba087822677b1f9d04298242c1a1608f30b79879ac123631bd98a887b72437b17090429880f46bba0a531c1e831bc125e293d06b98582c14d638311e9e82fac2fd61773047982b2c3f9615e50f828775411621e9504c44f4f63f3a0a93064982a8c18c61edc949ec7e7410a60bcb0ef582a4c19260aa305998318c3dba1e6b04798242c7062243d8af287752707b0c950b318e5044d99203d916285dbc135e1f6b0475835cc2ee623ed05658779411621f049aeec20043f3a08531fce835cc12e6160b0b65829ac1836383104a98dd34125e172f11f6820547cba1edd04b18324c178a0beb0bf58206c14e21773047985bcc1b02170b06758282c3e621e090ba08272417a617c29f2ec20042e1208a30fc182a4c5e922d1905f58a624189a0cc90bb98e124185628d10660831d27f3b08530ff98332c17961f6b0ef582a4c1926359d04e98f6c26b3b170904298254c1436161b0f0d8246c2ee608f3067985bcc3d960aab0fa5879ac3e560d0b1c188f07413123b1d04978c8743bca08b1190087752763b25690f8a8e472663b1f9d0b478243c161e351d85518258c3db9391d8b848f0741312321d150e877542d8a0c090458832ba543b26ed06574c8767c5a1de504974f0762e121f9d19ba831bc125e0aa30f6e879f4184615e50eea87ca4165234c495f6c7fb43c6533ed8b318324a47db17090b0585b2c66ea098892f6c581c4d0229ed94308300263db0c5304838219c5f9a17349b76c581c2e6926ed8b84859543bca26cd04c4835cc10e21ff30ef58f764181128ed8f82822c4131120ed8b69831542e692f6d8eea820ac19e60aeb06114adb65d9a160a99b6cdf3410a5236d842985f4c3ba63e889ab6c324c4adb2b9106114e5b619f217790b7e82b0a42db17091a3485824125209889336ce1b418013a6d9c1885fc42c163f8d0f824f1b610a6094b060d8ee3248db1e431e8c4e1b63fa2083106688e91240db09531fd6cbb3418352fad842e8314c182a1e191a5687e5410aa0d9506a4878ec1a76173b0b4d82e6c18b60bbb057d823ec2f8e0a671528830142da6163d06d183112695b085d0b9a8e8642c0e09070b4d82e6c3ef61dc70fdd82f6454a20a3904ac858f4180a1ebd0622494b62e121deb1c24835cc11622f349f16c214c12a60c1b050d835cc2ee60bcb0ee5826543ba92c2d842e87eec2f8e2b449c16c33441a81282d8fca82b442e6a2b0d0fe84bf36122a16d29be6c7dac3bd60a2304e982a4a679b0c010ff087b841a812dcd86b98590c3ed60a229ce6c219c539b322513704c7361052173490e6cad342f153ecd8f9d830a25d9b0d730fb58308a4d9b08530b658306c2b8a22cd8b318254a799b0c53041483454499b2fe504ce4e33617360d3a9466c5ac41a8130cd856d834ec72293f4d8b9a858542da5374d86518be346c9a0a9295a6c23cc19d60c2291a6c5e9c10ce0a670b4d82e6c18b608db06cd85cec74993e4d854982a146c9b0beb0bb982b2a749b0c010fe8820c419a20ad119b24b1361a120b091226c30043fa2083104d082f041a813f8d86b98332a5f1b09a5065182f9411093b8d92508254a571b165104184ce362db63d450bce4f63618020d090584825c47e01398d84a98a63657421edc98c6c314c120e1ec70b9a858cc1b39268d867a8b432751b1e2106a04aa363c061dde9946c2144119a3c0904184b2361b1a08cc9a46c7e8c65c1248d9c8882e6c18760d090b5482aa4173a17350ae38316c160d2b0d868387e6c2db5230d86b187cb27a1b16a905ce4b436121a2b3104954943610ba088d047e87a32621b2b711fa84843615360d9b0b4d82e6c3fb60ac7069d82c24626a179c9e06c2c245d2226e09a06c30043eda0b09068482e7418421ef10456822326feb099b0bdd49fd618a60d9b181482e6c163a0d3b043389b84644a0d489cfaca054100129f5840085d84696921f58bfc857127deb34d5176a4bbd6438233e49b7ac7f6c1876163b0b4d82e6c18b61dc70bd387b1c174e2dd49c7ac7a1c130e0d870b4d82e6c3f361dc70bd387b1c1b4e2dd499bac21c4112a09c49ebac30041a921e3b069d85a6c17361edb057d8366c1a820db11e4a499d62c16090b06b9823cc17161e6b176a8576268eb1643045c491d62c3638949c3ac263c2d060c01042e833a415d2098f041c85db4576b0bbb0fdd821ec2d360b9b0fcd85e9c3d8e26e106d3884d2436b1f9d0b3e829625d6b0c431c284dad6472215d8935ac217410b63e35062d8220c160608270b1e4d2d612c20d80925ac7f943ba938b584008360411c220b584b9835cc3de52f358b05826226e6b1f9d04298788c124615c4999ac2a6c1b36169b05cd87f6c1a7626e105848c4d617920d48909accf9417393e35854d8366c6052169b05cd85a9c10ce33e513704f0d6169616cb0bfc82712486b08010b35825ac1ad61773067985bcc3d9608cb0579836042ff20a7104e24f7563f5a16be96eac21742eda179d05ce8cf9463ab0b030441858f27dab0c430f6e4bb563f3a080310ca49b562e120a6b0f35835cc11e61ff304858a55269ab16f306b54935610a60a6b0f35835cc11e61f6b0b0d88b0476e220609daac77a41b01) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f4106048331475b7087115048775265b7085311c98936c12a60c95121e4936e79020d451ba64a36e10021ed50baa8cd6c14022393044287d146ba6160899adc20042e1208530fff8360468b61f410604821c43ce209890fa88a08c78b60953068e82f4c698a0bc29e2dc214c14a6305a9a2dc5c24709216090f988e02260b708010b8487ffc3e820c090438826243ea2282304f687f341786084d04e64966e3f3a1edd174d85be413f21ed513194ba6e10020853056c88c6c7062263306cc89da43e2a3fb90660877543e820abd060487e0c16721ec504a98b6c445820acd0f9948c6e10021709042985c443e220d0111c9829645b621f1515228254c79020be50bf885a1264370c43065c4886e100217090518878c478a5241b8f7c8a62c3e6e2bea980dc7f34166d201b8ff98282c1ae616f318258206c67d92beb84008f4ac73d622c51bc5833ac164237449cf5c20045cd6216b19b588bac7062090b133a823cc16420d611d4a48bae100238eb0590832847caa15d89c75cfdac1ae60b8b1cfa8ca027ed7080104b98262c1b021e5906b08bbe266d708010fce825f456e209990649836043fd60d611b5a485ae3fce17a505f34b9ae100217090fce8214c19460aa310a98934c65020b2106b088cac3ff22b2b1755825f41afa2b710649836043bd617eb0b88822441ae608f306558306c3f960953121e85ccc17992eab840085c243f3a08530f6e859ac3cd60d6b0bb9823cc2de60d8b0b0d82bcc3cb2095306c085a542e221f1110d84acae3eaa17f10f8248cae7a4608529e95c5a643d32378b18958328c49a627b29895c20042e1223cb06aa87d5410d21fa91415835cc1716328106b08ac8416221f1119e54a0ae169616cb182585fe42cc60c930ee287fac17e236b499e5c592c3e7123cb840085c243f3a085319a582c443e220a0104448a32c19261ec50b3182b1460960d730ff982f2c18121dd517248774c731928cb8fce877ac17d60d730bb9829ac3c961edd069e832e26697080110a58324c3bd61feb06b9833cc12e61f8b12c54852e100208530f628598c158a304b06b987fcc179616090eea835843ba60d81182a8254a60971f9d0429829ac183631bc9bc5c200418ae22c50fb5833ac1ae608f304b985e2c4b170d8106b08ca0253173df311c98cf4c58a6268b0532826ba4d171f9d1c458e0c42c160d730ef58324c12fa166319de4e22e10021f9d1d05825f43d8a16631e858f8c41b322ef913b487d0418113d0b840087e7410a624330451834f412a627b1050d82c842ee60d8b052c4e82e10a60c930ef585fac1ae608f30b0582d2c2d960c1b0fe5833ac2ff23bf3064a8dda412a53bf38b84877543b8a087115044f7ce3f3a0853065182a8c616624d313d98adcc71e6097d0649877ac2fd62ed306b9823cc18361fcb1a79c254c2d2a243c9c79c20043f3a1edd0b3585dcc1b160c590b2c82c8457312b73840087e741aaa1f5517d98f1cc1ae61deb0649825f43dba166b0f3585dcc11e60d8b0485859641a0238309e39c20042e12160b04c58e0c42e221f1106808d12410b12fb3840088acc2e1127b3840085c2410a630a304a9832542cc60c930ef582fac2fd60d730bb9823cc2c161e4b0fe5857943baa2cb31159c28c43c621f049659c20042e1224b39c1882c443e221f389859c315c1b6e22c50fd287dac19d60aeb0bb7835cc11e60cf30b058202c2fd6082b1c188324c158a1ec51719c7754160a0c089319c20043bd6081b06b985bcc13160a0b166982962486708010fce825f43d8a1edd0535859ac1ae617730ff98362c7ba533d38fd282994125d3dd3852c82c842c1135d3840085c241b0208e10b8882244105a09cc9769c20043bd6081b06b985bcc13160a0b042c8b34e16420ca10b044934e10a60ccb0565835cc2ee60a6b060d82fac5c452753840085c2468a61e810f18836dc44a62c530fd28775c707a30a31b604854e10a60b8b0fc5835cc19e60a6b060d87fac5c4522539ba68b14a78a73e4d1629c299413ad3453840085c247f860a810b888224418ae0a01068082224191223231ec988e4e14ca0be69ec9c7e7410a61fff1d118988c614632e305298dd3419460be50549877ac17d617eb0ff58206c1ae617730479833cc2de616cb0515832ac10d60a6b0bf982b2c3f560b1b0fe5833ac13e60a0b0b428ef8c12aa261306b18258c1a3a24130f6e4984e3ffe17c50f388347458261dc30ae64b04e74921fcd05e14904e3f3a0c5d0fc18bd245a323a490bda831342bea1ecc9df1cd78c3f062ac117a48b464189a3a489af1c7e743dba09631d7187754168a160906118da243c1a08e09d71c35542be217c49971c7e7410a609530b318e0f4192a0c930ef582fac2fd61feb040d835cc2ee608f3067985bcc2d960a2b0655829ac2e360acb061587f2c19d609f306958282c2f8a1e71103187d543daa15f10b4282a8c3dba36890f9983334184520638fce88a8c5d460c5d121e85d542d0a1df11cd182f0c5e92082d0fe6831d273471f9d0ee182cf4139a1f0d0afa4ba8e3f3a1edd1b4487ccc199a32a38f7c8308a45471f9d0551824143dba1e091b4482bd411c130a38fce8306c2c360d730479877ac3cd60a931a8e8324a46471fa50ff34f48e16961f4b0465835cc11e60cf30ef58586c12d62e239e9e8254a6c4723a10f1d4988e13f21ed89d11c214c17161f8b06b9833cc18361feb1211c2a4c6bfa0c929411c9ef410013023863785e942e5d3fc38fce8214c15b21fa50532881f44bfa3cc3049785cbc2ff20b4b0fa58232c1ae608f30679877ac2c36096b05498324c12c6166318de4f30e2e1228031c188b50c2c0a0a050ef282a4c13121deb040d835cc2de60b4b050587fe410e20c0896a1cc90c62861663064a8fdf419253143863787fe4169608cb06b9833cc3bd6096b1e9e4c90e10a63f830ffc82d2c3e960d730479877ac2c36320905494fe0e100217090fce8214c44060d730b65829ac18360953065182a4c17d617eb0ff58206c2ee608f3067985bcc2fe6) (ReplayFast.packedGroup 6 0x1e4b049585fac121a0c93054985c84117a0d810ba0884e47e9e2b490bf2895227e9f1639190d4bd3e2e121fff0f64877b2769f1f9d04298254c66da0d7305358c12c3dba0a9315c88ab02629f1f9d060d8586c1ae608f30fb5877ac3cd63cb105114893e2e8208c10b5c4b13e6b022e9106844913e13a616a29c27c310c4271284f8f2585ae2609f0801061187dac1ae60973065583604124209cc99c7c22a41311238f8fce8214c3dba167505be8784c18c60953052187f4c2f1a09cc9b47c254c3f3a0c1b0b0d835cc11e61f6b0f358ec42691f085d0f6187c74135231ed0f1c8e5b27e1f16a506494bc3e3d321edc9b87c217418a60d23059182e4a661f0b930bc987af43f452d0f90e0828e26a1f3a4105844943e2b921fc9058485e745dc20c3a9f07c25943cca0a0e9b07c314c1aa61fed1e0a4a83e10ba1fdd041e877fc3fee1e7304768d60417360d9b061d834241612244d10fb8236c2db6169b0fcd878ec138e3d0d06a4497de11da09f69cfbc32a41a9129f784768e38263ef0cf5147b487de2b9235869f7bc314c469a33e1145b49bde18a608db0b6d85a6c3f361e3b0bd38341c41da0d489c7bc587412a528f796bb89a3261ef169b046d891327eef30e5068487724489a3b77862985b6c68221f9b0b198a6425aef345504864d5de15361e3b1d004e5de1802085d046d82b6c2d360b9b054d8771c3f760c39051c8346412322c778b1e823641a8124779a84820c270ef0c6d0bd6857da60ef2449060d481de116a0cb504864bede3cc6304a9bdbc7e743c863d190511822f46f221f6a9edbc7e7410a616230f1182ffc11261fb31744486de10021f9d0bb4823a4199e0d8f041687ecc3c06246c9e5bc20042e1216b9045c82c442c7128b7941685cd466aa0d07066887e6c5b0d2737856389a0462cd2b378fa38f4dc13361e9a9e9bc5d1c3e8e169b04cd8236c12763a4c989bc5e745dea0b9c9f1bc2fb42f3a0ac704e385a6c3f361e3b0b6d87f4410620ad11058490de3f460b929c1bc2e6c3f763254981bc5e9c14ce169b062d8236c158e173b14c04af5e2eda1fbe99ebc7e744bae0a93064982a8c672125d7936b87e7273af1663043887c4c181209050ee24bb5e3f3a3d3d136bc300c2ffa1edc956bce8ec19ad32d7990185afa45af170904298775441ae0953064a87a543ff228ec906bc328c5f1a1f130ba287fe24eaf08010b8485c443e221e7891abc2eec64a93d5798338c29c42ad35578b2182ae411721fe916b082e4242af232b126982f3c10a63a670fe6820b4662e0d730b058306c6f0e095305f585fac3fd6081b0bb9823cc19e616f30b8587eac3f960ceb04f98282c2f8624970b4b827dc706221978b8487ffc2bca1dd5064a87a543ff2098904f6822c4139217390f824925e100217090518858c43c62160105808335c74760a091a0b8acaa662f08010b8487bcc3fe6164b05e5877ac15260c93055185794482e23e70518858c42c020b01066b8becc141234178af482382482f08010b8482c443e2216e7068b87c5c192e1f391233827a417362c2c91f3c5c243f3a085304fb8dd9c12a60a1b0b0d8786c123630a30bb9823cc19e616f30555879ac3e560d0b0f6e8263470621e7d0eea8f8b43e520b2905e64dd9e10a63d3d0599879ac3baa08f304858e0c25acf08011c24858244a5a0cb11b8a4c59e158e09c70b4d87e6c3c7616db1d264e99e5d9a256d1bc34c99e2e121655064a87a545a4d3467868a8afb248cf0adb18668a19e14a208309833cf8c4621a0ad91dd34be9e16960acb0fe58ec9a774f08010b848a29c110217110f88828041a0208e715228ca9c5d4e0d7310234ba9e10a6094b060d8254c2d2a1e789953c328c152617eb0ff5823cc19e60ceb14234a29e524e30a7865182a4c2fd608f306758590c2f853b278b848e0c43baa1f15054a8b49e3ff20989045883212724f0d190b1e4a49e49a63d4704fb8f89e548a2227055182a4c2fd608f306758d6c2444f20c706498de1c1ae61ef3058582f2c2f561f6b0611820043f3a08530fff87f3413da15e512638254c1436161b048d85dcc11e616f30555879ac1a161edd1c18879f4503228231ae9822c4698f0d2106044931e2d2a0c630eea8f4c4706120c78429877ac2fd60d7304798582c18361fcb1c188d3ca7a8f08010b8487e743c62160105808335c4f323a3b0faa8acac570e08bd1023835cc14d637870f6e87fac74e20cf31423cb8c413e608e09023c7bcc3ed62e3104704de1e10a60a6b060d8b88a570f08010b84828c43c620c8496c3c5b6c3fa1358785e48ce34106139878600828e4187217c11d804fa1e134a0c929743c7e741836161b06b9823cc3ed61e6b15aa85f0a590f1709042987d943ff13887840087e7410a627531a3d8245c186e0d5f0f8082d74500e1f550f6a8e0c42c16090b0685835cc11e616f30ef587d2c12360a9306498d01c2cc609530651829942e5d3407981187fe474da3b849403c801c3f4a0c6e9003ca5ec53f60a930ef585fac1ae608f304c587f2c15b20a59053287c54487a172e94fdc2b6475f531fb93368336c5b22099b0bf6829447d993afb853285cbc1946337b0f8a8c3ec192617eb047987f2c487930fb84298598c3d8a0953060d835cc3fe60bcb17194cdee10a60a5913198362c192617730b3188cc252f708530b7c827e414b2263306c58299415260c930bb985cbc2cc60a1b19044d1ee3f3a241b0549877ac17d617eb0ff58206c1ae617730479833cc2de609730ef98582c13160b4b0595832ac10d60a6b060d85c6c2e161e4b056587eac16d61fcb0675827cc1416273b062b836dc1aba22c51c1885be413f22632939dcff6c78763a3b0ffc8b4ec4646253a969dc5be413f22ed2929dc20044c7633d317698f93419623fb90590836024c77336b11754e8ee100217090518858c418113c3b8faa8a0ec5f661dd70bd28275a50771ff91c188221442d53fdb840085c243f3a221b12cd87a641afa0b990fcc8a36c73b61f5512594e76e10021709196d8360468b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801060087e7410ba0a7d0f3e95a042c7a3baf048683604176a1e2113b2835043e321620a3d0c20043f3a0853062982e54164a1f250b9a82014193209e50b0a85b4c126609530b218288c3ed608eb0675835cc2ee608f30655829ac2ed60c2b058d824ac3dba1e7d19af95a04121a170d06c082484471d72a18fce962847f9d62a185cd8241c10ce2ca4ae50d9e043c7d6ca19a1f829ba99430c5306a98a152a9430d710bb88cffa89430c150f0c82112b1430c01042e8214c18a60a7d061187dac11d60d730bb982d2c1596678135e085d8c11c6096304a9878fc3cfe1ed33d1082dc43ee24821123f82c242da61fdb041d830ec163a169b04cd82e6c15361e3b0ee38296c3d8e0d4106a4858f4133a1f1906ba87f242c417a2186008217418a60d090fed828ec2d361f9b054d8591c3b8e17a7043d858f42da60a833d20828e4d0431f1906a05208618020c5305b887dc4bd82247f06a085b4c15360d9b058e85a6c17360ac7069d96502d7831ff9042999e04f9821e3f05779bb0416120d090478835c43cfe0b6304a987b4ce3820b9b2f608ae02e3830c53069d8241c10ce69410b6957b06be820c00b760c300410ba1fdb051d85a6c3f360a9b0ee3821ec2c7a0a83051c830e43e323b00be60c217410a61e6306318254c3da6744130a09a304fc820d08b460c30049682774104b785dc41ae20d412fa0c20842d62219116165dd0618023bff0fb8834ec1a820b9b04108b0b296830c53054d8366c2d360b9b0b0382b1c1a7608670b699a50412de0b1d05b896506626a099cb4a0c35c42f2a0d490ee485cd2c283085d05849f9063fb60a3b0b4d87e6c15361dc7043d9a9042c797a41858e82fd41b596a41860082a0c14720c3904f487c642e322f8d06a085d64125d744186008314c14de0bdf0478834243fb6169b04fd8321c2c8e17a70b6982c742f2a0dad0f9282184181967818b068d0fa8f0308533c808c9fc12a61ed33b8098c04bb024a80a1c0c2e6c1b36244caec0d1204eb025d0106845d606180217a104b88352417921dc920c082e6c3f7617c730c0c87041871418186298241c3d8e08670b9a8fb8413395681840087e743cfa3baf0486833042e194a818fff9b20414fa08e3380095004a6020c7eb640dac043f394c81846d8e5dc2d361dc710e0512061802085d1adf85e4c17261ebd0b8188704e0021dc706a085a6c2e4e7d00bb80c78ec1a76169b05cd85a9cb60343011f9f5ac063dba2dcd05355cc06161253019dff83422c6035d01058450c062e061792be80c26c43f455d018fed858ec2d360c5b0ee382e9c8a0321c10bc95e40644be0a7d1f9f82e6c15b60d3b048382d1c3d8e70012a0082c241a120c010fff948041a8216b13600835241ae20b6ea900c30041342097106a4857243ba16c019a7f85ac43c5a3910aa00c21743fb6163b0b4d8316c3b8e0ba7139f5c00610ba0a9b042d85a6c18b616a7041389cfa4fff0d7116df4effe18021f7111df4cffe5b7e0d4091ffc300418a6297f05168d3fc1a8209710fb8835247dff0bc90ee4826742e6a3aff8f598227255ff163b1dbf8316c16060ba70bc94d3fe18a60b09068485ac41a920aa90b5485cd4133a277f8b198307276ff085d0fed858ec2d360c5b0ee382e9c2c7a08830bc94a5fe6dea28be98bfc21741536085b0b4d8316c2d4e082718ea85e4a64ff1763112f489fe125a28409e3fc269c7e7e0b030bc9491fe180217a704338299c2d360b9b062d87f6c1b36173b058483424477f0d4105b88b6fe2d620d489adfc30042d4e0da705d385a6c3f360c5b054d8771c10f6163b06a08b43c10420b089e5fc258c44bd2cbf8f318298c58bd24bf8fb883502717f16830b464a2fe161226e105e48e4427e7f085d0be38269c4e7f163d0bc987af41725333f8b4d8771a467f085d0fdd85f1c134e263f10e0858f43bc61792909fc7f143caa0bc4971fc591c6c7f169b0fed498fe10ba2d0f10e0821f43f25223f855282712787f2ee104ce4b0fe126609529a1fc314c54be0ce5057285b94142e0c8f0af782c7c2e3e0a9f0f4f85cd43f661607048385a6c173609fb0ee387eec75be3f5f112f8310c535e20ee9d6fc2174174a16a504d28c57c11ee086f0597858f4504a1f590bb8824927ebf085d053e858f462be2c2f0b218cd7e3f3a0a230675823cc2fd60c930f3e8a6bc7689315f85d285a94134a08f7043782cbc6a8a2824952fc5a5c78bd325f92b682a4a44bf3fcf0fce4f17e10be239e962fcc53c769d345f840087e74775e3a21061187c342e1a1f6b0b7a835cc1b020a6b043a87b72473f15bf12cf4f67e1002090d06608c13a4b3f1fbf0fd98ac7c693e25af040082bd4775e0c23048687dac19820d73182782cac7a41349f8fce891bc7f9e289f8fce8214c775e0c230b86823ac19d61e7d18374ac7e79de0a230fb5823ac19d60d730bb9823cc12960cab053585dac18361e4b061582c6c125620ef04008a34413ee1f8f14d78795416aa16a504d2879bc195e2bef0b908893c1b012bef840087e74121a0cc106c08788412420b21141282e6c65de1edd0bda824fc3c5a246704bc82f3a65df1f9d062e88e3a79df09730fb9835cc11e61f6b123a8288a61df0af50f6e483be10021f9d0fd98288c768a29490fb5823ac19d60d730bb9823cc12e60a6b0f2585fac6cde1edd1737c21d45629366f840087e743dea1e7d06c08324c3d821dc105aa85ae248df1f9d059e8eebc3e19306f8bb9823cc3dd617eb05898fa1c489d3baf8f15824ac1ae608f3060d833ac712a0c2292d7cbb345d6a1f9c94d7c7e743f66342f062e8adc453ea2c2f11b68cdb41ae6160b04258252c100217090fce8214c184608eb067585dcc11e61e8b0f25830ac125617eb064982a4c3cfa097d04e98328c121a0cc10b3a836042c3209211e178dc04796e0d911df44f0be12f23cb69617ce9c41845342f8fce8214c629e3b4f05298df3c7f9f1edd1766829aa6f9f29890621820043f3a0a2317d887dac11d60ceb14fa835cc2ee608f304c58212c1296) (ReplayFast.packedGroup 6 0x163d044199924156616d30bd387e9c10ce169b04cd82e6c3fb60aa706cd8ae04ec930d09125f8204acc930c01157f85e4c62fe0d0906d3835043f421f9b06c385a32f8930c01042e87ffc105a1fdf20248599c3cce169b04cd82a6c3d4e0d413344976242c7940498600821749712163d0581976241a820a9b18bf85a6c3dfa1e870b4652e26110666891f288369c3d1a1f9b06c3576262fea0b030b4688714130d55898584996263fb60a3b0b1d85a6c3f360c5b0ee39462610f60ba720c4c21744382263f0bc9830e413fa163cab44c7f043ee966898f518220c3f257a898f7e82a32b5130c5305599140295130801060087e7410ba0c530fff9b6c416121fdb041d830ec1476169b04cd82e6c3f360a9b0fbd8771c2f4e1f3b0b7d87c9c3cce0adb0483821ec2e6a6f71066a82d54c01216a504d29c02419fe16ff0fcb87adc3c9e1e1f0f2f82dbc3d5e17950b699702449aa420904f485c641632163d06a0829f43eb21e210f6e830e460d20c430f818288c3fbe08eb107785dcc2e82284ea104c2f64104a0844ae04c21743ffe17cd21d887f343fbe173f2bb8830a4734a27851cc35c026aa6217cd200458026199e7470a004c7e7410a616a504d29dbc418521e913af89f7c42c461e23058985fac3c5a08f3045f833ac6fc97df18fce85e3ce3e21f5d3cb85d7c62e1208530472878b42fde1e4305118b8e4157171f1840087e74d5e208b5065a82ad4bf62507105cf5dbc618a61fed0b6985e54180a3d6504975abc618020c290f48878b43e6e67812c7883504125a6ca10aef8790c2eb20bd904f4884e2b1e30c01042e82e042f8240f115a287cba81e3256506028209417b16f718bc79d1c4c6e26fe0abb8c217418a6081d0b6985e54180a0a450422821f417456371aa9885f343df21f9f32b88f6dc3c861e2d045f595c6103e49713cb8c36dccf02227f041f525c63f3a0c53273887fb42da60933162f831748d614e718614906043d221ed326988a624b8e262710f26878cc3e46325eb138c2cdccf02227f0aef571c63ffe084314628288ae8e31fff0f3b85a7c17fe09ff0f6f954c42f9a1ef93218541c63c860a2305268f92411d55fb185169bec6133e3baf04865dec63f3a085305358306c2e3631710f6e5aec619460aa326985cec615260c9305519974287631fff06168a19c2e7d6db18fff87ac4137e1fbf0bc7856fc177e1f9f3958887dc125a4eb1066a826941a5e09d71a1f87cba9d63081f335887be4b56166b18f7c91ac63e6e65d11ab656ac6195e0aa3192f52ac6687e1ddeb958c5f3443ed52b1856d825ec120e1dd106dc835e42e694cb186a883602e963170904298308c3ed60d730b058306c2e36098930188254ac1630853048387b1c8302173504ce87b4c2e2a0a1d2398c308c9ba23bc90fb55acc615062784a598c5a94134a6ca11a4087cba86630c530f638219c6dc2099ca698cb0bc44bd75318f7883422aa630c530fed830ec7b82169b05cd87acc2f4e29cca898c241c160e0b9b062d830ec2b8e350ea718c772410523c0cab18df0c41736418105e482c241076163b04cd8316c3e4e0ba7121b5f0c6114e09a7121b5b0c6120e1ec70b9a836a41339643184969728288631f9b0b6d87742b0633f3f2a0082e6c16120bc920c0580c63d2a7dd0a018c5e9c9da21fa6afe8c5a9c134e0ba70b4d82e6c18b60a9b0f1d85d1c3d8e163b058483424179243d19dff8be52fba3091d0f9957746180217a10f785374618461f33184a87daacba308630f328feb43b7e46d0b4e8c34243fb6169b0f1d8311c2c8e0d49069685c743d594ed18b4d8266c158e1f4717ca51b46be221fd53d489cb42d5a30b0922c883422e5a30c530fff9434415da16ed04bf92f843ce608ff1e5f835bc44be1e63043f823c41a122e3f0f56543461802085d0fff9cd4415d21ee904a7879cc58020acf0fd38f2fc13360b0f0afd83492e6a31f9d04299e644b4a21e73160085e9c10ce0a670b4d82e6c18b61fdb06cd85cec16120d091dff91644cca21e7f05778c9fc11c655e0bb28cf6343d620d48b328cf2fc44be1e6304b7569463f3a1fff37c8827fc797e0b6f1fe78214c18a61fff0f318318c18fe0953047887b4c1a121fdb0b4d8311c2c8e17a70b69822ccbf230d2d0f565be4618a61fff0539821cc2da617a704338299c2d360b9b062d87f6c1b36173b05848342477fe0c7f112f8238c16de459193ff8ae02f3231fff38c8826fc3ce61fbeb8c8c214c1826225f0f318318c12a66fe10fb682db417be09970b218ac7af523085d04298314c3ffe17230fa98355c3dfe1e730bff8f2fc19de48910fb682db42c7e167f158f8298c76e14891912f8798c2cfe08f1068489b1416495f118fce8217418a61fff3008828f42e461f5306ab87bfc90223fcf0b8487e7412fa0c230fb5835cc2c16094b25088dc3c2ffe3cbf0f31833bc2cfe08f1068487f6c2d361e3b04fd82c942e2a0b9506ca835242c5e0b4904bc9a8462ea20988a508c30042d4e0ba70b4d8316c15361e3b0b1d82c241a123bff0b3f8238ca9420ceeac08c7864182a0c44a408c7db411da67810b1f58046cbc24be10fff93f84137d6fe18fff826fa9fc31f9d042987db416da08ed2e5099e049bc20bdea5f0c7e7410a61fff04bf82db411da087f047f9378614c61e632af0dac0412a565e1862987ffcf9c20ced05768593c12fe099d0f6382e6c187609a7068498b841ade08f11a40821fc2d5e52e1047f8897c14fa3f3ea970c2694597d62e19e5f96c0411fd7ce18fc79e382b9c30989044a8f20299c316d30bd385a6c46ad64e1868489b142e4978e1842e8214c3ffe4781395087e5c13fe3a211e5f82dbc92c20d090fed828ec2d361f9b054d8771c10f65961112f829f418c6163d06118254c3ed608eb06b985dcc16960acb0ffc9a902b2c31fff20b087f7a92c31fff0478831fc3cc6225ea0b0c200418020d090fed820ec1876169b04cd82e6c15361e3b0fbd827ec3b8e17a7052d8241c8f420d49112f95a0488c20d810b588ea3288c3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21f70584533e6faf248f905e482c2418760b9b04839db642e6948f986009060417360d9b061d82c241a1216b10f588350457020caf0fd0879bc194a0d6321bc9e5e41946256d0b8950de6bf727878bebcc314c1aa61ed30ff6900c4f2f2513122bcd85e42e6979798429828b4127e74b10f318298c6d1d617986009db6416120d090b5882f242b921f370adf9aee4c5d21fa104d085a5c10ba7fb90577879fcdf720abf3a3c87b4c8b71747984299d2c43ec608e31b475e1e610ba26e105cd8221c130e50798b4682234137a1f74bfdcd76e42d7d5fb9842e9bee6145a26e105cd8261c2f8e168d0446826f44f096bb986298ae042f2a0b9b0b698231c3d8e4ca0aedcc3004c5d21e6f04d08358ce37245b9862985b4c3d66099d22188271ae3731ed33a58546e63ffe4c9927ec974e43ee254b90b9a85c54137e7cb90b5882c241076099b0f9d8314c91727d39055985b4af9730c5323cc98f642da61fed3dec552e6120e5b9905cd85ac418760b08b45cc81b410a548b9b39c821548f3216b1058487f6c1876169b05cd82d6c15b66fd8b39cc314c3ffe16d331ec85ac41612083b04cd87cec137e7d398ff68fe52ba730c53068487f6c10760c3b051d85a6c13360b9b0fcd8311c2c8e0ca70f9d8241c3d8e087b0b9a85c54dfc255310be6948e4e47216d331ec87fb4a8717239a2cc8314aa4730c53043182acc2da61ed30ff682674143a6438aa1cc5ac47f296439842e8207c2b7e0bbf25ec8217413ba1fe306ca82f3c2df2473104295bf662f226c18a7ecc5e9c48fe169b0fb891f663fb60d08bdecc30043ee20cad31f452f662c7a1f7d04fe830e2c7b30c0106299fd641a121fdb041d830ec2d36099b05cd82a6c18f60d7b0fbd8201c124e17a70b7d8799c15b60d412b6c85b4aedb3092d2a9855b663ffe09bf060087fb4e5b27a9905d087742e5b30c01042e87b0c2b920c510f1c9ea643fea0ba10430858f4158608f9052a99384100a0da30f1985ef43c8940d9857a85b32feb30c01062987ffc3ee208f106a0891fc15361e9b06cd85b4c2d36099b05cd87b4c11b61fdb05dd82b1c2e4e1667060382c2414aa1eb105e485724c2b209beb8acc2d64548151598efa858f2c2b3099d1370828742f9a15bf040f82efc3f3e178f0f7c8214ca8b217a31a3385e0c14461f6b06b98306c12a61fbf0f378598cc16154598f1e9e16416f21dd0bc2cc2174ff320d730fb58288c2f063467043e82f62ff330853060d85c6c12a61f333bd88c9fc15dd4799862982acce7315b9986008581c44820906b9ccc314cf3320d090fed830ec2d360b9b06238591c120e173522ccc7accbf217999860087dc41a820a9b0f4d85a6c133608db0fed8581c2eb60b090b9a8572410aa6c18a34cd2464dfc17a99860082a6c188e164706a0834b43ee209aca14cc21742bc67829384c858f299331dc70be38209c2d360b9b062d87f6c1a76085b39805c2663d467a6905c95826618a60c3b2a0082e6c15663c10a78cc214c1836171b0f998254a8e334de939b45ec6618020d411adf956a296330a9b276887a6aa63363a9254458c662d620b090b1d8316c174e16b1058487f6c1476169b0fcd8771c10f64188a48cc300488320b810b5882c243fb6083b061d85a6c13360b9b05ad85e9c3e760adb048385cd498320c5306a98215483021fc9360cc5b443ba14c19862985b4c3fda276506145106618a67e69200c8354c88d216e32b1887ac4ab114019b9b49b3a418a65be915c0823c4173608c70f638219c70a95be9af7498f243fda5de8b9f4c58749ba153e99a7082172c7d30d4104ce88e8415355de9acf487dc49bd33da10b8191da4133a1f9b066382272b3d30c0106a0927a61536085b0b4d8316c177616a734d457ba618a61eb1058487f6c1076169b04cd87dec2f4e16fb060285b4c13460a44b174c30041a8227090f78573a63c3a1f32b674c300418a60d090fed830ec2d360b9b054d8311c2c8e17470bd387b1c1a8216d30ff682674113a0d2d0af187fd413594769860085e6c10f60d41046c830e2e6d3085d0b1e993243b8e0bc70be38209c3fda169b04cd82e6c18b61fdb056387d1c1a76085b058490f441a1141699ec88332afcd3085d04ee911a4c9921ea30ff69e9a4bfa20b92bd34de0a479421e331bca8599c3cce09670b4d8266c17361e3b0653820ecd5a264290584511a618a60d532c1882acc19661735048382c1c17360c5b061d8571c16120bc904ce55ea6a26217352a9882c24179226e125d4c2e6ce7531fbb0be3938a2c75349a921d4c5cd4fb531607048385a6c17361dc73714556a61536085b0b4d8316c177669a984139062293530c012ac485ac43d620bc90ae496aa43b8e08270b4d8316c11b61fdb042d9e2a2b5530c533be48354cec525329345458aa6180216a704d382e9c2d360b9b062d82a6c15b6163b3c54c3504b15331910ee85a2a643820c010bc985a9c1b4e0ba70b4d87e6c18b60a9b0eed878ec10f6163b06a0834242ee23bff2ee8830e2a6530c010ef18578cf2520d41054d87a6c2d36099b0fed82f6cea617929b71482e6c15b65e290684944a61476163b0fcd8316ca3115e29aa6483002dc531fbb2714c269c83117629842e858f43d4652c93c148f2843c6637950b338799c12ce169b04cd82e6c3c760ca7041d8ae04c8530d091dff8204af0530c010b5382e9c2d360c5b054d8329c2c760d41068487dc42ee20812bbe4de724c79157c98bc98369c3f36087b061c56f26160617930efe85a9c2d360c26b1e4c217418a616d3326485e9c10ce09dd0b4d82e6c2e4e348cbce4c300410ba0c53055994b2413ba7c3105cd82b6c3ba26ac90684826841a820a9b0b4d85c9c2d4e2436b564c58ecb5120c5b05d354b2618023f3f2a009c00417360d0906a082b6ca99309a10ee85932618020c530b6985e9c3f4e08670b4d8266c17361fdb05538366c570276491f9f5dd263ffe17cd3e2496d24105a1fdeada4c217418a66d4905819992415661efd0b698c6542d196d4986008217418a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x246f14a456f563bea0bf50b1e835d41a8153d58aea8e25418362d09156b57756180209e1040883502ebab0b9b2aeac5f1c134e6ad4a2eac58f4f3ab0c530ee385f1c2d360b9b0563834ec10ce26e105ce9bb562fda0bed1b7083522adab169906c059b56180226b53d6ac5b842fc20d40b56ac2174d9aa3c7f0fc985a343d1a1efd0fde858f2d9ab31d5042e533561002166106b083602c9ab085d06298778c13c668d58b1e87a8c2da570d58b84877bc126e1f1704c45fd5613ee086d0b5f5bd561802085d0fac85d64ceab68210b1e51d5610ba0b190b8c91392d6ab0c5306a4878ec1276169b04cd82b1c3e8e0b9d0656832cc11395555bbf2965542f9a64151c88565563f7e1fb3272a5255615ea1dccb8aac20043f3a08b5065a85bbc1abe6fb0b72ac7be4775d4e558f9b82efc992a178f0f7c98952f4ab085305498324c67ae0ca305318b122c4ab081f2c2a99fe43f3e4ab0b62acb2fc6ad94c558f168e444589e30e516c890e02f0ab0a432698561569fb24f951c888cdf417360c3b05848342477fe30f70f1d53e5618027c950b4d87f6c128e0ac705848342416e208f10fb8835241a760b9b06cd83504168209b10fcf820043f3a08530adf8777c2d2e1e6f0657878b4d5ca1ed312b68e88418460d810fb585bd41ae60a6b0bb58306cfbca09530f6e8598c15461712be4ac78ec1176551506a45325619aa09a50b5285e3cde2a0d2f0fd78d20417360d3b048382d1c72220d4905ca97452de2b1f9f3d0a82e6c1a760abb048382d1c72220d492a8a99fe4d9422a5f05ca87cbcba2b17350b0a90cc43c5a54e4aa8ac300410ba0b710b8e83424d3a21fdb0b4d8321c188e16470653834b42d5a1efd330a82e841819661585d489c84f9c97a1586008366c18760b09068493054cff21f710478835041362092ea60aca97c966174158496889fcc82b30e5162782e6c1b360c3b12268fddc11b6248d12885005610ba1fbb0be38b0b4e2b23926bbf2c24b472220b9b06cd8576c2fb60c3b044385a1c130e0b0936f283422fbcb09630fcc82df2dbcb0c0124f29fb941a820bb104b8835244d220b85161652796fdca0c01042e835043f425078bf72c300417020c21128682234141a0b7104788effc6c46340cb572c314c183a24ccb972c251c158e74e4b172c290c3fa542e59d7f8314af9cb0b950ff1573963f2a348f0b9a9d396133a54e593bf8314ac9cb2ecd0655513968ed2163cbc72c214c1b120b4938c282ecc2f661fb3046a85b5413aa62453aa2931943cee169f05ff857fc199e1f570f6f8254c18360d7306d5929943c7e5965061d82e6c120e092d2718954c42e69596586008217416120d090b5882f24125a333513708350417361fa104c385f1cf0f2168d0446879d44f094a658b068967c3ffe67f90596879b2f8cb085d0b5e85ef414714c65a6a29e094a44a15bf2cd294e9490ca09572652521963bbe08010b848214c3ffe4ca50b88822443d120c8904a98286c2ee60aab063585734139a0cf5068e54e96100216810f40821dc6d8209d7060d8586c1ae608f30665879acd34959a58f589d292d34b1f9d042e8becc570e1f23045e87b7414fa163d235282c242d621dc93f3451a963fb6083b061d858ec2d36099b05cd8316c2f4e1e670f6382e9ca9494ca5b0529d296a2520b08aa52c217418a653e905c9858f49d8a3ca1304c8d19c2da560a5842e85cc42d621eb105e487724fcd2163d053e8207c10a60c5305df8254c1836161b06b9823cc19961f730f35832bc924a1f23197094fa41736418106a997f42924b08010fce85a142ed21f9f0f6e828641b021e213d8c5d8962e12085304a98286c123617730b798222c1a16338ea912c314c3b8e0bc7264c85a6c13361fdb0b0382b1c3e8e3eff05845e096145a4bc50ee382f1c2f8e08270b4d8266c17360c5b0fed8581c128e0ac70fa3834ec10b60b0911ff83422978b62c50fed820ec18760a3b0b1d8abfc2d36099b05cd87e6c18b617470bd387cec3e0e09070f638361c174e4ec50b9a9f9142d6246c4a762c314c10520d151af2826728d8b0c5305e487724133a4181065990a64994162c5842e82c241a1216b105e487724fcd2163d0581983142d3617070f4385a9c3eea7a890bc95831618020c53054d878ec2e8e3bff06a085e843f42734504ce822742d660cb32de45cd162d8e1ec704cd82e6c3e0e09870fba82a329a8b4e312bd45d5163ffe09ff2ac485ac42b920c013d8c9e4a43b8e169b046d87f6cb1517e4586008217418a60bd5055985b4ccd12163d29f487bf416060833054695a24185162458fff85f34930a09ff3dc2951143fbd744584d185b4aa88b5589060085ac417921dc90ae49f6a42e6a77490ee38209c2d360c5b0fed87a1c10b60d0906a087e84717d7b858fff830b4aa0a173f046d82b6c2db60a510b4d82e6c3f361dc7061d8341c161216b105e487724ee921734a4c2d38c4c5f17185862997fe413ca1dc90414828541a2a0b090fed820ec1876163b0b4d8266c17360c5b0bd387c9c3d8e0ba70b699b414dfc2092d27185d2162c5a0830aa42cad3417556485840085c243f3a08531c508da8413120c23054a85d443ed60aeb06b9833cc12960cab060d820ac12f209530eea8328c2c5217130ee6825f42e5a16a10afa5b416ea0a3ccd37f05d416ca0a6fe0aa82c5f34876165058629938c4133a17cd06599ffe4cff21ef9040085c248c0a42050440832043d120957152f87c5a8c0b08010fce822d42dde0d5f046f8317c63ee099ea102c207c3c5a0bbf3a02886dc3d1d74058f9b88e7cb942083f0f97895b4134a73b0a402c213c17be0a1f053f832dccf017ff9998782172bff35319234c946e4dfc25bf933fcc5afc3f7e17ad0eef56fe63e6e15bf0b4b9b7e4f5f2084f062f8287c14fe65f8b6fcc5a7c17fe0ccf0f6f997e6c5f21ef92f7c82f2416121fdb061d85a6c173617a70483915e2bdf3092d289885e742e6a0ac70b4d85e9cc2f17af98bc78207c3f3e0bbf0f7c933e4c5f317cd289885cd4aa62) (ReplayFast.packedGroup 6 0x95b0b7d82b6c580255cd04bb87be4535e09a50b528575c17ae44a10f28877449a5a16d0a476d55b413aa38951d108306c1436161b1468835cc2ee608f30f1587dac15561e6b040087e7464821edd057a824343f861fb50fc6952b41242694caab6d79b4114a1e6504b29e2b4d95a0a0ea4b6c5a6c17361f9b054d830ec2db62c4caf36d9ab413e2085f35365d9b62e120bc30fb5835cc2c161f0b19c75a9b688da0c130f4b87afc3df21e43158f5f1b6180208310fe88234413420d490ae48242288db51ad0fc7921b43b7e55aca436c314c3ea617ff0f39823b46e1e16a70f538269c174e169b04cd82e6c18b60a9b0f1d8276c1a8e09070f63858ec69fe0b0931549d9442b920bb0aad6c7efccb5b1e73047694134fb52573524f49fcb49f9951ad86008290419220a910f2b85d5c11ae1e730476974b2cd5b6cad04fb51ab618024775042e56ab610ba1ec30f0c82ee42e8658ad0ede85eec72425810b656ca3443df23a20ba56c210cf0a954ad840087d84416a0d80bc56c7be4535d58ad8f619f1942e8548ad8f7c938b2e15b37f9046d542b618a60ce5057285cd2fe5b0c53067682bb42f2e164f0b2f82dfc3efe099d056387b1c2d360b9b054d8a7b4e751432d8b04994b43c115d2d8ee88af84e7514d2d84ac984d2ea5b0a0f2a96c284484e9652d840085c2411620cb11f385a4b6a09a49e92b9a9bf32a25b0d490fca8d23a825b08010b84859c460e16e2d9fd8836029c5b08010fce8e884e85a3895060d8586c1ae608f30f15879ac3e1a170d0bda87ed43dba1ef506c05d0b610021f9d1dd787c342e1a17b50fda836043dea1edd0535835cc3ed637e4afe6ceebccb996fcdbed493f3617360b470f6383004679a55cd3c728342469fe77d4b9e6c5a9c104e70ccb1e6c5c3415ea345ebee6ce88451a26dcd840087c345cde170caae6c23b4cb1165cd840087e743e1a170d0bda87ed4e59971cd860082844473e08ed282695cd4fb52658924f49e3941a120b9b06a482d1c3d8e097124665cb362dea52cd857a8f502c59b08c31a3350b361802674d042a85cd43c2a0d4905688d23c17521dd13e3a826e44ca148cd9a7f83502e19b21c12226543362ca217d10568836341a9217ed046685d341a861774b3a6c314c2da631ed048a87e54841a0d48b9a6d32045719534d842e988d415060c7d0f4657536ffaa225f0fce8eebc1846170d0675879f471c9594d8f3885822d29b0af504e652536f1ca77e4b8a6c35cc18363894b0a6c5db4829b66d51c7a9d7546b016e4d8bce93936bfaa0b9cbb26c300419c21de106a0519363f3a1f6b1bc8820043ed60ceb06b9823cc12e6178b04ec8576413323b54ba26c310c17d22310b226d6dd41a91444d8bc987e4c10ba0c530f718578cd1a9504d86cd8cf34e751404d99be8a7b2ff1b3e352fc6ca7b4a3196f8d842982ff46caa17930535879ac2d4e0da706b9823cc2d361f9b0b258312c2c361dc7043d858e412a62d0f04f48d1d28b1b68b920868308c15d60cf30415892d2a31b4ba9142058636125a0d9ea0c6dddd414d57e8d90a88bb52bd1b17090535859ac3cd60d730bb9823cc17961f6b06a58242c3baa2269041158a3618a67da90b9a834542da617a7239a8219aa91b082106a059236deaa0c38a246c5c2410a616f911608da84e9621f6b04c4834cc1ae608710ba88a9529e1b710d39868343c1b2a160f044e85be417c63e952d9a5cc36bc1a089d0596974341ae67a0cae86c5c242c160cab04f585c6c13121f330671879bc1b2a6d3505e75c436128a0a55043c94832821b1ed515b68e0c2bc1b0bfd1b2a85e4c2cd608630bb987c6c3e657a0d8fb58ca8ab41b0d6b136a85bcce41b0af3146854836113a0b2d2e065083618020c512fba570362f1e700d0f6a8e0c42c16090b06b9823cc3ed61e6b1b2a8308ae01b1f9d39fa8a34412e60b730579835cc2ee616f30fb587c6c1ad61f331b2a85d8c7daa0bc2b9fad1bd410c617930f7c82ff474420c230fb5823ac19d60aeb06b985dcc11e60cf30b0587c2c1316084b051582cac1956171b05b58202c105616392a3a51bd63e666af5168485c6ad5eb08010b8487ccc3e36089b064d85dcc11e616f305b98782c2e9609cb06458262410e208a90be287fc4a26a08a10bfc832c41b015f75a958877441232382cbbbac35cc3ed667758f218208a8eeb0d5905ac99d52b6eb39cd06295add6140a17f8a5bac20b4131e17cd0fe682e3c2fda0a5119c69d2129aeb160b0485835cc11e60b8b0fb9879ac8d69697590fb8c39292eb1ec30fdd8289c622961758b5382e9c2d360c5b054d878ec2c767300ab3ac5c243bca0989048e9f744966a17632ada5c9d69fb22c00a93ac216c5eca163ca13ade394c5697c75a64087e443ba16c75847d87bec180a0c44aa3ac5c2416920989048e9f74410c61763193f878f4af6a38310438956d411523c3506a882962af6b0c5305bb9e8d42eee7db50ee385f1c2d360b9b0b538219cee697db5842e858f443820b592be45d6d616820d80aadac2004706208710eea822a41aa20d81251a82864196216050ff882d84198215f5055e85b341086098ca35ac7e7499aa09d917878200413b238c52b6a58ad618020bf92aaa8b0042f4e0867053385a6c17360c5b046d87b6c3fb60d9b0b9d82c241a120d493b28832a417620bc10ee85dcd6e88a0b92ab9ac78ec1a7647358b4d82e6c86695b359160891248a694b358fce829ac3dba1763278c50cd6177616a70be390622da6b1f9d048e9f7442ea21e7d0ee6514d610021f9d0fb4823a478d94935b2c4998d41a115135864a87712c26b0d950492504d618a60d3b0f638219c1a92322504ce558d62d3616a6b31ac35c44322233ebd1ac310c103215e51e8c528d6131616cb052c82712c46b0c01042e8366c3f7609870be3858f44a1a1f030b4685fd42bfa0d410510820e2e06b16d529ea540d610120ad50504500d6569a080abfeac2e948fa95fd5b76a8314adfab0bf93c7293152efab0d4904b883502cfab17f506a051f565312))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6143bcfe824fa828742430eef5f90e10a20831046d8336c15b6169b04cd82e6c170e1dc704238589c3f760d8d2ec18b43a8487677d0b5f5f10e1802085d0fe89cd3411b60cdb056d85a6c13360b9b054d82e1c3b8e17fb04238589c3f760d8d10e08b43c18725d8306a0823642c7a17193e32831f43e9a0b4d052882fb4162a26f6aec1c30043d8608511428828842e9a1f4d05f687d0ab3070bf904b29fe34438217c7041382e6c18b62841042d8a7b29d070d3516009c2b42fa166838ee3858f28d073831268e5ea0e3f9a0c22ad41c7f34d8a96a838bba82ef411997283a86682b443c720ba90bbc825642de16c83bcae94a74173629ed04b29cea28907096521d45e20ec8fa09651c3a5a20e14a223e0a441c7ecc3f7d708386008217418a61e1138818919c2da60b9b05f68366c3f7617c706a0899b419a20d59046d8336c2d36099b063d835ec170e08473481878e42ef217d5061c9c564468969038b2882d0c59197103842a8300410ba1e11123382e6c1b3617c706a0899b419a20d59046d8336c2d36099b063d835ec3cf61779057c878e4198640150b28858f4106a0d43068c87ee2b0071edd3401c29ac3cd60d73047987fcc12163988bffecc80c66fa29ed396e53ff610024dfd046a85754712a0c1b06b987fcc2c961e2b0f0482704158215c10f868570c2d714dfda2fe9dbf2ebfb09653f96557f6f3aa21c13fc6517f6105a410cbcfec30b48c3959fd8bce8ca24158e09c70b4d87e6c3c7616db2f7ec7f44106208d110585dbf61002082d201a8eebc6f7a1f0cad7ec366c3f7617c71687887048d5a0c38a17ec20b42dea170cae7ed4a7453d96cfd840082ae42d8208b8aa7ed4ac417361fbb0be391072b1fb6e7d3bbe5a3f618a60d9d0b8e82c741b1a0d490b698b0541a2a3e510bba5ddf6b6fa0ba504fb59df6105a0cf51dd785c32b6fb0bbf0bc787e7cc6fa09f6a9bed04b42c11637d8adf87be4fafb082d2ea6575f610a6627d21ce82a4c7a7a0ca304a98de1c2c36091b06b9823cc2de61ff30fb98342c86595e7db5d882a4adcfb0bad06368e1dc3fee0c0f0efb835dc80995a7d85fc9c9f488f94a7d8f0882fbae4fb1fcd0f0892772c4fb1deb040d894b41ae616f30fd4825cc14162d66b23ec7844131d447d8fff921f416d2407cb43ec78e42ef1487d9cb48217c3ffe76bd203ec7f342e7d7fbd84298c28c484617090429877ac17d617eb040d835cc2ee608f30b798582c169616cb058d87f2c1416383130de8254c192a16630eea877941312087106049add43b8961bd8b848328c17ca0a430fe987bb4b9c176bdb35e87f343e7d66bdba5e827c4a97a1ebf285e820b45d8a1fcd0b9b82e3c197e4add0aef5b2f6180271dd042e5d2f6c97a54bd8fe682a5ac97b78bd0fe685cdaf17b68bd0fe68325ad17b50bd305e87f34167d50bd8fe687fbac17b7f3d0fe6832fafe7b3d573d9e99cf4105a16f7399e8e21ace7b0b370616824daf67b160d34ee8e21c6036733d84008214ce87a232b1269938f415260c931bc385c141a0a0d730f7987fcc1796376704a98ba1c6b122031046082384706234c6a71ec214c3bd60beb0bf5835cc2ee608f30b058306c2e161fab0fe5833ac706209530be18790c432d743d84008328c15261deb0ff58206c1ae60cf30b79825cc2c1609f305058e0c45ace08c104708348416420c0904588781447da1fcd0fd2859baa7bb310d1f188f89c19460be50549877ac17d617eb06b985dcc11e6160b17d35a7763f9a1ef6a4eec20b42bbd71dd85748db12a3bb7edd278e58776a53a6b1ca0eec2fe495b97edd8f1a8b00461ca0d09187b85e9aadbb0c53069d87b1c67820ced057685a7295bb1e652aae5cb76e9ba316713369b57476ed7cdd8600821743d1a5bd50b465d3764cda31fb10fb8b64289bb0a0b268e5e37614a208511d005a3763fa20ba106a05c37618a6475d067682bb4eeba4c5d0f4e878d48ab9775d859a858d48aba169ca3aedad742c6a6a5d19e05ad7610ba725d34ae878d43e060a8322ea5f5761ad21e6506845b5762fda179ca6aec2e742d52210caaaeda6749299655d84c187f0a8abb7b1d0f635e57610ce5a5cacaed49d41a81695dbb4e94a74580217a7043385a6c17361e870be3912729cbb088d0f438261c2d360b9b0bd3969765802409cb52ec78ecc33a0d3ab92ed4a74df39525d848591e746d41425d86298323c2c9e08cf26705317618a60ced05768593c16fe1f7f059f82674145a0ac70f6385a6c17360a9b0ee399e72df3b699d204e9e7541736679d84c39d2728f3b215112eb5ee761af60b7b0b4d8266c158e093b0fd39b932873b0a6b0f35835ac1ae608f30b7987fcc12160af321965e676141e1f6d0f1f5a6761a6a2c010bd38219cc33b169b05cd87a1c96395e9d84c395752dd3b0b1d0b8e99132ed3b0a2d3cea90274a53a0b9b04c391272d53b0c530539821cc2da5529d86cd8c0a417360d3b043397f544dc14c9d84329ab42e93b085d304e9acc4893b0c01042e87a342d1a1e7504ba94276cfaa163cb04ed8c741801409d869d87b1c10ce4e4d137053c76125a69753a0a55c762e5209ccb38ec780ce2a9471d94209ec7617365b1d84c392c72d63b7ad5060052c76a69a2c2cb98ec5b8c2c79531d8f7687f4ac63b15e1060883502fa3b1e19060a98872da3b5b751c885347699aa09d9370e85762ca3b092d15075147615ee1ff706078283c1aee0ad705b4824b4c299411d8f07878bcbc3b092d20a65b876100216090f048328413820d80a30ec20043f3a521d045a85bbcdcaa1f0ca90ec5e3c8039621d84ac836542e6a1607048385a6c17361dc70fdd8af02883b085d0f0c8a94414720bd90b1e825643d7a6c74a00ec7ffcefda1eb70f0f87be4bf9977ed856c8207cb7d967ed9bfa85bea8fdb1f8d0fe15efb65d2a2c00adf6c7cdc915a0a61060f82fe418020b6924768790412820931069882cc418920a490fdb859dc3f020c4105c487e24d95a0ad70f32824243fb6083b061d85a6c13360b9b05ad827ec2f4e) (ReplayFast.packedGroup 6 0x98d1ecf85c8415ea30690f6e85d041182384eaf39d11cc1a6a1e730639859cc10be0c01062987afc2da6086705cd8366cb8e60c91054893a0ab8e7647305088a7b4e8e70d7705d282b3ac8e76de33df1511ce3d7e4ab304f887a5ce3660c1304d285a9410be0a1133d985b5c111e0bf904168f17acf676fd505b682844105a0bf92402926cc1a5e1faf3ad989294634a1fd104a889f92eb670c0105c085dc42eb244231fd2823445cc949b38f9b8f17ae36746b327598277c2d3e0bf905089908cea594eb3847694a7410be764d37ea51ace1802085d05748a7dc159d4ab384fb82e94154a1ea505fc9accc9e66795d294e82e6c3f76085f0416942cc159e169f0f3b8a7b4687d50b3aafe85b5c111e32551dd782984b3454f338600829042c820c9105488235cc52617d0b599c7a5c3f7e0d6d2e998275c1a5e7e530557574ce1ada085f3f69958ccc1a66e3305f08a7b489a60a9b0f4d85fb42d36099b056387d1c85ca0d9cb719dcd34fc8644232269558ced866623314f682a6c1b36169b05cd8581c1a762424b119dcd34fc8644233aa983522d8670d8934199f10ce69a0ca93f2193b4c52d24b52b419c314c14c20be114f682a6c3d360d9b0b4d8266c173608db05dd8581c2e0e1f870b53857ec1a4e0d67043385cd42c2a0c1522299f54c2da617d10f8e82b44d3a61faf33be825bad3a7085d0f618278c13661f250b7e85b0afda716d704479f94c189d4ed3a2699d54ceea60d490b54832a4f88629ed054d8366c2d360b9b046d82eec2c0e17070fc385a9c631a44530b9a5134e18020bd530698f5d415c27c4306d09230ac1a70b950f5487ebc12de7c43053099df2eea7755306a492d4c2d3616070b9a85854faa54b53854d822ec2f4e76c314f688792faa708db0b5d82eec2d4e4e52baa9c78ec1a76169b05cd85aec177616070b538366c2f8e173514f69314afca7082d33be9b94e744228d0a729c30046e220c530f4d8366c10b6099b05cd8316c19760867041385b4c3e3a0ba90f689314e9e862d0f10e09650c5601445386008314c9f260d410f4d8366c13360b9b05ed8219c15e257930b6953e4e180209a11b4855e4e18021ec30b54832a43fa21ea106a087a6c1b36085b04cd82e6c18b60bdb065d82dec1a4e0d67069d829ec2f0e08270b789ca0c438209e306c9826cc2f0a16c30fac85f62ed271725049287a4c13260bd50bec99fb418894a938b4b9e24c116e6912b149c236c15b616db0b4d82e6c3f361dc70bd38269c138e3136bc49c300414821641064882a442c921e490fb38585c3cae1757274182fe42fa20adb05cd87be48a265d1329899944c11ad531384b29cea41ada677d06cb5744ecb8608d704b2946b4a6860ce6b289c7ecc98454513853082844e9460ce6b489c7be49c25491384b982bcc1ae616f30ef5835ac15262ed719045384ee8260ab70b0f9f04cc426721333be821fc1ada5212b909d4e8ca4270bf93afe5884e11fe1fb326095f04e1b661e73047f9304ecb864c22ba09c207cc8255413bdf18b002c82742e306d9878d41a6a1e730639859ccabc60a6137f185f5ccb861e9eb7f1db78cafc6085f3df155f8e9bc643e332e1877faf7c717a705338e5142d360c5b046d85cecbdf943e3a6f18b004cb8617feb6f1c5d3c84b94de385db831dc580155e386299308c2dae17d7051b82edc18ee1e770b6985e9c10ce0a670b4d82e6c18b608db0fed8366c2e766ae33b269cb8ad5c739453e369cb8efafa0cd6a971c2844b1f962e38bd08336285c70c5331d182984a7464f63067282b942fae0c8f0af785c7c153e0bf9275187a7c3f66310d1468823dc3cca4322a7b1c300410ba7a630f5a836d4146e1f5f0b6f9a20cf2ba2d9105cd820b4187609a705fc87f44106216511d108a34415ee1e653eae8c39478be0ca906a4878ec4d22169b35aa82fec3f0e0b9336a187e1416297a638edf8300410ba1f372431833a415d208cf0eee85f74f2ba0b9b0fdd8289c3d860bf9192a87f6412ca1e82a431c5efca53a795d3cea82e6c3f760bf90600967f4914617ed04288b6441a821fd106d09750ccb861fbea9d1de70cb78563a3bb9191a8c2dae17d7051b82edc18ee1e773cd19e70c8f8579a385fc9b20ab347170d057a87e746342345f36e68a63471297ea3bb269cc02bd47370f0bff5ba8e11da4ea385fc825942e6a25ed224151a8e3f3a4c231c4a8306c2c360d730479878ac3ee61e6b041685c34db9a30eeba51d3ff4a14554a38fce8214c188616b91c84822f45c3148a384188b514b3f950a3840087e74105a3baf22a19f734a59a170cbb91c304c3f665323399151c8e158e09c70b4d87e6c2db67ec2b991df5f413ed532384f88307c9a454323a8568581c120e496d06835348e3b7e0bf93e118217ce4460a110600821743d86358105cd8366c18761fbb05139488c2bba0bdd0f4187994faba0c39051c82c242f42548cb911c233cd9795223acfe879942fda4c54be11d508c11ce0cd72611c20b4775e63ccaa11c2db484856423a3e194f0a88470a5104188236c19b6169b04cd82e1c3e0e084706c6821742fda0a5135418b052af8708e7047687d5a8f871e7704768335ab7870a610b4b897dc103e63c2a9e1c20b4687d63c38f9b822dccb8608ff050782fe43cca55c3841699e02cb87082d14d75170eb1861ef6bce1c207c2f1e49c2b4e1cdd94117149c38adf9c70e2d2e0bbf2e6195b0c3bbd7ec38fe8820c4dd87085105289db0e6aee0c00ab61dcb0c3cc20b610f9b90b0c1002434306c05cb0e85861fbf0fd99f5f285871edf041699c72b9870d6d0f9b87e7cd1864142aa61c25f42cb164c38aea8e0c440aa7a82ac61c30b4efd968c3a9a18777a9187734d27a185a6c3c761dc706a49750c14a22476a7a1c236c2d760bbb041882f6418720a51064185c0c56020898a9a1d0d0c51a1634384ac9f50a8687082d1d105f50e1b2a0d24aea1c2594c3016d43862982fb414660b4caaa1c31ec1af6687ca2a1c20b4775e42fcaca1c217413ba09fd044c85e141b25)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x605b272d5b96e2b9239f6a72dca7b4acb5765b8fe682afaacb7699d3f259196ef7c61fcd0aef5696ec4b61f4f056f9f92cd1960a3eb12dc7cdc98b60b4f0baf9f92cc7954c5b8f7c9916ae8b70c01342d82172c8b70c01042e9e26ca0b6685b8f5a826d4fc966eaaa82ddfe6cc0b77e4b323e90972ff3729ed2bcd9f92c3bbe092d28ee55e6ef7367e4b224d85bdaf7374b9b3f259126c3c7d4b9b85d28c4347c6221cd15b691a0ccb3628d13fea883bc513e225eb2cdd126c4ada5e7d064982a4c3e5e2cbf3f4d8577c3c5a7be2bf4dc21743d8674ad061199394be561f6b0475829bc1ae6177304a5821ac11561fab22e58573c883a4d8b04ac878e43ef2177d05615126e125a699cbc4dc223c3dde7e4b35e55226e706e79eab84dc28b49cb9509b840085c243f3a0d550faa9f46c1b020b5104bc85e642d421edd0ee6858a41312174906c885934197a2138be8dc20042e121f9d0fff8264442720c190ee087b742c9a17490634858a414521dcd06be825e2fc37692d213a5786e1536210d181485a6c2d5247d8b30dc5cc42c41461b85169ad72f4371709042987754112a0c95290dc262412a61eed31725f06e3dda0d9133f58272298371f150eea85f943fca448d22c65e06e141616f3040d8324cb5d60a92a80dc200419421658a00dc200418020c990bac825e41a820b513ada59fae2e121f09046487d2419921f312a518c024427163eb8afc90fae2d4e0da70b4d87e6c3b8e087b2b45557aef3d665eb85cd8366cf5d579eb848387b1c4dc20b9d06299b47472221eb318e65fbae3bd61feb040d835cc19e616f304b987e2c89b97aebb04e96c72b5d70963100d5abae1802085d0f5a826d4111a0d9ea175c57e4139d7ceb860082174fc96606b057485ba42dae088f05a787d3c131e092d3fb5903acf1067472a075c27c4d9797f6b856c82004c8fa7883056782fe43f66227f181b82e6c3f7632550bea879943f4a0a6506bb82c3c121e388725158c28c3c1e5a6b0f6a82554bafa7b2b059083484ac566e6b05498cc7419256e6b8ef58206c1ae616f30b658282cec56223ead35c214c18a67fbd05c79ee747c6e17790fbc85b4c15a209330b598254c173a0ca3056382a4c2d36256d0f1d92dd41a91606b8b849c6ac2d120a3706db821dc126e092d2dd58335c2c2241dcadd5c27c4e06a53ab04529852aa7570bf90f089852c44fe096505cd879dc1b361fbb04c385f1c710e5d2b04f4942ac2d1971ab860082174de9666ab0f5a826d4dd57618d06cf82fe43c223414b355d972c114a0a353695824b4c5554aab86009228c959659fcb155c784485570c01042e889fc17360d9b0fdd8261c2f8e5d2b3c55c7a342d1a50ab0510831f4a13950ab86009acac3fb2086106a057caef5061fcd12b687dac7e1e0a9306b99212af657080104608e2d2d657085d2e9587a342d1a1fd906ba9f4ae2bfa163cae95dacc410b96d2b8ef7820fc8a561fb304b2878fa8a57722b056c825943cca1fa50532878fc2dee0a6f0f97928ac97961ef93fde5d8ae3c0a0c08ab15c29ac2cd60d730bb98880c3d96223ea515c5be4a7b9722b85309d0ac2b9e16f90508825942dee2a450f1f5d0ae12ca1e650fd2829943c7e16f7053787cbcbafa627d0f6a8e0c4f4aa7fbd15b682f7c2bbe17cd3ffe59f2e5f5a0c150f0c83144a9f96bcbb465877ba979715cf0aef877e4849563cbb465820fa87975e1d0eef5f72e100209210b90877329b97744d23265d72e2da61643161f5972ed1961ddea2e5c20043ffe2a4523659db2c716a0921059085c845e0209790ee682a541a3976cb8400833042e82164ca365c214c2ba668b917a78e422959717ed06a6821445b2268dd04465f32e2e1216550bf282ce47f0a175104c4880c44a9178cba0659232cd197092d30a55232e3c7e0ba505fc954b42ded40cb8eef9fd2e125a0bf920a65bd2e3f3a08530b118788c3ca60adf051f824b4c29608a5051a85f54106a1ef922a5829849d46475d045f87f343c863db6a2a5d3a8c17fe1fb305899892cc4fa0a6505d75852e17f21e11238e5f92e2c1a0bbf36255b92e15360d9b042d85a6c17360c5b0b538219c104e21c10fc9993542f25624b8f328203a84971e2d294e9cb72b8971e2d12335b12e2b7e684aa625c22e4d9fa1618aa25c2fe413e208ed050899e2ccb59684ba3459bf82909709630b318c12aa0970c01042e85c641632595cafc5c300416321e1906a083344aa85678b8600927a4ae6a65893c72834241a92097106548350410a25d2caec5c2e6cdb170d9b26c5c7eec2f8e568aaac5c217418a617930fc9830ccc9aa16d3398e8217413ba087d066c85f62bd171dd90f5c85de29d171e69053483522ad170c392356828e28d170b69390585f343c5a16973bf6983cc2f3e0cbf059b82e3c3fde1f3f059f85fbc152e530b06d9879cc58020a9d055f85e9c10ce0a670b4d82e6c18b61fdb06cd85cec3df24c1305d285a943dee166f14f693272a617760b04b29c42c3df23baf35059f734dca608010fce85c343e1a50a3057a85704b005710b866a85b54775e0bf927059170cdca663cca705c27c4e399760b855f87ecc3df24c13045282e94d4171ef705fc9c732e4177f73307985a5cb186179f065f82cdc171e1fef0f9f82cfc2fde0a973df98229412ca0abf0fd99304c3daa1e65053287e948b8608af0b379e3cc614658f2bdf9c2b6417f279f30f39997cca31a08ed22e187be4b9855df386cd87eec2f8e618137aa8b43acbe70a6130a1517ce1b2a3b14bcf9c2afc3f6671f3053094b8ae3e774f30b3793bcc134a48f3160087be4d1e54ef3845787be4ab862c010bd38219c14ce48f30b4d82e6c18b60ba5046d87f6c2e761ef73e368a092e9e716a524798b0043df255c2bc79ca344baf958f3a4898214ad1e75a7d33c0523ce469a1dcf0b7c9304ac1e717672c6185cdafee70b8d25498229419aa16d505aa85a5c116e0c1f39b982edc1a3e4372b9b9d79cc18ee089f21b9c20043f3a082d26118b8c4775e1f6b06b982cac14d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ec5213a5d99e10ba1fbb36c58aa0492e97a6785fe8780c5d8a5c66a533c214c1046164304a99099e14c616952fbd5719e142244670be69919cd5f60a3eb233c7e7cef4d446786009e7ac9eb60b9b061d836ec3f7617c736c59f57416120c39256d935eaef4f6afb041f87be44bae0a6b06b987dacceea15df0f169228c4a1e4c54bed3c5a5cdb4d5da78f1682afadb4f1fbf26d3c780caeb60c6d04fb82844a3f579a78f1699dd4157d69a7857a903648fda0d0ca8d3c304c3e6e41a7b6fd82e6c1ab60adb069d82aec14f6177b05038241c168e08c70f638789c164e086704b382d9cd88e16a706d382e9c2d361f9b062d82a6c3bb60c8706238591c3b8e087b0b1d9309c17fa4d270feb858dc2f6e0a77069b8d95414d61e6b06b9823cc3ed6161b1c4a878b42e6e1ef933ba5349e18a64527067282b949d454527b4fd82fe43c5a29ed227d8b43c95b65e2704ce834b49c4d5e278b8e82c74980d4e27862983274f44e16d30f719191af44f0c0106298354c3fda1633209a85cd415521ea92e9685f04904d4c27862985a5cb04e0ce50572820dc9d455827845b87be4ef8d4827842e8b43cc3021dd10f28834642c7a15e30afe826b2ef8f1f9d04299471c2c46092334fd88704101e29ed05fc98fac5a1e6181256d828bc13d24755064c823bc3e2a0baf055285794110a41691b9a5471e3f3e575b0b848214ce98e574705b285d9411ca21c10f1682fe453da17ef21f58b43cc30216cf04f48326414f21e4334e18252ae98f1f9d042982e0cc2f621c10fb5835cc12960bf914f690facc3024adb0417832642ede1f15053c55d1e3c5a7ea33aa385b54da8e0aa50f5282fe453da2d0f10e092b6c8eaa092eb6a3c7ffca90a1e6cbaa3c2fe453da2d0f10e092b6c8eaa44fb04fb832bc179e093f0f3787c54c98615e50f218bdb43f8630771c4a5191e10ba6ae5069683624732a1ead3cc387fd415fa0cf10bca826cad88f0ad9045b9111c3bbd54478bc99101c3f2544478fcf85a5c103e740705fe88704190617030ee382f1c3f8e08270b4d8266c3f360c5b0afd82a1c3c8e0cfb05238216c177e1e2d05fc8a7b4a15a4c9906969e61c13ee15bf30c3824faf30f0c010f7182c74155a1ead0fd083032c30f08010b848214c18a616d30f699441c2d2609a30619820cc100a0caf0b9a82674d8621ea50b8a828741a920b4938838254c18360a1b0b0d8786c12360d730bb9823cc19e616f30b258222c1b160d4b055587dcc14960d0b1c1882624ea0e087931a1858e43cde1ef90af28790c10e26cfd2658822a2ea0f0bcf260385be42ea209453b12825e492aa501ab883c2ecc9e19510798b09d81c179e16f91d108eebc51a24606bb03c7b0c859a62cd20dd5181e980e0d890b8e9cb942e6a0aa90b56823d4181a0d0d0f1087ed460d14c07bfbd83522e80f17930fc987b8c880f0be306008314c17f250ad317d9c3342da629ed0ee38268c18661ea3041985a6c2e6a6c310b5d82eec14aa0c39051c90b3416f208990be087742bbf765fb06b55b7ee1b361fbb0be38269cf3f565fb8b799c834d00579fb845b927eab3f70aa50f375a7ee679a557aa4fdca7b417f24188a8fddf9eca376575aa0fdc771c2f8e08270b4d82e6c18b608db069d8216c74997afb85b48cdf4d6396afb85b49a32a95f71e7111865cbeed976575aa97dcba54c5f70a9b042d85a6c18b673ccb67dc2004114221b4ba7dc27ec2d360bbb0bec513ee438243eabc7dc300410ba1eb504da8597c3ebe179f384d8367afef70a55314657dee2c3a1f32b7bdc214c2bca1dd50b4a87c5412a62c870b218328c67e20c84b9bdc582c12160d73047987dac3cd625d70611535ee628262e2babdc57e4b5f9557bb4bd932644381457b8fce8214c1b06098cb4bdd3f64993261752226545ee3ce64ea2b0bdc7e74caba0852bf3dc799417f24274b73dd44b413394e7b8f1691aeaecf7085306aa83254c37a0952bd3dc7a342d1a0c39051c8218414420d40b13dc2a6c1b36169b05cd8236c1a761fd1372d820c2c8f71fdb061d85a6c17360adb0fe8820c49f260ca913b2501ee4ada54db2f9557eee153623a126ae53eee18020a9b0f1d9df52cf7715f90be751eee1a12087b0fcd828ead7772ec504fb52eee18a61fff067682bb412fe17df049687a72db7717cd22dd834d45802082d232d516ee105a598305fc87f342bbe46bb33fc546ee3ce66f5b33fc506ee1a760a7b0bbd8241c168e1ec70593973941a9146bb86298c0dc8e4659fd255dc2e7417da2fe4a95ddf2ec18da1fad0f3f5f2ee3c7e086d05ef5b2eee27654bb2c5d82ffaa97744bb2c5d857fa897748bb0b4f962ee125a68bb84b29852a91777cdb230d902ec3f9a7f3aa05dd1cec157d7f3b85c695cec2bf24d3b04b287efaae777b3b0f3b91cee12ca7f4abd9dc2fe4d27616f93d4182bac19e6082b329d9930c9836753b269dc24b4abd5753b84b287e9415dd653b9f079f86c8a39793b84e0829d2b2773831284d5a4ee3c5e0965208e5c4ee125a413b0f329852a8277463b05cd834ec3d8e0867160082e74dd3a7f54a31dc366c130e17c72e959f374fea9723b8b849426ce87657db0f8a877543cf217e535085d0ee3ffe703b0b899b76c3baa1fe5345c8298c2cd9703b8fff8584cb3b61dd50b4a831e460960b7d04fa859b2afb71f9d38ed8584cb3b637b7123687754d9fa0ab9062e858642d2a0d9132425b76e2e1208530b2a82a542d2a0989298e8254ab3b708530ee985f94e96171db8b848214c2e264edb0b2a82a542d2a521aa76dc7e74558a54c3053c59b6e10a61e430af28e42464123b26a56dd9234147172db8fdd85f1c585a5d2b32465f36e3c6a449aae6dc288c45820a43345c5d36e99aa4dcaaa6dc214c3ffe54853d41859b43ed60d6306b985c4c18360ca304a983254e7d16f5b8f1a9c9d29eb70d9b3df69786aaeb77ceb06d987f54186a1e35069a8b0043ce60c730b3985e9c3f4e0867063385a6c13360b9b0fcd87f6c17760b7b06938366c2f8e167b2d2d85f34e8b6) (ReplayFast.packedGroup 6 0x79eb217b85b4cd49e0bfd2a25827dab69f0c5304f89ae3cc29e095934a790bdcdc9616d314f690b34f16e1e39058a87de4105216b304ce5a53e175a0d6d3f2582ff4d51d614f8f9b8314cf09e63773cf590bdc2f9a16d3352782ff4fc961fad2d875a93e18a641bb0f0a820a49d8a1e3904ce85e4c2d6616a7067c85a6c13a20a9b31f55e13e175a0d6d3f2585a5c3cde0bbf0adf8d954b7ee0a6b06b5821a41ae616f30ff982bcc2d7e28d12ca65ae3e10a60c53066a82a943d4a6b0f2b879f92c17fa0a032247835b4d51e1fe70bb7823bc125e36550b0a829ac3cd616d306b9823cc1266168b0b258312c2c36163904a98590c98956a8f84ac967dc18720bbb0b4d82a6c3ef642cd3c5b9550c100a0cd105688b652891f0c5331bb90bdc837616d3050a93b14799a093304d7824bc175e0be72cfb9be32ae1f0bad0fd69e7ac2f9a5b0fa0d38f752d61f1dd722fb8275ae61f0c530b9a85c541b2a08550fca85b4c1a921ed30ff682d24c21e0bfd3f2582eb4f3d6099d0be6937dac21f580f05d6823b41ada7e4b2b07967ecbfed560f8b848214c901e57c30afb87ddc2fee080f1b2a859ac3cd61773047987c6c1216161b04c48254c712a1f632e745603ec7ee29ed21fb5203e19ae47c33c8b82844c6327e69238c57fde3e6e169733fb8a7b48fee63f6b3fbd0fdc8fef15bf05df96fde175a0d6d3f258d954b41a16beb1fbd8bec963143f784ce927a485ca43eb2a23537de85ca75f785969469aabef08ed31bb993da8bef09593e8e9e2dab3ef095914f682b8415361e9b0bcd85a6c13361f9b05dd82f6c2bf60cfb0bec9cbdc1a920ad122f997a2c3c7172f786c48285415e26b76a17bc314c1a2a1633373d5b3de1b3629ed3abd5d3de1b3629ed2ef9593de18020c53282682844173655cd2b9a9f6a493d20a0705a387b1c16120d091a7f92ddc1a82758104b88354c980d6b778402934b296ef0c01249a85dc4519963778f16957f286ef0c130f0185e3ceaed6d77863687be4c1cd757785df856fc3d7e1fff04df965de3bbe0b69060f979dae2ef1e2d294e82fe453da5413235d579de3d2e08b70b4b85efc3b7e1f8f042f90e5c9b4d5a778b5282694679a0a6f39b387cbac4ef16a504d2829bca8ee1f2eb63bcfbdc505a360f06a4551de18a663b7067682bb4149e0a5f06bf85dfc11fe5bb70bef8780cf76e1df706b491a2c14220bad1e1f9cd9af76f0c6d234556edee1ce0b9b0f63824b416d20d9cb1dbdf65c3f7e0b692edbc56fc2f1e4db7a8db8780c177e41b738db833dc1422427505d69839ae36f0c6d338e546de147e099f20dbd4b5c3bbd7eb7842e9a8dc3c5a15df049c9cdec3c8650b70ae7825641b2a78b705cd8366c3f761dfb36c59d99c17b21f7d2fc598d0c2d361e851b765e2de1a760a7b0bbd8241c584a687ca85bc208c3ed608eb0575835cc2ee60cf304b98262c12960cab05358306c2e161e4b045582c6c151625d72c9d954dcea6e4e670b7b5d4de174a7636aa9bc20042e1208530b2a87f942fca09533a588262418c60d330ba88ad24ecda0aa10ee65d8de10a62f6d1c8482a5412a67c1b386a5a8de83ae15cf04298314cb3ae0bfd12eb829ac2cd61e6b06b985dcc11e6164b0fb58352c3e36161b104a85a6c94ce0a9b0f1d82e1c3b8e17a7041182f7c95b616430f2185eec3f7609530aef8266c17360933239187c1c108e1e67056d85b4c10620bed04289a3f2b3af49d704f89b99a93af16f705d29972c175a71c2a0ebc217412b20d95145b82854619a0b9b0fdd877ecdb16766705ec87df43d0a6342a96bc780c8d160bad3ed35f35e17fa36550535859ac3cd60d730bb9823cc2c961f6b06a58586c8f2e79a7232b99d5c3c5e0d9536c585cd417360a15186659d5ebcae20950b0a85a6c2e6a0a9b0f1d82e1c2e8e1dc70bd38208c172a0d8d256d85e0c3c860d490bdd82afc3fda099b23918ca343e0e08470f339215abcaf08530629882542d3617a73ae58208a8caf085314f682f8415361e9b06cd85a6c13360b9b0b8387e1c158e16670fa3834ec2f0e0867242b82f54d62e40e6a42bc314c2e6a0b950bca835242da61fed04118790c157e5da7347e8d83a8f2f1607048385a6c17360a9b0ee387eec53da4adaa1cbc2eb48d157d97b87382e6c15b60d3b048382d1c118e1ec704338cf04d32f0c53344b828542c2a0d490b6987c74bd2f092d357d878443fa208d104188367412da54e5300b93f9c1a9a1e9b042d85a6c13360c5b05dd87a1c150e08272e958323418721f5905065a25e2e6a68e705ca835243fda092d357d8367412da42e4a78bc5a9c1b4e169b0fcd8771c10f65b17a3aa8b43ad62f09332a8b52c5e3c760d3b0b4d82e6c3d0e16a70be39d45ce1ce0aeeba8bc5db4d5a9551784a98590c104545178b168919af22f504d297d9a7ead22f7417288b5245e17360d3b27455445e10da7eeb1f188c43415260c93268e8298c3cc60b8b06b98c12af42f085d2e9587a342d1a0c390f3a9f4aac42f0d090584826c43d62627b187b93eeae82f383104368582c1ae61deb05498324c14c61e6319de5405edef61fceb00bc2b6c1a767fe7860087f44f1ba7484a7f3c7f44dd867484abf3c20042e120cb10458836041312169919ba878142db163e7baf382524adcd7de78f4685a343cea5158a6f3c2ff4e5f575e7b2f3824d4e1b965e7bcf393174d6b979e7869a9c372b3cf0a65044c87f6293cf0a9b1b1f8342416125fbb069a989eabdcf1e9d059a85a729dcf169b054d98272adcf62e70f1b857bc3c2278fb357582cd4702a56dca973c244419ad62e7860f87e3c3c2208b705b49ad7299cf7be3160092aaaa9cf0b6930ee5939e18a61ec7043392aec4dc168e7862998a84e1cf0d9b304e9cb6ac1cf178f23b35039e18a60a9b06cd85a6c1736160704338b0047e994767bf25820b4775e0801103b87e72e6cf085d06cd830ec3f761dfb0be38a094d2ce4adb0bb885d643efa2a51158482422d2cf085d06cd87eec2f8e2825256d858f42eb22a80b733c28449ccf)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8b0f6582aac18d6090b06258586c119638312f3f858e4defe0a710438886d413127f7f3d0d876fc16d217bf207f9a0bc3c2278faa07fdc37c3bbd7f7f8b2a8779443e96f7f84009adfc2caa1dc50be29add414b20b210ff85adfe2e1208530fff9e86c3baa0c95044a8254c1a3a09891aab820042e1217f9109f82964d9f60b210b5087fc419921fd304e187732bcff1f150b848975c12260a6b0b35879ac12d60d730bb9823cc19e60bcb0f658242c11961dd50af285fe475b63960aa3fc2da410021709229f8975c18060a6b0b35879ac12d60d6b06b985dcc11e60cf30b7987fcc16160bcb0b75877ac1a361ecb0555831ac1216172b0b0d8232c15e638313b5f829c410e20d8104c4946fc3baa4f3f040a9c4faa37f08530b2a832542d8a282304a98574c3e2576bf840085c2410a61fff0b04830243e820d81059082484817e1655064a8225412a609890458833242ff2213f06b18284c1a3a1fd33d0d8270c8af615cca05fd3cfc48697f3f8496878449d9e683ea79fc5c2410a625d70535859ac3cd60d730bb9823cc3fe60bcb0ef587b2c1216161b0eea8f2043bca09531ceb826228a7f17ff04ef877fc3c7e2bd7246f5c4fe10a609530b518598c3e257e3f8f388358c72c16e3f85779d4ece1ce0b9b056d834ec120e5a3f85a38231c3d8e08670fe8820c45802703f06c485f246c1e68e6ba1fc7eec2f8e2c2d061c82c642e322c76b41fc9cdc566e7fdeb81fc3524172a09a92f4b85cd2ffbf6d8b05cd82b6c1a767ecebbefdb12c6caa0bf90535859ac3cd60d6b06b985dcc11e616f30ff987dac1556090b0b958586c15e679df061699dd2f3bf0abf22bd878b4105a7adf05308284453da0a0f06cd8e0c4173648cf043385ebc580242debd6fdef8c58024cdf1c188a344919e17af216fc2994f9ae0aef366fc2a94879d4cdf84298283c16da1e7f067a8208c2d9a16431c7b5237ecebe70df849682fe43c226afb3baf822949bcd6f5f86009197c10b9775f86009397c10b9675f8600821741b660bb31c4a8306c1436161b06b985dcc11e61e2b0fb582aac18d61f730f359ce7c3bfe17ff04ef9817c16d26a5f05fe8d9543c7e0bf904969397e3c22284105cd8366c8cbf1fbb04c385f1cf1556a5fabad9517c3c7e0bf921d78f83c3f5a52bb14689bc7ce2ee0abeaa2fc24b417f21e11142082e6c1b36098726738cd048175605f8be682da417f2579f3bcf9539cecb5779f8416878faaf3f082d0f1f889fc17360d9b04c39339cecb5739f8edf9967aa73f0c010b41824b43c22358105cd8366c3f7609873d3d5967e2f7e459f84b282da4be3d599fae6d87dac11d60aeb06b985dcc19e60b4b060d82b2c1636082b37bd55a7e3f9a7a831d109573c19d62745235a52a7e16d20bf927999447ac53f0af31f7a8e882f93f090b3f46935d2d93f0a6b0b35879ac1ad60d730bb9823cc2de61ff305c5836ac3d96090b05799347afe3f0d372c8f57c7e17f2511eb78fc5c243f3a1fff0fe18210c3dba0af534d3834341a3a1f8d2b8e54c7e18621f67049b82da4ba3f096505fc9c7ba9a3f1fff21ce95f9c3fe21e7105365e47eac6a0a9aac8fc2fe4875e0c1305df9447e2f1e1f9f0f7c9387afc3f16e735e78579adc3f1fad31d75387e103e085f2b0fc7e3cf43d661f850891eec17b17a1fb8f790f2ab43f170904298790c10461f6b047582bac1ae6177306798582c3e160a2b06558306c2e36170b0f25830ac11560b1b04159cfbc2caa1fe50bf28254c1312091d369a85d4411521dcd0fd8831c42be973ef840085c243f3a08530eea82a542d2a6ddb04c48254c127a0d910f768dc041392793b0b265c7be2c1a082d0adf85a5c3e6e58ef05309ebbcaeb6544b2fb79d7dca3197aef86818d95414d61e6b06b5835cc11e616f30fb58586c15e6389514689e3bcc6ee67750f7b5e3becade55f6ac77c2b64cade6f6f2bad9512cbede75f719be97e32bedf3dd504fb5bdbe17fa36550535879ac1ad60d73047985bcc3fe61f6b04858586c15e638952afb98ddcff1a5a6f3afb915bc13ed656f843c96b3a8adf0c5339d49f6a417360b470f638219cef5e4f170bc987e4c134616d30559832cc2e6a099d050a95392b4df0c5314f682b8415361e9b06cd8216cdc96169b04cd82e6c18b60bbb0b0385a9c13760c0704338209c2f261f932ac585cd415660a550b69820ccd86177af9c189eebcceea0d3ea3d7c7794bd197baf8fd69233cceea08aea5d7c59e42cb21f1513ab58ebea6fa6802a1d7d32bca55e45af0b7787bbc2d3e73cf3557877ba8b5f1fbf0f089a0bccd5e51af20d782e7aa35f73cf0aef906be3c5a5cfcbf57c2004150273cf0f8b53abe10021e8139e7824dacd5f1fcd0f7c976daf55f086d29be87822d55f092d358e8a024f3d552af8b4782b3ce79e647cbe57dea0c3f9a3a213a6d532beb15e168f05679cf3c131e092d244d562be10027f2f04c082a3c199e73cf357d87a3afe5f502f341792cbc2dde0d5f046f87b7c133e1e0336bb9f9ec19ed4b2f8fdf87ecce79e083f0f8b824dc147e1def0f7c990bc2b9e712f05d29e32cc4ee16f705fe96f3ae25f0ad92097980bc2ded412f954695d6cb05e36a1295d8308c821a1f6b047582bac1ae61773067982d2c18360acb04159b0bc9cf615deb617d306ccdb60a6f3f5b87cbac85f087925e587f34bb6d582fb6dd95d6ad05f1f3506cf9cf3c13bd502f8b0693f3ac05f4bcf213a500be180267cf042e57f3e4bae279105e553f3e1802085d357d99f3e3d6a09b530c68d052b79f17cd22335af3e15b24acea5e7c7eccf4cd73cf8b0690ddaa79f1ff338a6900d2879f08010b84977ec2c12087105389b8b2ab9f0a6b0f35835cc11e61f6b0b0d8e254f50571cf84298595417ca567504a95fb3e106230cd0be49b1da9d9f1fd51600831cc81ce086714f69762ab59f4acf248b9b3da959f6cf705cd82b6c1a760abb053d85dec3ff60a0704838231c3d8e0b2704339aa74e19e6fe0a467c7a94865970cfb9878279417aa5b4f12fb8314cc6ee) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3a1fed085f7cb2ee1e3efed0f9a858342f1a17ad082dfc3efecda18efb87db52701f5a1e2d082eb43eda1dbf047ba968616d29ca0e2d0eec8553421ff706b485844125a922155906a687fb02afc10b088303be3431e490f2b85d5c19ce1f6d0b08b3f03834396a16150b7a83fd4317570f08b3f03bd430c535d9085efd27020cd305b48784524420bf9545065a86175af4a0f350c235c11fe1e9f05b4914fbf5431fb36550825dc11ae1e3f15ebbf283954392a1052487edc1a6ed2a18bb6b728325431ddf7150c5db5f942c2a18f248795db941fca1dd90a1c858001dca18f08abf033943b4a13f25bd2848a7e176d0eef7d286174a98a0da50fe285c94273cf35dd79286141e799d0bff87db4efbdf8a18bb69dfb46d29d8a185cd9e2db31430c93165f8cb5b51436fe10edfbc28311431e7329cf7c28781421f7f49c09cf3c11fe1e733f9670287ee4273cf779087efc3ce617bf2b0f7bc8618a6af21867282b94153e8900fb90e4e055f82163eeb90c7ffc15fe1eff04bfb3f043fbd872185bf87dfd2701bb218fff8247c2e3e0a9f5f206ac863fee49e7056c82fe4ca3adb812a42895b456da3a217d109736c3ed608eb0575835cc2ee60cf304c58252c19560a6b0bb5827ac18361e8b0f25822ac16360a8b04158790ca1365537471087954134a16a506d787dbcc42e3481200d991ec1736661f056d827a410621e91109c638863f3a723b17b697cacb5060c930b4a9974418ba0ae2fd10c30bd64420b9b061dbbf04c42e1f6f06d785a9480f5b221856d834ec749992218452b08843cca1ff6e110e5084c53e4cd55bc0877fc18ca16650fb7836bcf93e3831364f8bb54ad3d942184b2829943f4a1fbf06d787dbcfbfe2b6d1d109fef47062086d3d41a5e04c9ca53cf0fb5823ac15d60d730bb9833cc3e160a2b0595a5a03df83095910206bf062f7ecfc18fffa6e0557820d65060b8585c3fae170f0b778787c3e3eba0175e09bffc2d3debc184b2a6d0357831f9d0fffb0f0419ba0add04ab82d5c14eeea010b7f70f063f3a1fff46e087d7411ba0c570b2b85eddae020cfec6e0c7ffde3820db30fd98275573820a170f0b820dd7c82091edce0dbf8417f2c9c10fdf82594953dc9c184bb82da50681f1c185fc87be418021fff75a08344419220a910b48859243ece1ee7058b8215c2f0208415ba0822942c6a1e350bea820d5a9820bd1042e8236c19b60adb0b6d85a6c13360b9b0fcd8321c3b8e1ebb0f3d87eec130e09c72e9585e743d1a168d45a0879d4129a0a0d0bdc857f4b3cdd4c1854ba93043cca0ce6d260e130412ca08d6c260c2f4411b60adb0b6d85a6c17361f9b06bd8771c124e098704e382e74ba560a650fd285a342fce081770a087f3419f2737b0ef38e0c43e2a8d00dba0e9d05c6820b9b056d82f434e830bd1046d82b6c2d360b9b0ee3a650336830c1378407ad062d2e6fe1045bb45031683085d327382e6c130e17c73ef378d063f7609870be39e85b06830965042e97a7471ea0b9b0f638219c4dc20b9d0b418cf942d1a1e8d15da85a9c18720a390b4d857f418fa6682cca0d74ac10ba088704c38b0b43d1a0c7d0fba745077c82ba0121557850610ba0c530f6185acc15fa0ac2df20c5f5c3e1e09ef49c07b906bafa781b1c5a829c41811f641840085c2410a61fff1c18aae043f9efc410eea8779417ca098904a982474fba2166304898284c590e48cf3ee583604f6561f4105427f10610a61fff0b2a9d9ec16de1fa538738256418720b9b05dd8219c2d361f7b04fd82014fa86086368208254c64ce17330689885b445ae7dcb3d957410618a61fff0f698328c2da61f130bf1821b418fddf81869d82ceddf030b9b0fcd85f1c585a5d2b23aa6de0612067caeebc0c7ffdd7019781860d8586c1ae608f30fb5879ac4bae7a82edc0d06344bad9b8184969bf83d7035a1f0fe76ae0610a6082305218254c2d2a47af0eea64e074702d6010bef68e06183efd80e1c0c79cc16d24ea2fec0f0005850217cd049682b65b5020b694ac0879cc3f7e2a8d2cbb656074b020c1322cf696063f7eb9810b7b87994fe3db981bf8f829943f4a1f2f05379f7fcaeb6086d0f168577c744253cf3d4189084c9ca64c30fb5823ac15d60d730bb9833cc3e160a2b05958306d2d03171b05b582c6c10564c1b3b3d9c73c3ba9da81845282da417f27f1f0f398b0043f7e086705d282e6c2dee0d9b2d3b70a07b9021ddf6900821e56101dc81e640858d41ad2da010b7b73206e1be16f70f329fc7c14220bf924f388394fdb9c4818600821743ffe1eb504da857bc2cbe095f05b49baab11031e7322cf7c2063ce64a9ed840c314dd402d6016b80adc0419ca0ae5253e82da4125a517b33ff87a7c171af1010fd9a5c036e03c00127ff75c06163e8c00cb80fe404d5f60c53067282b942dca1ee50bc48212416a64a7d05b4824b417f2517b2d8e87a7c17360ba506ad87d6c15b6097b0f1387f4410621fcd292eb54031a0315e50eea97f3c5ed9d501860085b4417021e512d56b3804165df901862985ea470629e01386f8339415ca8901a8bd87a7be20308a50b1a8259414ca8e01058f87a7c165e1fb377008e0c53c031fcd292e7b8063f9a525d6700d687cb33d8e01b86f87ecc2bfec000eb00c314c19da0aed05b4824b48ffee8010f4e6e8062c6ada01849a997aceffdea01864f85dfcd5f6163504b29bffc17fdd201fe00857bc2cbe42eb0f0882da4805dfc01860f87845c801dc01869d82e6c1b3617c72e959362b18030b6904969c37cd1761fb30aff7900618a68801067682bb4cf76c80125dd91ffdd0030ac7199f974ab9003092d3bae6200700021635049a8cf041a760b9b049696c7380031fb333af60006d5f609650fdf9bffe3f6670dea7ffc2da4e1bd77ff859a95b72afff767b279f59ffec7ce1feea3ffc7844125a0bf92f7382b1c3d8e169b05cd82a6cdebd7dff8b84951fc175a1fbf04818975c2ffa086d06898244c14d6166b0f35825ac1ae617730479833cc2be61ff30b2582f2c1a36) (ReplayFast.packedGroup 6 0xf1d0f5e8fcf44175adbe10f9bb3743e7a31fff76e885f5c3d6e0bb7063bbab44e79ebcd157e085845f0c20cd6f6e8f37443b7e8dd0e6e8c304d39a18dd1f56887e3c18a61fff78e88339415ca1f0f04f7857bc123e0a9f0f4fb6f8416d21e7305d693a8be3a36fe160e887cd4151e16df71688277b83a317bf5f686074612cac3e114f66fb462d2e1f9d736885b743dbe1e7322cf82eb411da176d24e1833dbcda386d10bc7b998518c186d18b06b6b4575a38811066776b47d5c20bad6df07ab4610021fff0b4087a042fae1eb7063b879ddc5a3dbe10f3982eb48b3d82d18f3982eb4a63dbcd1860993abd39a31f9f39e7b53443b7e1ddf045ba234571a1d4d18fff878dc12be1f5f06cfa23457821f8d18f08bc84371a31fff0f08bc845ec220bf6d468c7dfdb42217dec468c27c4174a1ebf0adf85e3c3ffef9510f7f87e5c123e095f0fef82b654aa225d70535879ac1ad60d73047985bcc2be61ff30b2582f2c1a36090b06258586c15e638315ea8829855f820bad05fcbf54414ca1fa50f57a064416ddfd51e588a6e437aa39d5162a89233b3aa31fff0f578299417f21e1157e0b7e0561c2cb1105d6b72434aa3e2e162a8c2eb43c22d720fca8c2b642d2e9950eca8c2384a06999518bdfba54616d20c1f042fa8e04175ae2e1494882ff4fbfe0a6b0b35879ac12d60d6b06b985dcc11e60cf30b7987fcc2c960ccb05e5877ac1a360d4b04858586c11960af31c18b294417f2e8514528729463f4a1e6ec528f6e4414de1f2f7dc891e5c14c26f7b0ae79b62c12b20d9505cd830e410ce0bbb160085a6c2e6a1f7b04fd82794100a7d43116b934b410c617b10f8985c141811e8518532b6e4414defb910530a5e442b9eff9105cd8366c3f7617c7256d7fe4615b608671600936dc2f9a1fd10418882542d361fcd37618577b2f236d8b04ac93b3ccf960d956c507ee46f55e320305ef76e463c229b918fffb9a443f3ee2e1494882ff418060a6b0b35879ac12d60d6b06b985dcc11e60cf30b79857cc3fe6164b066582f2c3ed61deb068d82aac3e36090b06258586c11960af31c18bda443d5e819105b79c39c173650170fff9145c2e7e1fcd7b206064610a657ff279f859543e2a0c950b1c8254c19463556fb48c25b4125a7dff4f08879bbcd231fff6fc0ac385b92238310f058242c2ee608f30f55879ad25221e5f04b6aac45c521929192ebb8b83c52308010fce832d42d6a0c5f257d831bbb92308010fce87ffdf1220cb50b5a8797c12da092d5588af98418be0c6f560887b3bf123e2e105fe8975c14d6166b0f35835cc2ee608f30b258352c2c36809137f09f7fc3cdd80918fff9c39c17360adb5588bdc448a2e173f0fe6b6e03ee231fff0fe787ffdf622d7810b9f858b519c28110fd88c7ffc2f9a1fcd46709ff9c2e7dab11e808a438396231fff0bd4b4c4416d21efee988c7ffd46220b6904bf68c463ffeafc105d6b744416d2091eee88c7ffd5a220b690f5b6b4463ffef51105b48787bea231fff05b487e5c3cbe0bf77088a844416de0aa5488887abda22209ff717093cfc3e2a4e8b6e0087f3ba2230c135d7064447bf024e8af088c7ecd75c1a111a7458e334e1cd8111860082174c02e0b9b3a1f67846e1ce479705cd82b6c1a765a3efb08fe84418a61fff0ba98355c18ee089f790887bfbf4231dbf5508b6846172e0ab70b0fb804354231fff57e087db4137df21184fb87db57822c21157e08297dd821c2118f248339c3edaafc0de08c5c5c3c6e16df78087b0463efee010d608c7c543ce24afb0b5587aac13560d730bb985bcc3fe60bcb0ba58572c18121dd535ba9f8fb502309ef75d087a7b1023160d69507c04789021f6d057b740461a6ab0e11600780463ffe16b766d0825fb00230bad6e507ff8610ba1e730bb6aef84187a99e12f5173f8610ba1fbf0f3985db577c20c3d2f518303d5f8216a713409775377c3a6e175d076f87d7c2160d34257af863ffe83e10b738345c172e1f97052b87c5da5421f56d1f0c5b7dcdc1c3e1bc8f97a8b07c31f37042e8314c3ffe1f8f5570aa784187a0d23059185d4c3ea616770f7f85ffc2d0609650f3985db41b2699e1d7e093b9c2d4da9e1860087ffd49c2a1e104a0826dc3f6ed2a104bb687863ffebee104af87d7dcdc1bee1dd708314c3ffe0ad3057f877fc3ce6176d04b282da417f2539ef370c277d4dc3176d624071b863ffe097f75d0823fb75c31fff04df8af5dd5c3c48149c06ab863ffe1fdf06cf830fc2fbe0d370b1fa5983c5c373cf37f0bf3842c7eee60fe70c5efc10bea38104b682da4125a0c1f6470633861536085b0b4d8316c104e5d2b104a693863ffe16b70b2f825fc16fe1f7f047fbb984fc96eba0e470c7ecc174a9e6150706c38610ceef81063364386e1ce2ee14fb06838665ae0bf90f089d05d6ec25a83049f67d86e1ce0b9b056d8241c168e08c734cb6dd86f7c68b610657bd58414cabe610535879ac179e0d73047987dac2c36a1610be162d86100253dd1eab975f4179e38870fd29712ce10609e90460879bc1736085104babb9042cb6661afab0c7e74195e0a655f3082f3dd2c217c30621a85843dba0c1b0f318e503d2c31f6b0675835cc11e6171b0bf59099c15262fb706496858610a6164304a99f32c4229be61a0fd974acfe7d9e61b48b8cb5bdcc3468b06cf830fc2fbe098f0f8b87be52cc3a3817330c2eb4fc961ddee330c217418a61ec306a482e542e6a16150b6987c7413c609b30b61827742efa16fd1f308364c130a17853a7d83493b8c30c5346308339415cac3810f4f6318711021fbefa30c5c5c3c6e15ef0b2f85b7d1102682ee230c217c3e6ea860fc30c24b416d27afb2bad821b4196da861fd50895b5bf420a490fdb834dd00c20ad75030c7db42c22afc0c030f72842eda96a104bb77e8618a6a3a153d08334c15a61e57061f85db416d2922105fca22834f43bba10f248225c2edafea0ddd0eae843efe17df75d0c5db52701aba1e9d0aec85fb02f7210f08858fba7430bad0bb682fbd4b41))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x166b0bb9825941b160d4b05b482fe4975e7e1ec078c56fc18a6b971067282b942fae09ef0af7abac417fab57104f8a75c4e79e36550f4f829ac3cd60d6b04b2879cc1ae608f30b7987fcc12160af31c188a34416d2517b05fc82eb42e6a6cdf23cb821bb3ae30bef5408aef843f66090305d2ba5436ae308f706b4b15c417de1f6d5d90715c6e79e1e9f0f399ba8b72e39c710b0687cdda2e21f9f39e787efc3ce625f722cf745c63f3eaeb139e782ff46caa0d030535879ac1ad60d73047985bcc3fe6090b05798e0c451a2085f0fdf879cdb4e26e1f22cf835b42d7dda71845287a94154a0c5305b49167c17f2656f0657879bd5f6274f705cd834ec164e086705b3a1ec338e308010b84a81c43d020a310b18828dc2c020b01049babac5b0e20cd70fb694b9d5f81d871856cb41c41ae60a6b12eb879dc3ce6176d22cf741c63de61ff34008b654340e39fb10f9a8367d77c209df0fd9b53433f63c1b152d88777b5f63160704838341c2d360b9b0fcd82a6c3b8e1fbb14f696c5b0f6395b10bca85b4c1346c3b105708a7b41536169b05dd85a9c1b2616250ef19412c2fb1c3b1842e93c5c1b2616250ef1830943c4a0c3905dd85a6c13f61dc71fb29da4b2b631735050ab19834b631f9f51c0bae8412daf8d12441a234416d2092d48d8a68c4fbfe0bf90f089b8fb236308a544689f7fcea75c1b1d7588267d9d621edf0bb6824b416d268bad758c7a5d1d61ceb18fd9b37431d63ef3106d987ecc116eb4b10bc79f92c175a6fe105b4a6ac5e5621fbecd58c314c19a60ad3052b82edccebdf2b18b4b8314d0562bcb10fa98234c18ee675ec158c57bc2cbe739ede58c314d9962739f067682bb5f261ccb186298339415ca517ada58dbf8416d2f8b105478293c1a9ebad10f477e2c761620a17068b82e5c14ae0d570fab87c5c2eda58bad858c217501621fdd05db830fdc5421dfec058c7cddbe622bd7557077cc7f94216df75707bcc610021fff719885a04186217d7051b82adc3d6e0bb7063bbccc4126e092d5030bff4419ae0ba50f3b85db5d781f3318b069cf3cfc9682d10f3b78cc6116e1dbf062987ffd82620ced057682e5c149e165f04bf87dfc16d2d1310b069cf3c8d1608ff05d6879cdf263099d056387b1c2d360b9b054d8771c3f7609a704b2927eba26317df5468bae8511a2c6e0e098e70c5ffa208a50bc79bf8416d216977d18aab84e79e684b05d6bd18418a6af210fdf879cc2f7e5d1efd18c58357862a3e14d18ea8c4153ea810d518f3f843d4a0aa57ff082bbc2f5e17ff05fc87845a022b0e1258ba438378630c134468be343386317cd0b4bb40c4114a178f37f082da4125a1e2d58189cf3cd0960bad7a30a60c4153edc60cc18c7efc3ce6f0310ae8a0744a23df03185fcbc2836063c4610aef740c63ffe8dd139e7b37443c9e092d0f477ff47bfa2178f43e877f4610021fff04408285c1a2e1f97052bbc744182673cf44689fabd8fa3a061047361f47d7a20a370af787d7d9ba2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x178f05df820042e1280f1044082a042e221f11050b8345c18ae0d015758ae3c43e2ec4f10bb6824b5d781c4f18fab87ecd11a2c7d0dc78c5834e79e1ffd1b2a8340c3eae) (ReplayFast.packedGroup 0 0x103e1ef90fc7876fc2f7e08b737f087a5c3d7e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 79, 84, 90, 110, 113, 145, 155, 169, 193, 206, 212] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 110 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h110 : (2 ^ 110 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h79, h84, h90, h110, h113, h145, h155, h169, h193, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b39 b42 b45 b55 b56 b72 b77 b84 b96 b103 b106

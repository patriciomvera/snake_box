import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10403078283) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 59927477723179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 65425170161715)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 65425170161687)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 56630687883271)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 110514274869385) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 59929625501773))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 121509793849485) (.fork (leaf 114912724033677) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61029271347279)) (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (leaf 123709085573321)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594038632592) (leaf 140848787191137255437123730)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418591)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 141302345490649)) (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227))))) (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))))) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 62129722695761) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 17114816747) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4325725) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4309357)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4555173)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506033) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4407743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4538821))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4407767) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473319) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 1794059) (leaf 15033171979)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 14698086424) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 14698266670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b04ad822ec56912e29863c8d8a63fb216d89314cfb2413463c289514c7e4c3d6532298bb88352244530c5304194f0a62f96082b051585e2c1496094b059d87f6c1a7625c897e4c362412d2166906a44ef262c560d2b0bc58252c17b60a3b045d8972611c639c98419830cc2f2621c9863987aca7d9308dd0be58d6c411ba0a2b1c248252c10fa0d3b06194b3263d6217089a64c237417160c4b0f2585e2c1496094b05ed828ec3e760b5b15a4c30cc1a7a2349843e8584c5a9308e31aa4c2e8c3d65254985c4834cc3b4e0ba70add82eec2c0e08870bcb85b9c6582360105ae83474123a0ac91f5087eca709308dd0be5820ac1456178b05258252c2cb60b3b0fed834ec1a7a08e3061982e8c4b1316130f594e6261b1208dd0be5828ec16120c3304b48344c1a920d3d049588a261496095a9e44c337444c208631f58492262f160a4b0b2d82cec3fb621a09f84c33743eea08610f818573276130cdd057e8dbc266130b690b1682c243bea350986158592c1a353909975887f6a52130c01066e832d4116a0b410bde85dd410c20b0305064c82618020cdd065a822d4168217bd0bd087e84141a1e030bbc87de413f209d893f8c34f477e30d1306194afc619ba0d3311788255413f209d9137885ef45ae21fb3048e8248c3c9a36f18f7e87bca4de30cdd06318573415061f789178c33742daa28f1063185734150617789478c300419ba0d330bde8b5c43f662471047285ad413b20b410bd0879e25ae30c0105318573416161fa10b36823d242e30c431a384f9c6129615ca9738c2004189615ab1d38c928417012a718b0e87f2264e3162d1b588cac43be92c718525878ea68e3162d1fd8491c61a66091d05798793260e3165b069e481c62c863fb190108d8846a4227b185658572c2f16094b0b2d82cec187621a09ad8c34f44b63178b0b2d4e6c611c629b194c8878ea63630c53069e486c63c260c329f58c220c16152eb18525820aa6d630b690b1687f42756322b104154aac62c961daa9958c246c45630a4b0f654f2c67162163a9658c5e2c147534b1851d892c62f161f6a9c58c212c2d3528b186998798c64c120b18b9187bca7e630cb50f3a820326e6315ab066c49cc62df63711043d8247413ce1f5c9e98c300470620d1d1ef087d743f7616e704f385eec100e0bbb043d87c1c2df60d29043882d0418c20c3106d087a2270630c0105c48cf4418c21e6105a085eec66a21fbb048382b2267a30b8913688c3042eba1e8905738279c2b76087b0b0385bec159215a9061849b4617120d33106882b242c0e0b070add829ec15ce0a571468c7d7461a3091d10c84834617121fa905d4830c43d120afb15a8c7eec100d33518699826ec2f7615bb0fdd82b9c10ae2be11ef04c54619ba09030f0182c2a5ca30d330b0382c1c2b760a7b051382b9c14ae16d50fae85d74123a24109428c2e2410d238110b6a82474124e1f5d053d8579a572315f519c8c7f6c1496091a9ec8c367418d12d91869e8d6463f861ee292c8c7b8c732315ab14c8c292c3fb5319196c082b224323099d0fd94fa4617120d3304838789c3dce08571ef082b242eba086905ce85b54712316f30fd94a24615721f5d1048ce2843c8d3f118fdd8789c2da9371185c4834cc19f616fb0add821ec2c0e179704f382b243f660b9d0bae4c4462bea2111866c8f8461636094b05d54d8463c2a1fb29308c300419ba17d5041a82cfc1a3a1f5d10708293248230d0b0fd94e04617120d3305ce821a43f6616d50bcb856ec144d3be18fdd87b9a57c3175d048e88f86173a1fb29ef0c7b9c10ae35e19b0087d724bc30cdd0bf38265c2f7a21e18b198240c12652ee18b23856ec168d26e18aec87ce275c3080106c482e041a920b210f3487f4269c3080106c482b842dc20bd09870cee043d6520e19c5082e9a7ec30d890f5982cec1176178b04a58336c1a561e2316b0c78441a9135618bde8576472c30ab90b7e87ce262c3095b052587cea7cc338a10f834b98615aa360104ae8e9862f2e2a618add82b9a64c31773045148986133a08630ae64b1861a660aa305d1857343d66099d1030c21cc3f653fa18bc58be863d560cd89bd0c237417163da11b104ae8611ba162b10108f6862f160cc305618bc024b430cdd05be833f4126531a185f287ee243433b8118504fa86122a0c689750c200468020d889350c76e419b13aa1856082b6255431ee50fe28591245430801054085edc614134a18bec85b6249430d99066c4e286177616e69450c2eec3d8d30a1846e89c8415863d211bc087aca4e4308dd067185b8c19862321844587aca7a4308dd05618c7026a43080106c48e08417020c510fe88d3041ad20d489b10c237417160c4b0f2585e2c1496094b05ed87cec16b62dc09c10c3624718234c106a44808611ba162b0495834ac2f160a4b04a582f6c12b608bb16e0cee043d66088b1bc085b8c638309a3069e487061b3a0ac89f60c20c411820ad89b60c5d743eba3ac186ce8ab061a3a0ac89960c2e242ed21f6905644b30674820d889a60c79a42ca21fd09c60c35a4102208309860c5fec100e15bb0fdd85e5c3dce3b419b0085d725683080106c48237454820b81062887f443cd20d6905ca87b8c2dc608c304d1834f474830ab306a44a90610020d89046e82b842dc209b70bdb85f441a7a0b9504d185b8a7f030d890f2487aca6f03088b0be187b8a77031f0b05d185b8a67030b350efa48e062f160d9a9ec0c212c2fb52d818add8581a6b030d3d12c0c2e0416b6094b0f254c60614521f5c90c0c215c6c0232809740c30042f76080705a082fc43d113281857d8241c3dce2c818b18828c41712175d0fae87ea43c520ac89f80c305415912f0185ed8338a6e031e25052182b6276030c650ee285e5266030c010bdd8201c3d12098905f88e40614e20b409480c33e42f71310185118599416713e018fa882b225c030af90b1c4d80660020d329300c30042f760ac704e382d043ff20a710b424d00617020d4906258292c125530018b458262c3f65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2235840082374150209b7069e898a42cb628b90b84480d6100208dd187287ba413d21eaf122a8e95417ca1eb11bdc85c24186617cb0bc582cec71c921d58619828ec2c76178b042582cec15760b730f5948b56100208dd12f285ba43dd209e9056b87abc48aa2a551d2a82f9454f20b3b0f598784c18661eb11bdc4b55655b217089aaac292c4ca925558b6387b1c2b760bbb0b0385e5c2c4e32c111cc499562b560ad89d2acbe942f292a5586c482c5413921e650b848a2542f95245586c48b65418660a3b069d85e2c1296162b0635828ac1a920b090ef287ca42f712d9586c48f2542e1217cb041585e2c1496162b063582cec17d60d490ef287ee45f3217949e4ac784c502a0b150f028bc54512b178b063582cec6a921fb8978ac3624159617cb057582f6c161209651b0a87acc2e7608bb04258252c14d60d2b0bdc87ca41a91361586c482e8c11c61fb9051c829ac10961e2b06a487ca43ba138158f7987eca502b3be50f5982f94174617950fdc89ca42bd53be586c482cec1176178b04a5857ac1a562ba492f2c20041b1208dd147285a042dc21ee104db834f46b52165b04ad85e2c14960a3b0f9d89396186638e58f0987aca51cb23651872c200411ba0b8105c58d3242f160cc305618cd9617b608e291b2c20041b1208dd05ea832fc744a3ba50f09892142f160b3b0f5982f945f4a179504e48219414ca17090fe5830ac1096164b0455876ac2e320ad897d2c2fac1496082b16644ee963c2623a495d2c35243bca179491d2c36245d4a1eb3059d822ec2f16094b0be5834ac7d4b322905844ba9617ca0ba3115285e2c147632a58fc9820ca454b0d890b1585eac18d60d4911928ad6411c623690fed87ca414960c790ad585b6417b20ad89192c36246c4a179505f58292c105615ab058487ca418f234a1056c4d8966c521651063c4e8961b120c33051d858ec3c760d3b1bdc85e2c10960a4b04a5858ac2f560c6b059d85a6c17d61fdb051582c243d620d490ef287ca42f2a2ec50f5982e8c5c5208e29762c35cc2d5936c59da2830cc14761e3b049d85e2c1496164b059d82fac3fb61dab0f7185b8c77021eb304b98ce642f293b4586c48784c730a2e450bc585f2c17b60b091dc087acc1176094b06958c8a25c8b0d890b15831ac16760d490f598779417463b810bed87f6c1076084b05258592c2dd6082b0ad585fac161217090bca87ca43c0a0c79056c82f6412c9398586c4892142f160b3b0f5982f9477021fdb041d8292c2c96082b0bf585c24139217949242c5f2c5991388586c487f6c18760a4b04a5820ac2b9617090f64820c2560b08011bd082e02460b0d2d0f1f4f41611ba0add0b6e87b7413ba15dd1edc8fb24161208f11a024d816137617bb0add87eec15ce08571da04f0162db229009602cfba43d65340597bc820041b120b6912fc85a943d4a17950af582fac2f160a4b05c5820ac2b560b811d5085c224bf3080106c48fb2469920b090b8482e043e820ab1193c87ca43ba20acb0f658572c2f160a4b04a582cec3c760c3b1cd4830ca5ef3080106c482b842dc21ee104a482da43ba20acb0f6585e2c14960b3b0f1d8b2a418653e7984a5830ea5cf33e71061d4d9e611ba087d04118856254f3178b17ac4c9e61b12332906a44f1e6185a1fc31a3cc77d467221ee29c3cc212c11352879851d8efc260f30ba31e908fee662c21eb297dcc5e2c17b537b9851d834ec2f16094b0b15828ac6d713db98400836243d0209310698879242e1e0a8f1f0c4fae677923c291b5ccbf242e1126b9840085b04198217091d58820c2797308dd0b3e831f449730c331c5cca6c43dc528b98bc5828ec155a0c329f9cc20041b1233091938877d43e5216e10b0d8786c12360d1b0bc58212c1496164b0f7585d2c3d960beb0fed830ac127608310b7187b8c2e1208330f64857cc3e820d11051c85e543d4a0c4505dc87f9277b308330b01828ec2f1608da9eecc30047bc21fbb0bdd82d043e221631067d85bec2b76087b0bcb8279c6bc12ad986158592c3b560ad89e6cc76ec17761dfa9a6cc5d44168124d98bc587aaa71b308f105844a3661a320ad8986cc5e2c2f9520d98425826ac15b12f598f5582b626eb308010590822842f712b5985f282e8c11c60bdb041d85e2c2c96162b0bf58bf242f292159861985b64147636598bc585eaa4cb31fff0b4d87e6c64b31e1d0f5648966123a1ef29e2cc58ac1a56178b04a582f6c147608bb0471830cc5f330ba31bccc59cc3d65279994d8830ca77330b7106a44ae663f7617ba99ccc56e419b123999b0085b527b330b1b04a582eac15b125998bc58e6663d561f5894ccc34741a513199849d8592c3b561f58974cc36243bca0b1506a48572416e5329984d18e2641476178b063582e6410f13899846e820cc18660c030bc9821e418d60a6b0bc58212c4fd2173b10e44f46617160c4b0bc58292c147627e90f9d8e7224233178b05c54f8664c520d08970cc237448320bfd0419828ec1a76178b04a5858ac14562818920ccef247852281997e482c2260331eb30bc98302a7fd308a90bca4bfa617020d7106a449fa611ba0bdb051d8238c47d30bfd04194f7a611ba2ee9047182ff42d4608330f59828ec7dd3178b059d4bba617b61fdb0bc58292c16761e3b0f5985e4c10652ce98f94831e269d30b810bb882ac41a9128e985c58312c2f160a4b05ed828ec3e7608e315b4c20cc66d315f30f5948da664d2178b0b1582cec5f921eb30584820ac14560a4b04a587f6c1a7608e30af9820ca64d317cb05ed828ec161208e304198bf242be60d2b1034c7acc129608ba97d4c36242c56322893d4c56c417013ba98f7282fe4160933a98add82eec108e1e4713704d6a617ca0ba314d44e6a6469208dc94d4c237418f20c6b053585e2c10960bdb051d8796c11c622a986198f2a610fa0d3c9654c237410fa1613185487aca51530c9105644c2a617ca0ba30471831e417b627298bc5831aa765317a30fe685b8a665308dd0b15824ac1a56178b05258252c17b6) (ReplayFast.packedGroup 6 0x2f839db68f7826f070af106a449e0e153216849dc1c2e24137617bb0add87eec2ff609071ef08262453070a2905644c60e49621e4490c1c26ec2f7636050add87eec2d2e085717d68f78245070801046e85e643f320b8105c58792c2f16094b0f5582d6c477a28029381c7dac11d6178b042587aac3cb623bd066c4d40e10021f7105b882e045d420b8b04b4897f25c070b8b062585e2c149617cb04958a06244070cd9126c879ac3ed61df90b224e00e4e521eaa9401c83f415b1300385c085e6419b13ffd8b8487ac44f7937fd8be5896c45af93bfd8bc58292c2c96165b059d87f6c1a363abc92fec5e2c490939fd9158856aa53fb08a105c04c7f619ba15ed0fae85d745f5a26fd8f218250c2f792afd8b4985ef265fb0c01066e834cc3bd20be90ff487a14158a0a931076483f62c320d3c9fbec36245afa38bd13bec58ac1256178b052587aac1896217c96bec5f2c1856178b0b2582e2c62fb1dab10becd1f419b13e7d84008362411ba0a010460829643ba20a03060185aa414d9347d840082374173224a11416834f240fb0cd30bde4fef63d5a15ad0539878724f7b0b090b8485dc442d933bd8411834f2477b08dd05c18d7b25b7b094b05ad834f24b7b0a1905c04e6f611ba0cc3056182b8a437b0d350efa4faf62b620d3514b64daf62c560c2b1f524eaf611ba359d15b6877d42bea1ee3063e8b672497b0a7d069e4e2f61a922fc9185ec5dc4161120bd9f30834a27e7b17b505c04bcf610960b9b043649cf61b12162b06cd835243e5216a904364b4f610021fff0508833043e82313d8f0e82eb2427b09b71a7082b2c3d96178b05258596c1236359d15ce4f0f610021df50afa8ae741a6a17b512c04c0f610020b6918ee85e2c1596161b1b58820c43bea15f505908330417021e4b04a582d6c573931dd86c4823741716162b0b2d82cec1a922b6d13ae87b2c2b96369d05258252c12360c3b0efa857d42dc62f5d863e85ff41a79275d8400836246d620831042887ca417020cc10fa0877d46a121e0898aec34d41701215d8b218ae846f420ce3173c8d48274bb178b0b258596c1a362b9c9e2ec24b42f7d2c5d86c48ae841a9234c105658572c6d3a178b04a58288c16760c3b18704ae7611ba1df50afa824d45b3b0bb5069e4d67611ba1f8306c1834f2533b085106a44c676593a17ef0507832dc7f61369d85658572c2f16094b059d830ec4bd93c9d854987bca593b0a3519b6877d456da3ee90b0d4c2762f16162a904ec79443fa13f1d8ad588ac41061371d866c87acc7dd21eaa958ec5e2c15960830918ecbee42c553d1d8add82b9c5839351d866e834cc3ea60cd30fd985ef410ae1fbb0bf34d8761a6609bb0bdd856ec3f761657042b8e052583b169d06ae4d076619a0ca6920ec23742c460911041882b2c2b96178b04a58596c16760c3b15b682b8c3dc61dfd1af6c210c1a7925ed95b687b8a73db0d331ef087d743f760ae712f0856ec15263aed8bcb87eca55db0b8f0638826247eda28a10ffd4d3b617da15ed06a74e3b610ae1fb30f738ab3241db1f530fd94fdb618020cdd0ef487fa42d093b6d858e8864256db1f0b11904cdb6185a162317364f5b62b761fa70b664d5b61ae20b8092b6c58cc3e8a098494b6c77d46a12170890b6c23c42b622ea09736c28d468f1366d8eda82e024cdb1e6305d38245c4b59326d8f598288c3c2621d49636c2b9c14ae246d946885d7270db0d330bb282a143f661f530b194beb61a6609330f1987dcc2c161fb299d6c5b54190a0cc49ed6c288c3dc52dad85258d6b63c76083292d6c228c189939ad860082e241376160705a082c44159136ad84ac87dd410c13aad9ec882b22555b0d13069e4cab6163a1fb29156c57c415913cad8f4d8292c193534ad8400823742baa0bd5069f879bc3f5a162306168366c5f721ee29596c35f42eb61f5b0bc58212c167617db16a44e4b61b120d690f3483522425b0b89198087eec120e1ee7042b82b246c02222d86ce85d72785b1fbb19804b0b661821e889a16c237419860ac304714a0b651b20b809816c344c2b59202d8525856aa7f9b0d2d056f4bf362e1208f113d449f361a76094b05154af3657221ee299e6c8e04147523cd868e89cc27b9b0c010bcb8215c2b761fbb067d85eec2c621f1105a04bb3616d220cc9b66c7d7474c21fb29d66c31cc54512acd84ce85d72659b0b89069983054142a0ac90fd982c1c14f60a569866c56ec2f2d20cd840082374669a09010f80857743fba393499a6c2374431a3b8d16268ca34158616c30b6e8777411c6327505ed87f6c2f160a4b041582c242e120ab118da4b13610020d890b7087b84136e160105808f414726a09a31cd88e262771b080106c4823741986328d0b7087b842c020b011e828ca647269218d84008237413aa0d010440827742fba25e49946c20044c520b090b848b8341562327504d18f464170217210f908248477b217931886892142f160c6b043c85eac167616d91486c288c3d65310d847187f6c14962e709706ce3d4701a240d1df28ad643d661e13155a4f036167208e31a06cf60410d5240d9bda83622701b367911fa825cc3fb236290bd585e2c15d60a3b04b287814186523f586c48237477ca27750bc5858ac2f560c6b0b2d85aec1a9216d9069e8f4843bca1f2906548288c14f21eb306018302a71eb3fb51eba8ef944eea178b18da85f0c44e927758af5828ec2f2a0c3305f2887227aeb0801046e825cc44ea178b051d830cc10fa30790ad88c9d47a323899153ac2484170132759f9a8c39244eb0d89046e858ac167631b506a487acc15ba1f291ad44fed61b1227b51bdacf164645127b59df28ad643d662ab50b098c6d42f1615eb13f485e543bca327898dac36242c560c6b0b2d835247a421de516744aad618660a3b0b1d878ec2f16084b0525858ac15760beb174c85e527e6b0801046e87c0411022535066182b0c11c61fdb0525820ac71b1253593148e362726b0801046e88b5413aa2235187287ba413d21eaf122a8a9544069))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x385a9cadc7ecc52b70c0118adc7e5c10ae0bbb0fdd8321c2f760b4104f88334418d1225b864385eec58b70b4104f88234418d1385b846e8d5cc10660c3306298344c6f370d3d13cdcac6c2cb53b9b860085e043f0208410ba08dc6c3e8615b70f87826bc2fbe0abf0bff829fc1886162d0f7c8d5cc7ae6381304af8287c2be237cb0f4f829c4191217fb0add8221c6b55371b97a58290c5a36231a958dc5e2c2c363c3c918dcb06c2df233ea968dc200411ba0d3304ea857542b7e1e3f0fd9895542c5a1797042b8f4cc2b761fbb13f582c7a58370d33056b85ebc62161fb312aa85e5c10ae15bb0fdd89fae2ff60b1705638fbca67d70801046e8f3ac2bc61de30bdb82a3c2cfe1dd30b16828ec1276178b0b2582e2c1a360b810bda857d279d70d3310e587ecc4aaa17970fcb8215c2b760bbb0fdd85fec162e0c870ba38771c192e0ac71f7985fe450562e6b1a168797c3fb62c711eb94b9ae10020d891f558caac15c216e10feb87cdc186e0a250b168594c7ae60a3b0f1d85e2c14961f6b0f6587f6c2fa216e30f8a82a8c4b5635ab8b68831a24b570b8904b8856a4168a1e990bbc4faae1b121e49040782bdc2c5a27cb1eb94caae1b1208dd161582b7c3e3e085f051285c4c7ae60a3b0b1d878ec2f16084b0525858ac16760b6b040d85a6c15760beb06a48e4b4176208650bca822142bca1eb30b0e82dcc175a0a7d061187cd25857162d1be58247c6ae63d729415c33742be216c506628320c15a537cb85128cf2a4f970a3b0f1d8eff4127533cb8b89893ca47970b8b0b1587b2c1a3625cb85c08e4b4539715f5059087f4243970cdd06998204c18260bff0f3f858b46ae63d7305af857c42d8a15c70add85fec19120a7119b98367a5e971ef91ca58278c3f6e168f0bd7828fc2b7e0bff0f3f885c43c3d394b869987ecc4aaa1797042b856ec3f7617fb058b82b1c7de60a430400823747f1609d50aea878fc163e162d1e994fe2e1b12368b04a487f5c17ae1f37051285c4c2c5a0c33051d878ec2f160a4b0b2d82cec3fb63b8111504da2e6216228b0b8782a3c5fe61f769145ce22c521616b30b4f887cc183d388b846e8578c3bc61edd0b0f859fc3ba6162d051d878ec2f160a4b05c5858ac2cb61ecb0fed8ad02521739f31c794c42e10020d89046e85ba42bd21e7704178773c144a17130619828ec2c76178b0425858ac16d60d4905d885c125fe70d891cf98792411ee080f051285c4c2c5a0c331af9c28ec49121e3a9cf9ccbcc15be1f1f10f9c289468e53ef38538832242be21ff913008b04c130932f39a388347c144a17130b16893ce6ae60c329c79c273c17de162d1ab98f5cc2dde15f10644829c415de3373851285c4c18653d738fe28594c10653573851d8e974127539738f4987a1252e725a118b9c364c4bc1217385c48fa443f7608070f4482ea43b5232738bae85b542bce0a7b04934d1ce1b1217130619828ec2c761e3b0bc58212c1496162b0f3582dac17d60d491c968219417623ba90bca4e6ce19ba160d179982df42f793eb38516834fa5d671fff0b7a8586c1236178b052582f2c1b360c5b0fed8eca477020a9d0fd685eb42ca61ef09799c3374101a0d030b064ecce1b12162b1409859441a913d3386b685bd41a360a250b898592c6267093b0619484ce18020b890f318ef4c3f820c2104c485fec3ff615bb05dd8581c108e1f070f238245c159215d90694834743e460ab89de9c300417123ed305648581c1a0e15bb043d85fec2c8e0a4717c9826227da70a910438826242ff633a90ffd4ab4e17121797052b856ec14f617fb0b8382c1c15920a910438834a414ba09889ba9c2e24137617bb0add87eec2ff60ae704838262453061f5c9ca9c5bf43e4529538b88858c262a7098915a88f7827ca717fb04038c3042b761fbb0bcb8be0a64a70d330b038781c2b760bbb051382b9c104e16d50bae8342c1a292f938be089b826f270b89069985eec6c0a1fbb0f4e8241c10ae3de1195682b2273270cd90f55856ac3b5630930bc58292c2c960be50b2d82cec3fb6093b0f59830cc2c260c731449cf48411c530938f55856ac3b56178b05258592c2f560c6b0b2d82cec3fb6093b0b6c87ee4186639a91e904c44e10660a3b0bc5879ac3ed61df90f224e84e100208dd04ea8575448861e3e9609c32643d2534138f728266463c5381386218fec2502717ab06358f01240270ba30f3287aca5fc70d890b528322c2f293be385c485eec3f760907042b8810c159135e386788594c161227cd04194c78e4e060cd90f5585e2c3cd61df90b298791255c717fb0ffd856ec17760cc70f638938e3ff216849c71c24442c463b63050c8b90c15b20b9512c849d8e53221ee29db1c200468c6083105ca87b8c17b628630fed4958e2ff608070503856ec3f760a7b0ef385e5c3dce0b9718fe4a98e10020d8905c5858ac58c7299d05c04d18e10020acb0f658a18e2f160a4b05c5856ac60052fa3856587b2c2f160a4b0b2d856ac477a2e4316d1c8a0c19b135a3856587b2c2b96178b05258252c2cb60b3b0ad5830ec56da2aa3846e88ef415b2369d0b718d28e19b20a7d1c51c7ff41a7928a38bca8c28e2bca1eb29051c329c2d4e1ea70add87eec10f61de70bcb87b9c1b2e31fc9691c2dc413ca16449291c590c3de939238b16878fa5247162b049585e2c14961eab04ad88ef415b13a238511878e254471ea3069e4c88e3e762b6c9111c2b2c1396178b0b2582cec2fd62b6d0bca4c08e3f4617c304714ff0e66d216e297e1c7ff42dc537c3846e82e2c18961e4b0bc58292c12961eab05ed87cec16b60ad915b68870e1a7a0a7d0f714bb0e17160c4b0f2585e2c1496094b05ed87cec16b62b6d16c84930e11ba0acb1b4e85e2c3f8630709fa1c200411ba0c3d066182b0c19c60bdb0fed830ec2f160a4b04a582e2c2b5615cb10a1cfb0417013e4385618338a5c870a1906088fc7415b13a43866e831ec43060a7b04a18790c3fce17bc9221c590c2c5a21110f7a4c10e2c560d489021c34cc6c0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee29617c5b94102a23870be74e0be19620c710ee782894791d3fcf9e2785db4576e27cf95e78993c639d2bcf85c482d24770624cf16e7c30043d1209891a67821c4168131cf86008fa443f7617bb040387a24131234cf05a0829c43b9e0a251f274d33e17e22c4e9267c201c3f762e371ef04c33e18020d3304f68de4c1682087104c48c54c2ff630c1058e856ec3d3a3aec92a7cc6641865394f8be78c6647ae5314f851382ca463213e4f9f4887eec100e204e9327c2e246c020a57053d82c1c73ed3c4f8bb68881a589f17cf0fe2825c417e228469427c5b542eca1fb29027c262419623c8e97c7c5c4c53f60c330b71828ec2c76178b042587dac16760b6b0f59834143fe615f30bd2879142daa08150be74ea3e122620771247830ca451f084b04d54f23e2e262c8f861985c14491f163b1c47c212c16d5288f860085e841b4217789f87c30cc4af61e3b0f718292c12e6330f85f585e52461f09cf116b82f3443ee36010bcb8295c2b760a7b0bfd82c1c576e098906588a03c2c562b3712fb85e2c18e20d6b103b8773a501f0d8912fb85b2418e20d490ee7877942ca20a250b8985ee42e0a0c6b0bc5835aa4bef0b891cfbc2b241652176d1ca3487de17120d331ddb82ca43bca2bb71bdb85e2c1ad6307715bb82b242c0e0b070add829ec15ce0a570fae85d74145a30d10b974adde17120a2d0b2885cbc2f720d1d053587d7462a63de1042582b9c2bce0871061487eec2e7615bb053d8ba043d661fc70493827cc1a2a16d4983bca4dc40ef0a250489831941a0937b786358594452013bb791db8aede3bda33b78b16834ba476f0d891c9b8acdc1a9216c91f4887eec100e1e8904c4825c4196238b70f598835c18d6166b0bc58292c1ad60ceb1b9b4e2de1676173b0bc58212c1ad608eb1b9bcaa842f9e3301102b4acde3c560d2b04258252c14d608bb129bc835c3d65393790eb8a4de3b9e263706388c54c5c6f0d1d051685cba4c6f0b891f4887eec2f76080719808891c3d1217cf0564825c43f8a1ee50b038c94c2c8a15bb0bd2835943c261f6b057385b3c2f161f5d0511832ec183a0b7290ebc289412260c65068282dac1096163b0bb6830ca45af30c71d938869c13a23f570fed8292c2b562726906bc2e8c63413f5785c485b8c3dc63b81055182f0c4a0e16cf13b38e05c2f160acb06b58336c1476349716cb82b242c0e0b070add829ec15ce0a571bcb87acc7ec208bb04a5834ac60af392d04184815e3b9e0a250432824126f2f0d3304398308c3f66172f04ce824b42eb92d9786c485b241a920d2b04a5822ec3d66097306398308c2e5e092d068e8c54c19620c710f828773a692f0d8906b68c42c1aca3d730be78b45c2d920d4906958252c11761eb306398789418652d1785c482b242c0e0d070add821ec2ef6164705138291c2daa15d91966822e4157208730f8c8788c1a1a0b909c0bc362417120d330b15831ac16760d49148087acc2d921f9104398308c1592172f0b038781c1a0e0b070496856ec1776087b053d8591c15ce086705238295c2bb21fb304ce82d742eba09cd06b682e3462160d65055c49d9e1b120b89069985b94162a17150f8a82ee4774e178b0b1582cec1a921eb30b64821cc18460ac90b978581c160e092d0add829ec144e0ae7052b85b543f660d6504ce85d741ada310a9dd3c2b2c1ad60a3b0be88fd8418e60c330682835b43b9e0d651ba34869e1b1217890ef28da9e2ca21e690bdc831ac14d6178b042582d2c15960bdb0b9d85f443dc63b810f598288c18460d109393c78943eb13b2786c482e241aaa36010bcb8315c14ae15bb043d829ec2c8e0a47058385764159216c910e3835243bca28269113c3004165a0a310b1885d4416220b409413ce4b42ca217b90635829ac2f16084b056582f6c2e7617d10f718ee043fc20bc30f5982ae4144616ce90e3c58ac1a56178b04a582f6c11761ee31dc082f0c3d660a23061185b3c2e5e0991055c4c31e17120b2905a485db46a8d37478b7287b942daa17cf1e168789a468f1795100987ee25a8f0aed06974d51e728e09d117c34e51e6c021797042b856ec3f7617fb0bdd8a91c448e310a9523c27b43bda3c7a9123c30043d12098904f88e402488f09710af88a11e2f9e3d730b298d2c41a892f8798858d61c2dca0c150be787f14470f3d730b298c60c147535879e038300419ba1ee31dc082f0c1b3a25070b67835942daa0a270b13856ec177609bb0f3d8211c3f4e1de70fbd8791c2bb20ab9045c87c6411320b4105c885ef413e20cd104968fc224a0f0d89051187acc167608bb0bc58252c3f560d2b06a48584414ca16389103cb01c780f1e2514fd4b01e2dc61e2518cc830cc10661e130af98dc727ff716b304db85c3c685a1fdb1fbd8292c1a6a091b0efa4b7ee11ba1f930b518f2a43ba529fb8fed895ec14961f931ad64bbee11ba279b173d87acc3c2637810ee98f3ee17fa0d3c967dc200414761e3b049d85e2c1496164b11e54fdee10020bdb0fed830ec2f160a4b04a582e2c2c56091b0ae58972a4af70bdb0fed85e2c14960b3b0f1d893925cf72b1b059d4d9ee1a421fd0933dc7f6c1496091b1e1e4c9ee3d96227b9c9687f4278f70c01069985c2c1316165506aa87d5419aa168b062e8ee6c3df22dbb053f824fc3cfe0b2f1e6d4b6ee10020c01046e834cc2c5a3f3b0f6a827542baa0bd50efb824bc157e15bf044087ecc18861f97042b8bacc17761fbb112d857ba7e770a430600834cc7a760ae90f17826bc2f5e3cda9e9dc20041a66243b0b00878045876363b0fd7876fc2ffe395a9b1dcc8ec4ab615af0b5f8a56a64770d330fd987d0c4ab52c3b84f182ffc4ab5243b8600834cc2c5a27db0b6b82cdc2b6e1fb71e6d49f6e10020c01046e834cc6db62cdb04f18578c3bc61faf0edf85ffc3ba61fb31dad828ea6db70c010699825dc17ee1f0f0b478f36e62b61fb2966dc200418020d3312ad87d0c2b5e16bf05ff8d0b43f660bdb1dadc215c2f161fbb05c585eec17021e2105a04956e3c4a) (ReplayFast.packedGroup 6 0x9b11ab65fe8615ce1f5cafd0c30cc10660b1318d85de8649620944abd0c33949c8167a1846e9f6843d660b3b0f9d85e2c14960a3b04ad8f3ec10657da1846e85a8c2be60d3d3650820caab430919056c5968618d60b3b0f5982e8c17ca0c78a4d0c596c16764820a8d0c30cc491e0b04a0d0c279ced42087b0ba885bec146176a185738279c2b76087b0b7d828c42c621f511cd65ca86100208dd0b7487ba42bd20ad71fe75b2865962165aa650c92f411c574a185c485e5c10ae0a570add87eec14f60cfb0bdd82c1c146222271f005fc861b121fff054e85ca43d521794ab90c244c11096721846e828ac7852094b05fe834ec106573218fff87c343c396321846e85f2c10560a2b0bc58292c1296165b0fed834ec8f820832ac90c7ffc3d660c73111f87eb411c60d4d054e5f88614b20833165882aaa9c43080106c4824c41a620908a310cd5543fb57a21846e8596c167649c0a510c7aac3b56178b0b258596c1676093b24105b08611ba0b3b0f9d85e2c14960a3b04ad830ccbd820832a410dc7043d6570218bae8a9842c0d60218b7c87d6280431eab0ed585e2c2c960b3b049d830cc9b820832a3e0c57cc2f263ca904715af0611ba0c730b098f3ec11c563c18fc285be42f297dc1869985e5c1aae32bea6e0c244c725d75c1846e824ac1a560a4b04a58256c117649c192c4834f2e38308dd0619820cc16261793069e57b0616260a53069e53b06100208dd0f74827a42bd20ad70f3b87abc2bba74410b64943042df21f590f55876ac2f16164b059d9f104127617cf0419834943b9e3a8f1514543061b120d33212085be43eb21eab0ad5876ac2f160a4b0b25858ac1676764105f587f6c12762fc906a487acc1866083304f985f942be60a130bca8238c2f4a0bc30b6a8289c2c4e15bb05dd85e5c3cae1fb32720c2c743de5764190ff8d5fc139d664185ed828ec186608330509857cc3de60bc304715890676fe172ea120c5be4ad017c4186c4858ac3ed62d2306a45d1062df26440aa20ce8fc2da96441b74090104c0820b1512cc82cec3d66538116f75810654de6f80a020cea3c3b9e0d251ca75be063d6639990bc5858ac5f926b8105f98c66410656b818bca82fac1496207ea9c0ce6642f162d2f0be7834943b9e1f590fd2826ac2b561dab04258292c2c960adb0fed824ec106615f30471828b43c456e81ad408273cf502568198cc886c2cd031fb3048a85b52f50325991abf56a069c0258812f8085e94654a0d8905c4828ec6f72178b04e4858ac43fe0d4918a785b52f10331910513562063d660b3b045d85e2c129617cb06958bf24d0015f0192cc858ac5f923199041982fcc2f2a0beb17d28292c10562fa9058454c0692022fc91fff85e2c16761eb3380085e5417d617eb05258592c3c76083b117f524062c560d2b0bc58252c17b60a3b045d8ada42dc54e01ab00859cc4a9d5601b5008bf242c56178b051d886c2d4030d890f09830cc14761e3b069d8dee42f160a4b04a587ac42c560beb05158a7faf00309730b39892e2d0030d8912428fa92e0030bf30ff998006106629b10b714fffe1b1217cb0af582f6c14760b090bca85b8c106608a90622857cc64fd39ff8bf585e5253ff0d491ff482c2243ff16e5040a8b4bc2f9d36ff85c48b9441592161514288c9ca45ff08330af985b8a59ff0d890565857ac17b61fd1041885e542dc61ee3055487fcc7ec13b7f94bf8588c2cca1ee305ed85e2c6aff0c6b059d894da72ff0b3b0f594a5fe2c46217e98bfcbee42dc5217f8f718d0343c712e7f86c4828ec6f72178b0b588c10a64ff1eb3059d85cec2f16084b0af5827ac3fca1794983fcbb34139d207f8ad587d627f7f0a630fd94befe2c560d2b0bc58252c147608bb11dfc30cc10661e1315144d6fe1b121f590f55856ac2f160a4b0fa5858ac3d960d5106a4858443ba132bf858587eca457f16070583856ec14f60ae7052b8a2fe48da0d32985fc28244bbe2a3f132785be45bde0bcd05c4834cc2c5a0a2d069785cbc3bda363f05648581c160e15bb053d8b1b26c7f244706ce8b0b2747f08e50fd94a8fe2df2243f16f7488fe17b60a3b0f71831cc1865243f860082e24179a27ef188f82d04137617bb0add87eec15ce0907042b82b246c022bb711164977e18020b8905a48f57c1aaa0cd51b0085e5c10ae15bb0fdd85fec2f7630df0b7c87d646bde27ef188f82d0261bf0c0116e785974705e0c891a6782d0455a616cf057c8ff3a7abf2c5f047c8b97c5bde0bcd15db834cc77063e5316e74b97e18022def05e689fbc623e0b4115db8ef8a78bf0bdb0f714b17e5d3e09cf067c88c3c763e0c0106998b7bc179a27ef188f82d042f76211f1b0287eec1a16359f842b8967e655a3de09ccfc36242dca1f951b538871c1a912e9f9f0f8dc7c585e382f06448201c3f761e270b6a82d943eca1dcf0b678ea3c15f22f8f05e68ff3a6e3f16f9118f8ec7e3bda0d2f0b168b7ba463f2def060082f344fde311f05a08b0bc423d311f8b308ceda423f381f05c44f87e18020b8904b88d33c79de08890b7c8b7bc179a3bef13f782d04703f09bb0bdd856ec3f760a271ef08dfbe125216d493f7c3584676d3bef8b72820542f9e164512cc87daa5bdf1f591af7c7aac2b561dab0bc58292c2c960b3b0fed824ec2dc63aef8f71830cc106615f310e44f3be51de1ded0697858b43df222069477cc9bc7ede0bcd13e74fdbe56de0af90b6787d94585e16d495b7c2e241a662daf0ee78ea3c70de16d5061483394131217fb0add85e5c3f6609f30f598a9be4b320b3a9937c289c3c4e15bb0fdd826ec100e2dce9c37c5b94102a17cf1697859142f1608eb05ed828ec109616e3041985cec66d12daf8699831c416ca09890bfd87fec100e15bb05dd87eec2f2e1e570f1385b54595e1e1510304b2be1a6616d50b7287854102a1fb30be782c745a5e178b05ed828ec3dc60c3305e18284c3de52d2f8fb582cec3c8a392f842987aca525f0871069487f842d220a910b9785b3c3f4a2e010b11821ac7b02)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3601042b87eecfe12708938389cd4418a60b33111f820cc2f16629106cd8316cdee170898fe28289415ee3301047b5fc2614ee0925383899c84b6117709862987e4cc6616709869d8252c14565b0985b49a182d61308dd2df885b8c17b61fdb0bc58292c3ed60d9b062d8596c10560d3d06299a424cfe20a76b484c34b4c412710986008237418da086d04da8280c113a080b0bae8c3042e8a1ee704c482bdc3f7616a7174082884101962098fff9bdc4f81308750636570262fe20b40b604c26247bc20a291f485502619ba17e704cb9e0262f7a58098f1985df42c654809866e859d42d3a080d050685d743efa0ae70bde856ec3bcd57f184ba82d02cfe30b690b129a182f7e30b690be856fc611ba5df10f7182f6c2f160d9b0b2d9adc41a795df1846e96bc4e3e249f10b9d87cec10960a4b05cd8256cf5e149f1b77887acae3e308dd0b5185fcc1a7a2f3d0f2d57bc62d3a5370b778d1dc411ba0a9b0bc58366c2cb67af1b238834f2b5e308dd05fe857cc1a7a165b04ad85e2c14960a9b0f9d9ddc299e308dd2db8953c61a7a165b0f2d8256c2f16084b052582a6c17b60b9b0f9d87b8caee216e2b7b8c2a7410d94f71a2389ddc68ee21eb2abb8d1dc4b3621eb2a3b8c79cc18e609acadb8d95c4c6e16b718bfe9a94296e317450b8a83512a6e3702121b858dc6176a2bcca1b8c2e242d3a2c2d0bf8877c4619e0ac8aab8c2da43c116571b5389b9c42dc60bdb0bc58366c16767e710f59585c62e2a1f1534305f9c63ca65e7185da831b2dce308dd0b5185ff417fa1eb30b9d8212c17360c6cb538c79cc18e642710b7193ac42fb5427184d682a6c2d36178b04258596c3c364a50b238c5ff418d944718bf9821b2f0e3092d0507561c62b8a35ef30389c1c6c6620b333358581c611ba73513c008288c18e60c330b1d878ec10960a4b045582dac3fb60b050b7185c643ffa1f58a1d8d26c4c66232a5051d878ec2f160a4b06cd87f6c2dc659b18bf9857cc10d949b1846e82b74e6a256b10639879cc1866163b2758c212c2d3609acab58d6d443dc566b1a9a8823728d6308dd0f7187f6c14961e3b04198200c579962b184008362411ba7d31057085b84136e0c8b379882b7481621ee30fed8292c3c761e2510d89cd428163643139189814417a16f31846e91cc489a209351a3c59cc611ba4731869e8596c2f160bdb0b7187894447e67a0b198d6544faa143318f9d87acafa6308dd3b188330c15867531867182f6c3fb60c3b0bc58292c1296162b048d8572c10021df51c968fdec19820830a718cf5cc3cbd76318645958c6d4626ad0b318c27941a914631a0d087d72f4630c730f3982eb2d46344d13218980c2e46308dd0bfe82ff42d4615f50f598346c18e6164b049d8774ac8630b3b0f9d85e2c1496161b05ed8256ca0634a510b71580c611ba5bd10afa8586c1a366f510bc58592c2cb6093b36e8834f2b7a30801046e977443f6a17fd37a891b4462ba1df4aee8cde6c11b96dd18b5182ff43d661e130ee95974617160c4b0bc58292c17b632230f715c7463f660993105858746725a083137688b4f41a216ed186c482f243d920bacab68c2cb48342175ca368c2e2ca1a20c4aad68cb6742be96ad184008237419161ee315e68d1e417b6178b05c58596c176a0d3d059a8fcf289a308dd0be1831f410fa1df537289bd42a1a3178b052582f6c3e767b50afa8c2ed42be96f518b0d8246c2f160a4b059d87f6cf6a32b6d0b7156d463fb60a4b0f1d888a2e6a32ee934b054d461a7a67a118bf8596afaa308dd0f59888fc2f16165b3d10834f4186629b11bc05654611ba0b3b0f9d85e2c14960bdb051d8256c45521ee2b728c586c1a36178b0b2582cec12761eb30af98774ad4a30bfd06365294611ba1df517ae857d2c4a308010efa9514419822b1d0b2d531461a7a16a30f5955146100208dd0efa857d467020cc1069e820c42ffa60518ae58f9e42dc57f91b34895e442f16162b1c9696e42af23161b05ed888fc67026960adc8c23742cb679910efa8246c1a360a4b0b2587f6c127616e30419830cc2be60bfd3d105e646100208dd1e5c833041a7a08310f658572c1496094b048d830ec2bea17fd0b7159a4611ba2cfb1fbd830cc3dc616e30639821f4cf416291851d878ecf923178b05258596c16761fdb338885b8ac9230cdd06998270c3b860d78b448c5d0c2d0548918fe19c2462c6a3478a848c237416761f3b0bc58292c17b6095b16c85dc461a7a16a30b7159c4611ba0da30f5187acc6f020d3ca588c3364ab4253118fcc834f2c623175d1eb682b9afa230aa30b715744619ba51110699534461712169720888c642ca230cdd0699824cc2c66090304098582c13a551118ff18204c2c65411185c48265c172e1fbb053d87b9c140e175d05d487a22f4230c0105c4833741a663e910fdd827ec100e1f870f8b8265c52e61e8904c4827c4175215f10ad4879c42eba0c21057385b9c2b760bbb042382d1c2f2e1e470fd9832e42bb273e10b19878cc2efa0d92b9f0c34cc16a60a0b05ac85de2fbc30801054085a0442794de1a6b087acaebc30c010f7d85fec2c8e098938f0832e418421e70b8f0c30042f821e70b0f0c3004171209bb0b0382d04159209f10f448201c3f761e270f7385b5410d2175cb970c2e243eca54e1055c8791c17761ffb0b739d38663020988aa70c2e2410521e2904c487d7477c20806a470c33741a661fb304ce9f70410c60a631ab05bd8614420a4ca7b0c7dd418c61eccabb0c36242dea161b0bc5858ac1b360b3b06a487acc15e2095305365f58618020a3114a98d3629ac30c230f715d58611ba162310bf87b8c3cfa35b105ed5a586cf4216e2a4b0c23742bc61de30fe98322c71717e618645895ec3dc56e61866e82c0c16b1766185dd876eaacc30d930b19599862f2e0a570add829ec19f60ae705838b202a4c32a6105a3589862f160a4b0b2d87f6cd8c31ee30b7187f0c54455461846e97e8488c308dd0bc18260c1a796861a710829da90c308011bdc82c245cfe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21732274511e618020b8922dc94ee415924c2905948891c17521e710bae85d042f8216e7195582eec3c4a1e470be39fd6490320873057254ee61a6616070583856ec14f60ae7052b85d743eba099d1c48516e617120d3310b982b242c0e0b070add829ec15ce0a570bae82674b4714eb9860082e24169254e13a7493ba46ea616d50b729006413121e890438831c414521f5d1ef082b9c2dce1fbb0add82eec2d4e17e705a387f1c3f4e1e47269c82d043f420da131589cce4efb21f1f0b899fd645f7e0b331c968fc3ae6730cdd0406828343efa17bd11308780cb8314d398600833743bd20bcf0f9c820943d9e0c19289c524e6110a20d905b5544e66bde3700b09cc34cc88720d2d04969c0e42f7e1fbb0f1387b9c10ae72392d1cc7ecc10e61e253fac5c8e6171209f304ce83574125216d5050a9ff243f8a7f5906119f98288730b893dec82b24120e48398fdd9c0e61a5a092d0bdf9df6410667f590f1d8308c4ec577d98fe282894ff9233010f8f5ef6616520d2d049685efccbb208733fac87f14144a7fc90f8f9dea4182a17651f8859766b7521f95276c87eec2f7609fb0403826243d1222470f38857c4ddb31741195553b661b120d33042b82d5ce1b21fb3060e8217413e60b0b055185b8c17b617db0bc58212c2c56171b059d8226c1a921e0d0f598784418461e8cb86cc34cc3dce085711f083572feb37351383857d6618020b89066e8798c16927a590ef482fa43fd20c41045e87af4c0527b6932b4834b49ed20b1d1fd88573c102a515906ae87b9c3f760a1704cb9c56616861e32a8acc5a742e9a0b4d06bc82d1c3e8e15bb0fdd85fec17f64659860487a22f4b30c0105c48237419ba0d332e4c85fec3ff60807050393324fd9215bb05dd87eec14f615fd059e823ec168e0cc704d387e9c2f2e1e870f6385c5c3c4e1ee705cb834f42c661e330b2d82c0c3c060d030bc582f6c3dc616e305e1824b4165a090d20cc835743b9a5699049482c742f0216d50fd9878543da141998699826742e9a1fb306bc821cc8431569985c4834cc1aba0929051482c742daa54a906c987ecc15320a15127157266171209890f44821c418520a2904008300411ba0d2d3a8c87eec2f762e812a0482d042bfa1e21069e8596c12b60b5b0bc58292c12960acb0f558586c12561e4b05c08e4b49a3265c9042f53466725a6250ba8cc300411ba0d33048387d1c184e1e270f7394f242daa0d5d04d9821cc2d3a174d05a697064168259c92364820542bfa0d3d0b2d85e2c17b616e3210ccc1e44f360beeae0cc300417e217a106bc83452a8330c0104dd857ec16820bf131548345290330c0105108308473660cb8a00cc34cc2ff608071860856ec3f760d0b0bcb8967a8fd30c0105c4833741a6609890f44821c418e20a2905a087d747bc20bf1057387eec2b760bfb0f8b8265ca812160705a387f1c3c6649a90f0198aa413660d14a774c2e243c4e09270fdd829ec100e15e73a705aba6180274e91f4887eec13f60807223482624a65217810f385d3a617120c2904948c54a89d30b89069982b249a2216071728858cc2b760b67057387d743ee61f1ca7b4c2e24e2521fbb29e4828a4d2d17b6985c4834cc92d2656905648581c2b7617fb058b85a5c131216330542823cc1b25656985c4980a418520ce534b4d94a41311496985c48798c2daa0a270b138789c2b760bbb0fdd8581c2b8e1e4704038285c132e0ac90562826243c6608290fe782d0c3e720bc50b9687b3c71c61f2eb234c7894106544698600833741a6617bb040387c5c132e540905a0826242c660b3d04799e722ef5317bb040387a24448e15f1048f56ea6171238113cd487eec100e1e890ed485b542c4e092705dd829ec2ece15e70f8e83572f3530d330f138215ccd0149a9866e906a42c660b3d06c9506a6171254093f6487eec13120a2929e455aa618022e8105a0834542f420da1324852aa62dc66f5110de8fdeac5530c0104c487a24859259c93054836841af154a985c487fec100e0bbb0fdd8791c3dce0ab90f1483572c1530c010bd083022fe530b8906ce834b42eba0ae70f73856ec3f761fa70403827342b521e88b994c587416e5532985c482624150a16330b4b856ec9a5309bb0b038891c159165298ffd8281c17760a7b0b8b82e5cacc171298f8b8265cacc16129860082e24144e16270f13856ec17761fbb04dd8581c2e2e080704cb826243d1216333ce482d0413e20ac906388364a98530989221487a22a8532247063882b2288530b8931648ba02b0531f9106345a0a617fa0c030b718e64419b1602985b28abb280530c5333985ff26c562085eafe4c2c741a5a3de0a7e4c200419b208250418823643fa208c11531858442e3173c98f1283362a7930d330f1387b9c10ae16d51208835729b9308010efa87b0415b165c9840082f147d8179c985388364ab3930c0105c482b24181208710efd9d98416817ec9866e85fec140e15bb053d8779c172e7808a364c337413760c7b0add829ec2d2e1fe73c0458b262be27e48a164c3004171217f130a45b3261a5a6f48a664c281cb1920a7b0f2182e5c3c6578c98b7987c72b1930cdd0bfd8281c2b760a7b0ef382e5c2f7a09430f195bd261712256336045dd2619ba09bb063d856ec14f616970ff389bf43c6573498f9688602a69309972a048790c3c657d498f72829e2ba930c0105c485e5c10ae0a570add87eec14f617fb0bdd82c1c13121e8930a4c2d043be27e49843882b22bc930d8906328ec043e261f8504f282c1417620d48ad24c294418a21fa2a524d98c42c8972498400836243ffe0931069882cc42e6209770f078343c3e1e168f0f008312499e2080f3f4492a242b8a7789059282bdce0e20a5330c45de2611ba0a7730c49662417fa0c030b7182f6c3fb6178b052587dac10561e3b30b88591415ee0d25047b9cd4412260c32acc4c23741a7a165b0bc585f2c1a116189ac388e2e410657e898ef6829dc124a707139a89dc2453f608330f71858ec71624770a544c7ffcd612) (ReplayFast.packedGroup 6 0xa0d040683634116a0cad0bde8780c12060acd0f668342c3f3a0da104b65e75619ba0d330b8e87ecc142a1ff904c285a1413fa1e92af6ac362411ba0d330fff9bd94153e45550fd9821ccfeb24901056e8f2e41a926331346a9f9542e3a1f73040f835fc1b0a0d130fe182064565968d58400830043ffe0d29332087f842f160b8b0bd585c6c942a0d7f04c885a443ede0b411c968208c3c421ee31b4e82e042fb617d1058c8212c2ca2086b0f6c824e28aab1fff04f9828543c2a63310b2f8207c14a60c5918895f9561a661e15040a87ecc3ff21f7304c25995619ba0d330f3182ae43e720cf31ca95c95680320bcd0b7c8200411ba785504ea857543baa175f065f826fcb0297855846e92e542bc60ab30bdb82a3c92c20c3305e1828ec3c76178b0525858ac3d966b950b1196e56125a1f7eb5cad879419dd4b95a9ca95c52e72b50310f7154e561b1216a50ad282f7cc92a0d2929e487f84e52a1edf0b9687e3413220adf0f79829bc14260c33051d858ec3c76093b0bc58212c1496164b0b2d821ac3fb60d1b2818834e2e52b4ae506198284c2e261ef3068f836141032173914bf829bac92b0d33058e834743f661edf050a8785495ca0b9f0aec830cc10660a53360a9d58414dd5715bd72823741a666915058e87ecc13e61e150f0598cc415ba724920149fd64c5620833111f878ecc522178b05259e392d22b08dd069494f243fc208733fac82b7479726331332085e2c2e364a1504968283cc5620d2d0bdf5285610020d890fe19cf9413c21e0d31488efc2d82b0b89066e8798c163a1e292f728e54c3e7158158699937941a7e77e5058e87ecc13e67e6105e18588cbdca1e6ebbf2c34a4a7921fe139f282f0c3de60a1321f2830cae7cb1ee30b468e1e42fb543e5849d8592c1a3616f51182537962e5a0d1d0f1f834a4a79216f50fc6821ccaf426f5105099b942c3cb5ee5069487f8460ad5ee585c4834cc163a1e290fd982ae43c2a15d8bd72c5c3cc5626ae58696831fa95cb0a3b0f1d824ec2f160a4b0b258596c3fb60d1b069687b8c2dc64a51056f5e396c272165b059d87f6c45420bd6a872c23742cb60b3b0b5d8c0641a796f658fff827fc2bfe1ddf045f87be411ba0d330fff9599414761e3b0bc58292c2cb61fdb0f7185b8c82ca0add0fe18208cc6620d7f0fb7827cc13221fb30b8e834a282cb0d330fff9fd647a4208731b088207aaccb0c33041982c4c80517a65851d878ec2f160a4b0b1582faca78962658fff82f34803209ff0aff87adc1a1e1ddf045f858b410fe1ef922d2828b41afe08010600833742e2617b10619828ec2f160b8b39d282e042f7a1e211799832d4168173a584008300419ba08b50b06823f42f620b810f1082d042d221620a2d2c5c4c18020d89066e87ffc18660a3b0b1d878ec2f16084b0525858ac3cd6165b059d85aec16d6169b0fcd82fac1a9268a50fde85ef45e660c3505d6830741a52082135e287ad418ca0d0d0f0e5a29611ba0d3d35e283194cf421eb30bc98327418156f2586c482e2411ba1fff0658821c418e20a29041491b1413fe15ff0f5b8343c155e1ddf045f82a7c144a17130619828ec2c761e3b0bc58212c14960b8b0b1585cac3cd6165b059d82dac1036169b0fcd82b6c17d61fdb06a498f14c84a0d3d0b7c9af14f84b0c650fd28f7a4e6421e230b8682eb2c84b16f935e282a54162a0c650f598200411ba1fff051687874175a097d0b9a83274591e0b81153182fe42de209a8b5e2c2c1417f209e529e2ce4b42f2963c58fff957142df21ee31e5c8de043f86313caae2c23743ffe0d3d28e2821fc2df21ee3391885b8aa38b0801067a85be4feb21ee33c0095c8418467a310f6087cd28d8b0801046e93514fa8a0a2535a29d3148a8a09d505ea85c4cd98b0c331e58856b2e98b08dd0fff8578c17c617e30b99830cc2c761e3b04258292c16d6169b0fcd87f6c160a15ad04d6832543c3a0b0d044687b8ad68b17130619878ec14961fdb0f7c8d0b2fa8b099f0b4f82c7c8a894d458400823742dd215e91c17515168e0a094d37c2824b41a5a4e450f4a828941a3e08f70f8f87f5cfa614e45ae229c9143df27f593924900a410e662b1241c94f22e48b0d890b52826941a3e171328d05711610020d890f7c92114b08a0d310b988792487615845b158858dc70b548458f8f85efc16261fc3125c50116c56217bf14fd8d642df0b0c01066e834cc9dd237530fae8f784bde216d505a082b9c2dce1fbb200c856ec17760bfb0b9385a9c2fce1f17054b8ba043d12084705a387f1c134e1fa70bcb8791c174e1e573054836843f4248f93a429e2143f7a17bd04c9889841a2a1fb30631835e43d9a09d9105882432e90b1e950fe29c224173e7fc8bc42dc2142c6e1ef71c2d82b7ae10b0cdd0b7c9cbe4e49262b1059e97be480521f370f6982764e6f147058400830041b120bcd27748dd4c3eba3de10b6a82d0415ce16e70fdd85b94803215bb05dd85c9c2d4e17e7040b8285c3e2e0a97174087a24108e0b470fe387e9c2f2e1e5704b885fc42f420da10fd09601491f27ef90fe28594c7ae60a3b0bc587dac128a09a5059885be4dff15805866e87ef42f7a48f90f31889841a2a16d306319a242dff348f92bfc858b43e6d57f986c482374fdf21fc50b298f5cc14761e3b0bc58292c2c561e6b0fb58366c2cb60b3b05f583524128a0b45069e877e414060a6d0b948327483f33b010f595fbe62c5a085eaf7cc337472c20d330aec859e43c2a1ecd0fd98243476120d230f265cbe611ba0cdd069985ef4132615fd1130834f43f66165b043995e842f1667a105e18cd9291f30cdd069982034141a73390fbe87ad413b215d90f0a9c742aef30b89061487d94131209d90bfd856ec108d73798600833743cc64eb926888fa443f7617bb04fd8201c2d4e17e7050b826243d120971223c87e04117a1ebd263c98ac4c8d20d4305978789414761e3b05069fd642f160a4b04da82cccf0020d9b062d82facd8f37f210536531e62c6664790542879c2c8f3))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e270fd985b5410e616e505e287d643d5615ab0bc58292c3ed60b3b0fed8ff0c3c896e9d974087eec188e09470f1385b54102a15d91ccf8273a953b0d8905e287d643d56178b0b1587dac94916c9d8600833743cc617bd0ef382f9c2fce1fe70add82eec3f760a7b0bfd8305c2d2e0c970483831ec13121e89366490b2416820bf104e99c562963b08dd061e8ffec18fd631dabb0878fa863b4891069e5f47619ba0b3d2ff69ba3419260b1d340e85b54943a16333f64950242d2e1e890fdd856ec120e0c470fa38309c3dce095706ae95e84169a0d2304ec95062943b4c4d12d087bcc6c3a16570f2b8255c2b760bbb0fdd8581c112e1ffb2614971341311681d8b138789c17761fbb0f2b8265c4b4257a0aff6c2e241a6609b320d48782c2c1616d50f138249c3f760a7b04038579c13120a2906ae5f7b618020b89066e834cca9c24ee91ba985b541682401904c487a2418e20a2906d082fc42fe23de10fae87eec15ce16e704c385f9c3e2e0a970add82eec108e0b470fe38791ce9da0b3d2a048782c13a574ed866e834cc2f7a25e10b4c8c5cc2ee61eb904d982764b832170323f45fdb618020b89066e87ffc13fe15ff0f5b8343c155e1ddf045f85be4f75a16d505138589c3c4e15bb05dd87eec1376160705a38779c2f2e0b270b8b8201c2d4e4c2904c487a242cbe08710638828a412e20b41054f820943f424c6d05e6858b4145a087f06bf82034141a08b50f2185ef298db0cdd069987ffcbf5a09b318b982cf43f7a540920148282c511e081f3fd6c7b94cb195fad866e834cc3f66414d0afe82cf4845a7d4cbdd6c5b9418020b890fff9b7d4196208710638828a410520a9f26168779c17ce17e70ff3856ec17761fbb053d85fec2d0e1647065382c5c2d2e16570ba38209c10ce08e7064b8241c188e15a7063d87a2416821fa121648368417e2165f0ee292cb4179a162d0516821fc1afe080d05068790cf65a1f9d068a8274c2b9a16cd0b19859e4131a0a13055c9c0b2f65b0d3306858242c2b994b2d866e834ccea5a0b3d2e968782cb0115d2dbcc68274c1926404cba96c33741a66512d0f058274cf31a15fd211685c0ca199512d8699858cc14260d9304d985dcc3ffe16990f5c87dbc13b21fa5060c97064110a0aa305b58f6042dc5422d8fff857f43c86694d043f530b619ba0d333e46956341366414d0afe82cf4b39a402cb816c7dbc3f4a0c19249c500b63ffe77cd0f21821fc104a694cbbe6c30043ffe1e330b4b87a5c1b2e0b970add82eec10f60a7b04dd82c9c3d4e0a0705a087a2417e21fa10b2f87714fa9959cd8600833743ffe0cd304698220c120617030b2f87714959a0b4104dd876ec2b760bbb0bfd877ec8cb14acdb1a687eec188e09470fa38309c2b4e0c6706738255ca19a1e890ffd8301c1776087b059387a9cfa9950cd860083684b83209d93ba6882c4121a6274bba6c34cc2ee61eb90b4c87a1c1b0e0bbb053d82a9c3e4e7d4cb1a6c5c9c2d4e7d4d8fff9a53410fe0a0d0606878b43d69654d862591b4414960da321985a53611ba279b069e8ae747c2255a0a0a6c33742f7a0c932026931344b421ef31b0e8595c3cae09570add82eec3f761607044b87fec5d025c4d8f4490b2413a54c4d860085a5c172e15bb053d826ec112e0a0705a087a242fe20bf104e95013618020cdd0fff95024fd9246c90b1987eec3d120b4106cb8255c3f42087b1d8487bcc3d4e0bc305be830343dc6267b043f55636a36a798cb2c6c26644e060b44bcc6c33741a661fb3374685e5c10ae0b3d0add87eec162e3172b746c30041a661fb30bcb87e5c10ae15bb05dd87eec2ff60c970bdd8ba04fa1a5408be46c7ffc179a710d2a46858b410fd548d866e834ccc11a1e4336868782c11061fb31a0e82832c11b0c01066e834cc2f7a094336868782c3f6617970fcb8215c2b760bbb0fdd85fec192e17bb17409f4363d125c0904e95b43618024cc90f199dd243d120d9705a087e8410f61ea705065c43618020cdd069987ffc1366162d043f948342cae1e570add82eec13761e9705a09c9d4801a17bca906c300419ba580d0bde8790c801a0b4104dd9dd242b760883065382832b01b0943393a8ec241b2e160d043d87a9a801b0c01066e85dd43c860a0d065387a9c2b76087b0fd387d9c180e0d970f44878cc2fe20da10b8187e742b996df5866e834cc3ffe09890bfd87fec100e0c070503856ec17761fbb043d829ec13760cc70fe38269c3f4e1de70bcb87c1c3c8e1ec705938795c14ce1ea705cb9a3d4179a162d043f933243c161fb3393a85ef41106090305065a3d61a661fff295a82a7ca36a1fb30fff82094d6ea0815040f91dd440e2087ea3bac337499927275103e5add617120cdd069987ffc2cbe0d1504dc985d43c52171d0fb9833cc1afe163304998240c2f7a08fd0f5c8e38c3edd61758600833741a521fe1343a93324e4ea17bd04418240c141a0c0d363a820843d69727586498250c12656275866e8234c2e061f9d0ee65b1d619ba178d0fc687bcc19260a330bde8220c181968758fff9bed413221f6f060c8a48c725a2fa304185bed63ffe1e630486835fcbb6a08ad044887dbc3f4a0c190b118a5fc16721ed91b2c87eaabb6b0c01066e87ffc71c61f6f054882d0415a24f610bde8324c1a461ef2a8dac7ffc13e60a150f0a8597c103e1dc504cc833643d5615ab0bc58292c2cb60b3b0fed8c282a56b0d89069987ffc100a50b5054987ecc142a1e150b2f8207c57420d4905e28266415e22202a85ac26144ada1ff8a05adbc94131217fb0ffd8201c180e15bb05dd87eec10f609bb04238331c3f4e166704b387d9c3bce17970b3d87c1c3c8e1ec705938245c2e2e1e570f1387a9c2daa16e50f129b8d2826b16230f718d0341a716e358400823743ffe6c350b7487ba413d215e9056b879dc105e0aaf0f5782ebc120215dd185f5b0d618020cdd069987ffce4aa09ff0aff87adc1a1e1ddf045f85be4bdaa0bcd3132858b4145a0a9f043f835fcf3aa0d290b4882d0412ea) (ReplayFast.packedGroup 6 0x21730bae82d0415ce16e70be0828847e6215bb05dd8e6cc101a1ed305d38593448e21f4d3ee05d98e18020cdd05a087e84c3857a638f598214c17a56a638b898227a94c7342d0f2f85db43fb6165316d65f18e9a520b88ae31c200411ba09d505ea82c7c2e26176d36625e18e685a169f0bb685c4c4f317063860082e24159216070f03856ec17761efb0efd879c42f020c08a3d1c2d9c15ce6da2add1c322c2eda7244a5d1ce23c135573a386c485a942b4a1edf05378322ceb456da386ae9e3241a6575a38488904d2ab470b8905a485b24191646a2acd1c306415b169a3af518f844573971a38bc58292c3d560c4b04ad97a8e11ba50c3066c8216415b20919069e51a8e17120d3328e185e943f2a0c29049482d943eca0ce50b1495de4131217fb0ffd8201c180e15bb05dd87eec10f609bb05a38331c2b8e1de70bcb82e9c3dce1ea70bfc87ecc13e65bc30f7c8300419ba1fff2d1182f34e9d21eb706878777c153e0a2d06bf9cb0c196a08b505a085ef412ea086305068789412060b030b89825e4158a176d040f8597c18661ee53d325688ea44644230fff9e08c3bbd52238fff857fc19de099f3a7485cb43efe1623051285db492c14423ac119e08e1a5a74e8ac11c7ffc13fe0aaf045f87dbc153e08dd051285db4acca63310f1d82b7414967f590fed8f6b2b7871fff38e1827fc2bfe0aaf0eef822fc3ede0a9f043f82be42c5a0b6d046e82894c6620add23588288cfeb171c384ce83572a387176d3fa15870e141a080d0fbe87ad2bd8716750f365bb0e2c4609111b4e85f42ad87081505ac835e28d8717972ea4856ec2fe24ac38bfd87a22e58739b30f2654b0e11ba15e30ef182f4af9870aed0b3f5730e15da0adeb661c2bb418fd4cc3976182372e987084b04655530e100208dd05c09430c51b2099f0b4f834f2e1870b6d0f1f5430e10020b810f0c82b62fe8740b53fb685be4180208dd06999480c2f02087104c485fec3ff608070503856ec17761fbb053d823ec170e084705a38331c2b8e1fc704d387e9c3bce17970f8387b1c122e1e570f1387b9c172e16d5200c82f34fa066c430fd997f24bf061de305f182acc2f6e0a8f237e859fad8870cdd0699826ccbfda0b5306858242c3c2a53c90f19834741a06090d059687b443b995f83866e834cc3cc61fb3043982c741aba0d29044e87f842d220a9104ec9460c2f7a0ca31e4e97f242ff2174d05a692c748e06730304b89b9f483067de10f9b5460e192625a10f795060e10020d890afe9b4f415265fc920be90a0c12620b310b989c92411ee080f048c82094a3794283a04197f242e9a0b4d06b798d742f7e47030b11830643f4a5091040a8f0343d660ba305f75020e19ea417d0ba682d348e060cd3040a919f4beb14703866e834541af20c833730878cae6070cdd0669878cc16061ec4be81c2004180208dd069985ba43dd209e9041787abc175e6e030fd982c741a52292f0fe08773cbc070a9306c25b80e19ba0d3304d997fb43c2a53c9059e884cc139e0d1d312085b3aa4070b8906999f7b4179a7d1d21fe826ccbfda0b53309493da42daa0c71050a87854131217fb0ffd8201c2b760bbb0fdd8211c198e1e870f2387b1c122e53c90aec87fe43c520d1d332a89e0a87fb6c9d0afe9997412e255fd05d794172abfb080106c4907f42d02094904db85edcc3fa092d065b587f6498634e0a0fec2374b9fa1de305f182acc151e46fd0696859fa8dfb092d0fbf92bf4d5fb0a350efa52bf62c36091b0bc58292c2c56273d193d573f610020c0106c482e241a666a7d17408334c17e21fbb05a08311c128e1e270f738215c137677490b6a87ecc2b760815058e85fec2d0e15d906ae82624113a0cb10638820a4125a16990f9c92c74dcfa417d273e82cc42e627249047b8203c123208252ade505f63dbe0adf19b6829badcfb34ad0f1f539f6ea32467d05f78b1741add467d849a8f1e4633a0b6eb53ec2374f47a798d043999ef4187a16b30b8785b74685a1e5f0b4f82f6c2fb61fdb061d8771490fb178b04258292c1296162b0455856ac2b964fbd9c9693f242f323f42b3dec20041b124ebd04c0824c4166217310f249c92411ee0af70ee282464ab7a75bd86968203aab7b51bd12f087eec12ae092d2bd08283c17867090a8dec284c2e0a176b049a8252c133615aca75ec3624fa7a16a50ad285d7c173e0d1f0ee2922f4c7ba1e2136ae8ff34100208dd049687b7c5eb2178b05c58596c17020d3d0f1a8f1e2917b0c0105c4834cc2fe20b4104dd856ec2ff616870b2385a5c13121699369e820a42ee6092d0f5c87b7c14de0c1914bf5f4f69a7a56dd0bcf5b4f643c20cdca69ed98f41802613d0f1082d04c7ba09bb0add9e63415ce0b1d160e584f61802543d046985fc49ed20b41058e8f4741375663d85e282094123d7a3d8699831c4131217fb0ffd856ec17760cc70bcb87b1c3ff21fb3054982612a87b603d2c1e9f9741a5a085eac1ec2064daba091f06388ab8c1311603da16e8262418e267dd067a9f974daba092d31ae59f761a5a1f1f36ae8f174a1221eb304a98a9e4bbb963dd860082d0479b20c08aeeec36242c561f6b3cee835242f3209e505a25e7761b12162b060d8366c167616bb06a487acc13ca0c9d0605829b41b460a74ab6ec200411ba09d50aea88c142dea57610b0d9bd442fe62c04a16ec2004180208dd069985fec100e0a070add87eec14f609bb044b85e5c3dce0b9705a087ecc3c420b1d2fe483574113a651104a6824b41526735d04ea85754c639735db1ae9b574cab9635d846e87c7c113e279b218e5b576100208dd048c878646b01655dbf2e85efca1221eb304a98bd642f160c1b06cd829d414d97e5d84008df0c52460ad905c08f8449a31665d8600834cc3d1217fb0403856ec3f7609bb0f3d87f1c2f2e1e270f7382d043f6616d5058e835743eea174d04308dab43cb20d14a82ec200411ba0d330b7487ba413d215e9056b879dc105e1eaf04809ba742f9e4a9d04b887a242ff608070add87eec2f2e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72490bcb8215c14ae0add0f12856ec3f760a7b31989dc242ff60b073800820cc98520a3b3bd082bdaa1970a772fa593d2cfe970d95387957d2e3c120995068453d2e2f96082b061585e2c1496164b0b2d87f6c1a367394b9a5c2e24c4e60d32b1a5c29dc2c4a0d091c849d52ada970d9539259412aea971ee30fe19e1c2ca97764b27259c52c3fb60a4b048d9112ae29708dd0f718de0418fa1fc3053e883644cb14e4baa7882372ec9775bd046e97d4416366f5104a587ff417560cd8b925c237456da0b3b0f9d85e2c1496161b04ad9112c1a7a5f513ade5112e1a5a080f049a877d2d097177505a05212e9b660932b825d0dcce7e5504b846e87ffcfae660f323799f62c3e162b6d0b9d87cec10960a4b05cd8296c12b60d3d22859b1cc10066f70bec5c2374a9165e8b34c5858b4ca16178b0f5582f6c5f860cd8b4c5c203c86e63605044e8314ca5e62381043657a2e11ba0d3d0b2d8796c2f16084b0ff582a6c2f360a3b050d82e6ce916080f21b98d814113a1fad2f79829d2e917162d38385522e11ba1fff28859c42c101e790b069e8596c3cb6095b0bc58212c14960a9b0bcd82f6c17360a5b0f9d9742c3f9a0c2d298582bd47f79530b8fff831b43f5a1df3054e5742e2dc61ee323b88fe042be64f70b285c366c9215450b8629831b2f2170c5324858cf341065490b8629979c2e2170cf531055442e11ba1f253924823dc2e260c33051d858ec2f16084b0b2d82dac2d361f9b056d834f4f84a0b04b105c2374dfe60d3d2cf98596c3cb6095b0bc58212c14960bdb051d8286c17360a5b0f9d830cc10660a750fc996482dfe752f30bc587dac1b360c5b0fff8314cd8e6086d388482a72e7e70b8912b18828cbce609890f4487eec120e1ee71ef085d7414520ba90564567ce11ba0d3d0b2d85e2c3fd60a9b0bcd828ecbde71fff3838830cc2f9a1e130f9a8c9628de708dd053b9c3cc1a1217cb33908d6c2a5e708dd0f9587aac14760c33041985c4c18060bfd3010931cc2e3178f386ba82dd4d1e717bd055a82d02e1e70b9529b98adb2c1e708dd0534823a4d0c217cb061585e2c2c960d9b0b2d876ac1a7a0cd906018280c18d95373859d8c364d0c14373a8b983002fae708dd38b9825f42cfa0ad90f55876ac2f16164b059d824ec56da0c32b8b9c322c82e551738b3083584168141738689971cc18655e738bf38265c97654e7385c4834cc3bce17e70add87eec15ce0907042b8f7842eba6273868e8247447c20ac8ae39cf2c460596c7386299f02298e71feb054d85e6c17b608e30b718588c144673210f9a87ab2a0e74db30506581ce14460d38a039c5e6417017fb38b59826dc2e1e342d118e8bf22af670c8b1a1659ece1a3a39eca3d9c298412c20b40add9c2e04d7670859069e52ece19ba4db329a4824cc141a160d044187bf42f794db3937e83372eb6708dd06a98254c1a7a1eb3048c8224c18ca0884b8d9c237410660c3306298aab2fd670cdd06998334c3ea676b38bde8324c3f6566b39a5892dc28d670b6905845eace1a5e0c7f0b3f87c7c10be0bef04129feb285670b8926888fa443f7617bb04fd8201c152e09890f44998cc18020b8906999aba4c6661df11123857c417521e710bae85f042dce0bbb0be394ccc136608f3369e8274aa6677a11057258cce171253b905645f4ce88a6603305e68fa443f7617bb04fd8201c13121e890645944cc2df27632a899c2e243f2a1da90564858b4145a2e510bdf5d8ce17127a333319c5b5442e67880bd19c2e242eda162d0697831fc3c7e167f040787cdca7720ac9261482ca492a5543385c485854102a0ac90b03856ec2ff60989383187a22c0670c8b36e9500ce11da1e3ebfe9c200411ba09d50aea85d7c197e1e3f0b7a9bd442c36091b068d85e2c1496164b059d87f6c12763aeeb6e9c2374b4a64ed30b1e878f42bc61de3055985edc2cfe7cc30ee9824ec2c960d1b0f7c886f459f54ed38400823743c4a5cd30b7487ba413d215e9056b820bc3d5e09010aee8b51c617d5cd38b7c9134ad9a70c33041995184122664d38fc98fee289a70801046e9d94c2eda4b5304ea85754197e1e3f0b7a8a7ec2c360d1b0f7185e2c2c960b3b049d830cc759a0832a5a9c2e24a2a64b1d315887cdc125a22bf1f4882b243f760b2919a8827ec100e4c2904c49254e448e6ed90f385454ec5620c7f0bdf8a7ec808a1ee32729c308cfeb176538b1b85d7c17be0adf2e618e16ab4a7080106c487a0413020931069885cc43c92170f05478203c15da1e250b7c90ec288a7080106c4833d4c1261e8104c0824c41a620b310b98879242e1e0a8f0fc48312419166e932ac982f34145a3e91050787eec2f7608070b5385f9c152e098935b187a22ab271ef90bb69fa4cd61229fb0b1d8f2e46f021ee3042587f0c4cb17e938bb697a4eee120832b749c2e241a661e9504ca9c224144a1fc50fdd823dc15ee090705438789c10ae3e91056482f342e5a15f1060a8283c2daa0d650bb285ddc3f666ec305ce960a2c12708dd30898578c3bc60be3064591c4aee270801066c85e64428547138600834b47d221fbb0bb685eec100e17270b5385f9c152e1dd304c487a24d6c60a3b04b89d98c2f160a2106cd82034136a0c6cb089c34b47d221fbb0bdd8201c2e4e16a70bf382a5c13121e8906589ad8c18020cdd3b3185d0414e20a210f128bcccbde217bd2dd187ef42df2681306459538ad0270c8b05c4834ccb8c6786339509478ce0c60b2905d4885cc2f4a47a30add8269c2f2e090d3f949c78c145a0cb7044f9578c2eda347304398fefc2fdd55e385168227cd4c6176d06199e994d84230a2b8f1c28b418bd51e3a2148581ca77215bb051382b9c2daa1f5d0bae85b94659a0c1d044e821cce9c650e50bc587fac15360a2d353187cd42eda0bacba71c5db4cf4154e3ae319e18ce54270e3221494ee42eda45b8b871c2e24e0c60ba90ad4885cc8f4615bb04d387e9c121a09cd055185b8cb6c7176d14fd5ad8e18020b892f7888afc15924c2905d4876a413e2) (ReplayFast.packedGroup 6 0x726aaf3dc34b494f60a43204d90dccccf717bb1b0287eec133a6a7ba9d58fa4294f7487b06969c12aa4f708e9313dce90ce095427b8400836243fa2083105088784458c5547b86c48d3045ac20830bc3dd5eec15b1587b866c98eec15b1487b84dd85eec18f615bb0fdd829ec15ce1697042b87f9ca77557bb840082374106277132f519bf2c11820add0b8c54eee1a5a31fcb1ddc2004161217090b9082b0417014dbb840095f2c11b955bb841785d7c8e7545bb8400823742dd21ee9301085be4ae7551bb840082374c97609d50aea82f542ebe1df50b0d85e2c1b360b3b15b685be4a5754abb8611829cc191952bb95e69bd4418461eb30bf9857cc2f594cbb85e28209414b2673ab25dc200411ba473b0b7487ba4fe7548bb8f9483542e17724b10be5542ee191660bb8b7c95cec11b17f3b8b7c823641756094b058d9abf2ae771e251af759cee2e3208d8a39dc5be4d6757b3b85849ed6c2e116b3b840083624c2760d310b9887924da760d953a2d5b4eea9b6459b3b8d87b8c2dc60c233218929447f021e5b0bf9857cc5e79613b84008322ca9b664db3d1d94e6c8b361df50afa878d47e797a3b84008362411ba1ea50ad282924116647db0efa857d43c6a4fdb0bc582f6c3dc616e3252885ff43cb60b5b04258252c14d615db0f2587e8c6eb20b80a7edc200411ba0b8b0b2d9f56a8fb70801046e87ffc2c361e1b048d82c6c2f16084b05258252c17960d9b062d8596c11561fdb05d582a741a7a1ee30b718588c2ffa0bfd0ffe8336411b2162505e2820942e320a010f78829b2b5b708dd0b0d8246c1a36178b05258592c2cb61fdb049d834f447d216e2aa6dc58d478f164db846e91e6c2c366261048d5a36e3f864e52a46dc35947ed970db85c4834cc3b4a0ba50b6a5fd6e161217090400836242d6209b117f459d6e96b60b08a3adc29ec160d7b5b84008362411e234e8a5adc20041b1217090f588faf45fd17d5b869e87ed417016d5b840087be4a736715b22cd9a96c3bea15f50f1a9256e16420b80b8adc2e5456da0b3b045d85e2c12960acb0b0d834ac106215f50f088284475c15a5b84968583ad4b7645b1c96858ac1256178b05258586c17b6095b39ca5316e125a0b4eba2dc322cf836681ab22dd0a6c3fa1445bb7cd9e16eca9a17c332e85a16e2c36091b37a885e2c1496165b059d87f6cce216f9b8400877d42bea0b351b3659e6ef836439aa3cdc200411ba1df50afa858d43c6a4e9aa9cdd974418466d9aa1cdc237490367f6b069e5b66e18964cc323688292c2d464330a2cdc23742c36091b37a885e2c1496165b059d87f6cfd371ee30fe18308c98a14e9b8eda95a6aed3755a33e9955a6e2b6a3580b34dc20041b120a810b40825242df24f1ab94dd568cc065529b8611950ac3d65429b856587b2c2b96369d0bc58292c1296165b048d830eca061589b846e82b7410fa421b0fd15426e813608d6b04dc3294e7e5409baad19114afe37742b1b0057c6e2f160b3b15b653c6e3c4a4b1abb8dc237417b61fdb0bc58292c2cb6091b2d6852c6e1916511b0bb68d7bc19b208dd383887ff418066000ba8dc2b2c3d9615cb0bc58292c1296165b0ad5830ec5545511ba08d8da7469c1411b846e85f0c10fa0a7d056c87aac2b561dab0bc58292c2c960b3b0fed824ec3d6616e3210dc57cc17a57c1b846e9906c3dc634790fed825f46aa9641b846e831f414fa3d990efa5a06ee0e2481b846e9006c2ffa1ffd18885006e11ba16e337a887f6c2bea0a4b05018dcc2cfd71f5d23f5dcd2c2eb97beb846e87ff42d460bfd066c87aac3b56178b0b2582cec12761eb3063982f4aabd70aa90bca597ae18321fa5056c92e8c1a0969eb84008336415b2179912de587ae11ba0d3d3a7587b8c2dc60a232b755dbae3fe61794ab75c362411ba0d3d0b5187ff419b21eab0ad585e2c14960b3b05f587acc2d4a1ea50bca5d3ae10020bdb0fed85e2c14960b8b0ad58336415b2085912de583ae2b5628d917385fdae1002165b05ad85e2c12961eab0b0d8792c19b25b6b8afa9372453f94b6b8bae9cdae133a0d9d31b5d4eac1591436b866e834cc2ea608d33b59535ae2f7a0b530fd9555ae1b12165b04ad85e2c149615eb04958bf245749516ba73585b5482d70b89069983394125236cca735c34cc144e09270add829ec2f2e15e70fd982c743eb9726b86c487bd42c361e1b048d82c6cdea2178b04258292c129615f30b1587dac2dd61ecb05f582eac1a92392d0fe885e5415b21f2904b283014939567ab8b2d82d6c2f16094b056587aac3c967b2aa9d5cd67c1a6563ab8b15824acfb57178b052587aac189675ab84ad916aaab5756a90f44596ae8d863600a2d5c2374f3570cd924d594c42d35708d30bde526ae10020cd9146c901cac357162b25e585e2c3f863c5eb755d30ac13114eab863a8580aed5709110b119cf92cd570d890bca857ac3bd617eb0bc58212c2c96162b056d8272c1076083106a487b8c3c2216110f11512ae6c021797042b8295c2b761fbb053d85fec2f760b0704c4930ac19625c62bb95c352471820b80b395c2dbc13f217eebd95ce4b4ee255b2b86c4954ac1a914b2b8b778317c13f2241d063750cae10461ee30b0c91882da570a1916d1534ae2dde09f90637554ae1b12083b23e58592c3b9239feb495c26641689492b8f0085c043f120c490bb69472afc570c0105c4833743cc60c63144782d0418120c210be0836742b520b790bbc8276415061eb90ae6824b43e454c2baa1482e22e8570b2d3a50550ae2b9624c304a585a8c187616e2b415d50cc8565482b86998cc04425a0c710fdd8c54c10ae32acb7e5c200419b2367b052c55f2e2dd21ee90fac51f2e1876094b0ae5820c2d797092d115f52f2e11ba162b049585e2c14960bdb04ad9dc42db97080106c487c542fca0d49057085b842fa159cb85b485822d3970a59066c5272e2bca0944b8e5c5be4a39776cb053b9fd2c124a67092f495bb2e1a5a50cb04075db2ef5966d4b0f129952ca0957acb846e85c2c6c02))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78570bcf9ed5c3dc642d73d6b997ac18320ad90ad5876ac1496164b05f5824ecc7820bd2bd6bc788c59fe0adb0bc58212c16761deb145150b5ec6ae1fa505029c95ad9af0d890b769f95c6bde36c52eb385c4c15b25301058a9bd5c3dc6369d11b496cac3e521fd0b7abc20e43c4617190b6d8292c195547578f5085de2f6af0bdb0fed85e2c14960b3b0f1d9e98ac6af1fff043287e94d2ae1e230b6d87b6c1496164b0f4d8216c3c3a1dacb4abc7b8c6d3a17db04188212c2e960d10bf2bc7ffc2dda0c330b1d8dee410961eb10b4d87e6c3c3a16acb52bc7e942c0a72578f1182b64451e0adaa12bc2ccce0ae179f05219615c129a6bcb33cb8793cf0af0b2526145615e86e61e4f04a699e5ae0af094d35e58290cef2d40578b3a85a743fea1e6d045a9a6aaef2f63970f2799e5e3c2616ed12bd888fc744a16e30bc58276c3f456397aee38784c9b2e0b1f36cbc7c94dd554d97af4b87b8c3ce65997054d8c274d32d59978bb685ab2d32f169b04cd8212c12961deb0b1d85daca52d5e9785ed85f6c3fb6083b0bc58212c1496164b0b1582dac3c7617eb294bd792417a562978f8987aca852f0c01066e85834141a08b5065a9a12c2f79649785c485eec6c0a1fbb06ce8241cb80e5fc905645825e171243730bdd8d8143f76099d06ce9501aae2f40e7330b82e54152a0b691c968793c2c560d2b0bc58252c2c361f1b05ed832ec117656172ee390dcc1a7e09bb0bdd9ae1c2b761fbb0f3782b9c10ae09f90af79d61c148630e0ab0bc948c3c7d6617b26383434bdce1e3f3ff383654125a57470fdd82decb3ce16431291820943c36091b04258292c2e961dcb0b4d87b2c3fb608310f719c30ca38d7fe7a8f38590c4a46161b0f0d8246c16366f510bc58212c1496094b0fa5858ac1556174b045582dac3d960beb0fed82eac10621fd13ee387b8ab3cf0a0934f3c300411c217810fb05479e56da0b3b0bc58586c4a455ee7aee38793c124a0c8b052182534a9ce0bdb0fed830ec2f160a4b04a587d2c105615cb0fe8833b41b1223652fc35539e3dc60ced1af788d942bde09f90f378288c6e02083929805039e14865c2705b49931c1a1a4d270b96939ccae8e1fbb0bdd8205c152e099736938322c124a094d3ab35759e2c5649010bc5888faeacf6bcb3d33820c43fc264672153858ac1a56178b04a582d2c2bd60bdb045d834443dc616e30511828e4edd61eb2bd33c2b2c3d9615cb0bc58292c129609db0f1d830ec2dc60ced11b2820cc2be61fa2b233c362417121fe121538352416520ac9068e87d7415ce16e70add82eec3f4e1f0705d39169c3fb6083b061d8292c2c96094b041585fac2b961fd10f9482aa42c121795065885e941a5145a78600833743dc616e305e182a8c3c9a08b50bfa82f0417ea17bd05a085bb415421ea111b28573444c216830af785a74a2d608150b6950a9e1b120b890b6487b242c220ac90f37836742eba0ae70b73856ec17761fa70f239dc9c3fa21ecb0525820ac19da1708bb93c7e448e4e0ced1c4251c9e18021ee30b7182f0c154615cd04d082d043b821eb906b29718ada4f4db338635349e3c7e1ef50b0d8786c12360b1b37a885e2c10960a4b04a587d2c2c560aab059d85d2c11560b6b0f6582fac3fb60bab15b6820c43fa21ee33b6385894858d4227849287bb47e715c278f278322cab8e64c706869771c3c7e1ef50b0d8786c12360b1b37a885e2c10960a4b04a587d2c2c560aab0ba5822ac16d61ecb05f587f6c175608310fe887b8c3c4a7dc7bb6390b1abb8f43730b9685eec3f765746aae3ce4b42c56178b0b0d87bd43c7e49c7a1b9834b4ccf551c7af63834443f620a23132c57b1e1b120bc90f6487ab2ed8f0d891d9487944b88e0d490f32831cc14461ec9265d9131c19b142c786c48336415b21db9061c835442f120d10b263de11c1a7d44c78bca82b6414b21785058285c62e18f5349049996d1c19ba17c5061285e7c163e0cd3157e55d1e120e1ee7042b91fac7bc15b47a60387eec3eda099729a4824cc17260a1324a385e2c1b360c6d0bd6833c4113a179f0bae9a51e74c27eb2a4a3c7ffc159617cb054d85e6c10621709058485ab4dda21db1067887874163e179f043985a4c6a3972478596918c2a48f0c433123d026ce535424784928310cffa55c478b218948c2c366f510bc58368c72fd4447a3d983002f08f094d24c3835b4db0e1ded0f279ce1c1916092537c357e1e91760b08b7c3c290c6d8a35e317df8d7bcd90e0cd90fc99f882d70f1623048885a32e70f0a1d0f099f61c795a16acbec3c308c143a0c8cb6c3c78fc188651babac3c34cc10e60c23255d82dcc3f660c1d38e15261e3c4a0d893efd8793c14860c8b3b559cc1c129a40872443878441a926c8706118da743dc61fd10fed87ca41496082b067682c22d90f1eb3320382cec2e76178b042582f6c2bb61fa30b715221e106273e505658308c5809408786c482cccaa0e0d490f08820c48f9616cb0b718212c3fe6089b21fd99aaae60f162b069585e2c12961f2b0f5582f6c147608bb20fd5541e1b1217890bf29281c3fa216cb0f658272c2b96084b05258592c129608ab0ad5878ec2fd60c3b056c85e542dc646fb0b8c5281e1b121f29067687e4c161230d9139e5701e71da0d32b603c7eec980f1ee715669a9eaa80f090731b55901e1b12547b056585b2c139615cb0bc58212c2c96094b0bd582cec113617eb061d87acc17460be5057185e546c5265a10b28835243c2243fb8be482a32fbf70a093d7d858ac1a56178b04a582b2c3e561eab05ed828ec1176083115b68244483f70a43056c87b8c2dc61719061187acc59fe46fb8af999deaf5f7094d23bd82b2c2d961ecb04e58572c2f16084b05258592c12960b3b0455856ac3c7617eb061d8adb4148676ab1b4e82b642dc60c230b8c87acc3fe615f30bca99dee2c0a0bd2a3bdc36243fa208312a3d824443c2215ef0f378352413f20aa92f3d878fc742616430f7a8586cdea2178b05558276c16760a590fd18adb41666) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9127375f27ea13e4b1f067085b5c3c6e0b370adb87edccd360cb7046b9771c3d064a36a84fc30041712094106a087cc411621f4906478263c2c1e16770b96832944ac61688a58fc30041712401f0b20879042bc21de105f085f8411920ab705db831dc19ae172d06529ca3c6b467ab70eeb85f5c13f2561f0b918247411ca2890ab0fc3374b80e1fbb0bf38265ca6924db304999907c2f7a1efd04fe82c8c1972164d06a3829ec2f4d641f866e834cc16a617030f3a87ecc3d9a1f9705dd8219a803f0c0105c48337493de1fd5041a8337c3d7e0bbf059f8253c2e5a0ca539478d68cf56e096f041887f443bde1fe10fc8827e44c2236ff29dc82b241b3a6310a4f7c33741a6662ef0ede876cc11fe0acf0b9683294ba22169704cb856ec3f7609bb0f7390dcc3eba0d1d268858bbeb79e08733077858bc107e09df0b2785cb4194a5ab7386d923bce51e166ea477c27e413de35a33d5b583be18020cdd3ad78233c171e0b4f0b969ecbcd7ae4e732ba3936cc3f76728f1ad19eadc946e0bfb0fc385a9c3cce0d670f8b8265c2f1e08310fe887e3c3fc21f9104fc88afc195a7dd72c37821542e4a4e6fa53782d0413421ea10ffa85de4116a0c630bde529be18020cdd0bc0832d410121ff50f3a85ef416b20b230bbc823343e9a25490b26561be17120cdd29a4824cc875e0cfd0f7e920dc3fea0d1d04ba8dbfc15921f9506ce85d7415ce15bb044385e5c18d27eb3040450ebe19ba17bd18b982d4c100a538ebad7c32941a5a6caeb2d7c200411ba728f1ad19eadc10621fd128c78794414a2773711de92abc3d466711069e8df0c3fb60b810525856ac51b14aaf840085b8c8da21fdb05c08292c11822654b657c300419ba432f0ef482fa42fd21daf0f979ca3c6b467ab70f67820c43fa215cf0ff087e4413f27b2f0f3c87e543c2a5b8ebd97c2d1c2e8e15bb05dd82b9c3c0e1f9733f550cbe19ba0d33313d87b0c138615c30ee1832f42efe562f21b9859843b760bbb39478d68cf56e17870ba3823bc3fa2542f050f558be1802782f0bc0832d4945e728f0477528be3d22164d0ed38d68cf56e15bb0fe88287c170e0b472a17c7e4413f256c305bc5e0be6b4608310fe887f843f22728f04779eadc143e09f939709993cebc215bb05a3987843f2a0b78ade7c33741a667c4f04de87b0c13861dc30bd9856cc119e0ca53ce75d73e11ba16e30f7185a8c677979cf86c49ca3c6b4608ef041887f44f56e1fe10fc88287ca31e09f915b687acccc9e1e9f39a785e2c1716162b0b2d88ef4f8ee09ab0ad58212c1496174b05f587f6c2dc61ff30bca85e943b920ab90688835242c8e1e4704a385d04165215bb05dd87eec13760b470fe387fec86e655ab05bc5cd3e10020d8905a587aac2bd60bdb263b82d6c12961e4b3e3b8210c926e0ae30ff985e542f4a1dc9055c834442c8e08c10add85d64168e1e9906bc5993e1aca0ab90b238791c2b760bbb04dd8581c3ff6437336cb5f13e18020cdd2b879ca3c6b4608310fe89eadc3fc25a8f28c787acc13e60d2d35c7877a42fd21f2f05c782f3c3d9e15cf06528359413f25b8fab078dbfad71f538f05a783294c4f5538fa73995d1c9b661fbb251b8265cbb8e084f0fc785e3c114a09f906b2824cc6dfe169333d95463e1676173b0f9d85e2c10960a4b0f9587aac2d560c4b04ad88ef4f0f55a8f8b178593c194a43b6b947d623c56da0b3b0f9d822ec2f160a4b04a582b2ca91f0c4b06959123e106279b70fe85623eea3608310fe89023c477a432b30f55023e12b60b5b05258252c12561e4b3cdb55c3e18020cdd04029683c3bd20be90bf4858bc3e5e172d05c4911dc56da1eb33a8d827cc10621fd1215b88afc3fc257770fc88573c3d9e09f92b0782b241b3a16150bae949843cf1560f868e905ac3eba20910f9c5683e18020cdd203b8593c169e172d35eb939ccae8e4db30fdd928dc13f609870f8b911dc56da1eb33a8d820c43fa242b7115f87f843f221f8f2bbb85e3c13f27377042a879542e4a0c4f0af296bdccdee09ab0ad58212c1496174b056d82fac3fb617950f7185b8c10ca0bc30f1182a8c1a221fbd0ba085ef42d320b410f2c87ae45dc21778b37bddc4c19b21f991be156bde18020d8905c48210c477a49370b2d8256c2f160a4b05a5857ac17b6092b0bca82b8c10ca0aa30688835242e820b2905a082b243d420d1d0bbc949843eb957778fd2954dc2c220c190bc58a48c2bd65a36b9bbc5e3c13f266770bc582e2c2cb623bd2f51826ac2b56084b052585d2c17d61fdb0b7187fccadd617950fde85e9410ca31731b7f83444123a5276b33bc7aac17b64c7705ad8252c3c960a433e3b549de2e821f5d0b38882f2f8ef0801066c83484a1854c7791de97a8c2dc616a31be1511de16761f3b0bc58292c3d560c4b04ad88ef4bd4540778652986dc56da0b3b0f9d822ec2f160a4b04a582b2c18960d2b041887f44f36e4a7b21dbc2e241a661da505d28277c2cde172d38db96adc2da979b78400836242c220c1116315c6de13f242b704f7586de94f609df0b96912dc2cde5ab7386d827e413de751b3d5bd0adc3fa15ab785138789c2b761fbb04dd90dccd46d42b786c48d30418a2773711de89df4a96f2b051c6083522896f0d890fd29d46c183208310fe8954dc524616110bc5835242bd655eaa79bca48c1a91773784008362412b60b5b05258252c12561e4b3b955ccde2cb6095b05ad85e2c1496094b0be5824ac3c967f5aaa9bc20c43fa2161106088a98ab26f08012e1b82372926f165b04ad85e2c14960acb0af58336c12561f3b04188788c3d6616110fd2968dedb961794b51bc5a9cbce54a378b96939ccae8e6bd70fdd85a9c852d5c3784ea857543baa0bd50680822042fba5716bc1bc34cc3d160a8b0fd9520de3eba20e10f26540de3f4a1794b01bce23c3f954037840088ef4ea36165b05ad87f442f16094b0be58792c54ea1608b5ebc5eec6c0a1fbb04838215ce6963de0beebd015c19b95dd7b5e59b35c3c9e5dc736cb82c7c2e26) (ReplayFast.packedGroup 6 0x1fbb7da0aae05de8308dd66a09e15c123e3d73051d824ec2f16164b05c58596c3b5679aafda0db34c1476093b0bc58592c1716165b0ed597a8be68340216ac06cd062f761fbb042b8d804c92da341866a82555c2018341846e82e2c3c96178b04a587aac16b64b10e6a0c2c1c457e0a7b052b8d803aa831fa5060c82213ca831ee504cc88d1c7665854185ed87f6c2f160a4b4ca0c596c2b56217cd4a0d9a6d1281c94197e4961eb1283080106c482375b4820d310b9885c042eda7e93051d824ecc5225b633b8485e2c2c9616e3060d8366c2cb60b3b068d831b4757a17fd053a7e906d7ae4446dd20cbf247ff9da418bb6a70046be64bfed520c2e241a6609070f738cb042fda1fed0f2e789061802160d0506832d4afe1fc41846e828ec3c76178b05258596c16761fdb3f4d85b8b6883080106c4824c41a620b310b98b210308830ccd0bc8820841019d8418600833742c1a78f30506721063c0217010fc4831242eda504ac820ea60580820aa567c0701071f02e9015b007fe0618020cdd05818fcc42ef20ad105a073e07440257fec7c0c36242d4a1ea504d28577c149e6bd7306f87eec100ecb8104c4832c4b746ab81915f9b65b97030b250f9282e7c1a3e171341c08294c3f3227030f2260e0611bae5816ac087aac1356178b04258596c16d60d3d048c83413ab030cd90bcc9430bcb0308dd05c58792c2f16094b0f5582f6c16b621c3056c6a6061b1216ed6f4087a9416d22fe348c0c57ac17d6178b052582e2c105615ab2c3d77a07b802573b2eb3828ec1a76178b04a582e2c14568d00cb40c200411bab48104ea82f541a6e1df70b9f832fc157e09bf0680827742fba6bd7306f87eec100e0c8b0f12ab2043c9e16ed2eb38bf2484ae5dd6d640c2624196222bf36cb9718b690308dd4500a7c042bc61de3065985edc151e1edd0b998322c3c4a0bd3051d858ec3c76178b04258292c2c560adb0f6587f6c3dc61e231c96954db3e03080106c4a9c058e020931069882cc42e621e0f0b87924ab4e0309b7334d71c0611ba9501066182b0c2dba1ddd067182f6c2fb61fdb061d85e2c10960a4b04a582e2c2c560aab0455820ac2b5615cb0f12ad4049bbe8d0197e485bb4b0f5b5019c96b54069f7a6fcaca80ea40419161e25748087fbd680209f90bb78e4b4b11de9019af99fa4b520340df2739936cd6c0235f3064587894fd25e101860087a2413123d31064887c4416821e710fd09f18c101a15bb04269fe836c030c8b2bff8249568022fc96e0085bb414760d3b2b9d85e2c12960b8b6500c28acb0f58a018fa1856dc3e1e17ff4900c7895c4034bff5100c9ec4574242b7113d7f00614620ba105a0770062dda9c0186198784c1a267f58e600c2e242eba0ba91ba96d00611ba162b0f15824ac1a56178b04258292c12960cdb05ed828ec2bb6095b045d85b8c3dc6625f33889fffbc0030c730f11680062d3a5ec2e000c596c16766710bfffd626c3c460d3d063982ff417a557ffb9ff8290c97fe15af0fef82ffcf9fd4bff864590ffae7ff1f4f06458290c87ff1e251ad19a9fc725a08310fe8996bca3fe0bdb0fed85e2c14960b8b0ad592bfaa3ff08dd0b7187b8cf7d637c3257f87aac3b56178b0b258596c13b6093b2c4d834f295ff08011b809cf24c5ff08c1069082e02f9ff6b7f3a3f825fc16fe0c8b052187894d4fe35a31c96996bce51e773f33958317c164a62471b0085e5c10ae0a570add87eec14f617fb0583930a2d6ff0cdd069987d0c13861dc305d98287c19160a430f128d68cd4fe392d0fe8996bce51e1f913b9f823bc12be09f905928205416f20b470ba387d1c2b760bbb0fdd85fec3c0e4c28b53fc58ac12560d2b0bc58292c12961eab05ed8256c117677beba3fd6efc2c56092b069585e2c1496094b0f5582f6c12b608bb0f128290c11ba77bf27dfc330c7c8577bf95b685b8c3dc608dd1a518a48ab77f392d37ef82e241a660c8b052187894b11e65af1ad1820c43fa21fe10fc89dcfccd7e17ed0ff68207414be095d059285b9c3dce0bbb0fdd82e9c5d020cb5052659afe180260df35eb9037c3f76097b04038261c3f0e16a70bf39d4fc16aa1f55042a82c94f65e16ef305f82d047e620b592db19f4442ef160bf8f10825d4955e080d05518a23c5211773f846e99bdccf561eab0ad5876ac2f160a4b0b258276c3fb6093b0b7187b8cb1367beb069e5d4fe3d12613f249f8d80414ae0a7b05839c4fa927f22bf389fde15cec7e0c6eb09fd98fc19aa09f9115f9e15c2dde763f8bb68d7bccded663fb123859541aaa36010bcb87e5c18ae0a570add82eec10f60a7b0b2385d1c148e0b0736cb940fc196a3209045a857642d321f38a81fc33745e6639b30bde823f43d716fdf846e8777419160a430f128e6f417b61fdb061d85e2c1496094b05c582aac2b5615cb3d959bf2a9bbf42df0fa1876dc111e15af0fef85afc15fe0bff0fa782dfc1916172d1cde9af5c17b60c3b21b985e2c129640df0b158572c3d06392d0fe8831443c4a3f42a16fd357c86be392d326f5b37e3f764cdf8f738215c6c0228beb26fc36243fa234c1062883524ee6e38c122308ac12c1bf085731af5037e946e6bd71b0085e5c10ae15bb0fdd8329c2fce4296bdafc2034194e16a70add87eec2f2e635f9b0095d1a86bf0acb13d885e2c2cb64460a6afc24ac5742228922305957ec4be1ee2a2afc26ec2f7615bb0fdd82b9c120e36c0a8afceb042eb9615f8fd38219c2b760bbb057387e5c517d765f84fc8dbfaacbf27b13d2f87f428cbf75cf2e2f5e97e1b1234c106289dcdc477a2ba12a5b5897eeb9e290ca12fc35e418aa1f78ae2fc2b2c6d3a178b05118e5faa8bf0cdd0bf38265ca6924db306698abf41265705f860082e2419ba7c9f052a85d5411aa1f69047485da4129e16770b278233c159e0b8f05a78235c19ae0ac90b968581c3c0e09070583856ec17761fbb053d8329c2d2e1dfb0bc385d1c2f7617e7351b94d2414ae4db3049990dacfd66728f1ad19eadc2f1e08310fe887e3c3fc2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaca11c96828ec3c76093b0bc58292c2c961f4b05558366c2cb61ecb0ed58336415b2217d22d5b4f8546233e7d790870c461002831185c08200411ba2fbf56508e4b42c761e3b049da8a8410960a4b0b258344c2e96169b0f65876ac19b20ad906908586412fa1dd1376883443e2231fbd51506c44618020b89066e834cc16820975055087fd4116a17bd0b8182d4c2b9a1ecd0fd99cd2c1b3a0d8d047982a4c159216710694618462c56092b0bc58292c3d5675aaf508ce4b484f5aa118645bf10538018a118fdda9f83e4230d8906a48204471821dd104168354384230c8b6c08856c42e11bc1184008596c12b60b5b4b1085e2c1496094b056585f2c12561e4b058482e041b120d717ef083523b02317cb051599c842f16094b069d830ccc6427a20e808c237500220a2b33908252dce41801186c4823742e120b090f58835c41a92162b0bc5828ec50f20833069e82ff47791a7e185c48241c3dce4b6afdf0c58743d65bbe1852587b2c3ba19be18400961ec2b560a4b0f65bf7842b62e760e9f0c20041b12172105c08230491761dd0fef0c20041b121ec905588a9d43ba1ade186c482c5413ca15e55f7083523abc34f4b33ad6578684f6529b1b4e6978610020d89056585f2c10621fd10b8482c243d921f41049087ca45d41b1e18be5820ac2f160a4b0b1587b2c84f581e18b4982a4c9ad5bee1b99487acbbdc30bdb061d85e2c129615cb2a9b63b86105a095113d887f43adc30c01066e85f543faa080d049f61b86d28ea220fd70c300419ba1de905f485fa43fd209770517856bc3f5e0b8f0f7c82da42c4a94e104aaaf383f9c309f90f676f3861916bbc1176682f3d86c24bff04e3828b43f7660df0f9765387924284e15de0b8d84179d84e18fcaa9d84179e73374fb087b3c3eca3e910fdd82f1d7ec21fcf0662825c416122e0306158aac4bd45bf61b1d5a0d058f419f61860c82b645aaa29230f55826c42f16e02105c59fd6bcec3a82105c069d861a66176506b287b3ce51e0a2d0f97a8884f65e0ae70add85e5c3f66fda149b0c298c12f1e361e1b09b01c138dc3618f428fdb414260cb11bdc830cb3ac3165b0ad5916ab5ac3f561062783494109df561859287c94123dd561860082e241a6672472b6883674133a1fb3058e82b242c0e15bb0bbd833ec2c620a313eb0a110322c30c5f059282d3b42c30c0142d0a7185e841fe619eb98594ccd65de61866c82b642f321f9936ae7398618020cdd4090936cc3cea09753479858334cc3165b04ad85e2c149617cb0f55824ad9281ea6195b682cec3e76178b052587aac1896095b10be7898613321ee511017098617b61fdb7e30c5e2c14960b8b4ca0671861a3a084d0f8889cc5f802080cfa30c33c410d9b46185849c2ec128994618ff0834a3c8c36d970b4f6918617b61fdb0bc58292c17169920ec30c7aac3b56178b0b25824ec1866083305298214cf44190618ed5928842c96091318996018617120d333c1b85b543eca08e5056487ecc2f3a0a63063482c2c2ef2288f04629cf838f4345ab0ed58592c18567f5aedd0c5ac42e119ba18baba9c842c1daba18b449b37c100d8ba185c485e5c14ae3dcd0add829ec19f60b075c1060e868abe0b88fed0e5c842b9dbda1866e834cc123a734b0fd9827cc79121eb30bde8288c3f7a2892f2d0c9684516225e0e2d0c7d943e7185a18b1888f35e841b9a18400823743f9a685b6d909116cad3615f4f8d0c20041b120931069882cc42e621f0f0b47bfa863c0217010fc483124a095eea184008596c16b6178b04a587aac3c963a70cb50d83ac14961fdb0f9d8e6a418660a3b049d85e2c2c96165b18be72a8610020a3b049da8a842f16164b5d1082e03454308dd051d824ec2f16164b0b2d876ad8a420d3cd650c30cc106671b30f099934b6943a4a1046e8792c7a322dbcd250c237417161e4b0bc58252c17b60a3b05ad820cc18666bc1043e8a3a361430801046e828642c323580d050c36249b762d550f55876ac3d62178b0b258daf35e431f5304e273c862eca5e02c790c5e2c10961eab0b559a72b2e438521759079c861a7627f0d390c30b48e75c72184ce8298c2b99fb219d848248c3c99db218fe69a16d6f81eb2186c4823745ce237fd0525824ac17d61fdb17e482c242e1217713dad8352417161e4b04e485e2c129617950f5582d6c19b20ad905cc856e49941c521842c833630a43fc21054a825a4aad63f7ccc90c58ac105615ab64a072486172a2b6d059d87cec2f160a4b0be587aac1896587ac090c57b4a0e5fe21a6d990a5b7c430d430ffa778862b6237b94b108237418660d130f09834f4cf423eb8cb10c596c12b6178b052585f2c125636b8dd10c596c3b560d1b04008237451b20ad9066c834f43d820a0304fa78886185a51bad110c2e243eba22bf28af7f08610020d891bfe82c242e121771056082ac49e6df42185c487d747bb20ae704f3856ec10f616070b7dae0861462163105a88a2a3d0431e2304716a08610020d890b90835c419b20d49184e87aabc0430801046e85f2c1856178b0b2582e2c2cb61dab05c082b6419b2161935d96df063f9a1db50afa65f0617160c4b0bc58292c2f96092b5d206ef07fb82733706199c70412261eb324d087cec1176178b05258252c2f960c4b06959fd6bfb830a3b069d8b9fc2f16094b0b3482e2c14564860fae0c2d554681b5c186c487e94f4ca09e50af2835243d66161d19366e7076682d9c1ee60acb058d8260df0fdd8201da38208f777a0747062e266cd3051d858ec1276178b04258592c1716165b05b585a6c3f360adb0ed597a8c10020d89049882cc53181c6c1d8609b34c1476093b0bc58592c1716165b0ed5828b4141e5ea2d960c7c94813636010bcb8295c2b760a7b0bfd82c1cdb2ddcc185c48335416aab441526085fec100e30c10add87eec2c0e736ad260c26243d12ff416860bed056181d8c18f729a4ab318308dd0b8282c14123208653e12834f361830a2d044f7430614e20c713e31856ec1a4e0ca73b317fd06c1be) (ReplayFast.packedGroup 6 0x3c9d0f8f6b3c616767dab0f9d633c613121e892f789e15cdb2e0cb104b88217c3e3e1dc54c78911dc56d998f1c1a0911ddab021eab04d5856ac2f16084b052585eac2cb6086b05b582faceb667ab304dc87b656ee20d6f04fc9568cd055b7718fd28306523619771ddb88312c14961f3b15b6878956941bb71fcd890dcc2f7e7b2f35e5a8884c2be0c8b0f1282b9c2dce09e70af3856ec1776087b053d8221c108e17970fbd87c1c174e09170f2b8231c124eb47106b7b85c43ff2085f6c30b560415b234130f8f8206417def17186b285a15a2e309f906388dbfbc2e30c0105c4bd9c416820bf10550ae9c42d120c557a1885fe51ce30c711d567d9c618020b8904e0857042d1215f10564a19c61a3a1f6506946e9c6180208dd05508268598e20bef4b50a150473260b99069e8596c12b6178b05258336c14761f3b06198b185c00208e2e638c34cc102ac7212a206d1c610020c0105c487765a36209d9042faeec580e215c10f8482d043c421ea105c08286415b290610f8fb81c618e23f0119d6701c610020c0105c48798c2d1216a10af885d841592174104e082f041a3a0b810694879355942247178888228b77630c0105c48798c18aa09550afcb0ec42d1216a10af885d84159209c114cc70ec618020cdd0699857041682f4310b2c82b44134217f9212fb1c8418e20c630fd9836442f7a091d7d907e6c61312769b50d8878941916d1b158d8b22c520c259a2d8d8ee70410bdd1b1ec309a7ab236317951d118c28b43630cdd0f128322ddd621fbd0bdebf2c59961eeb18400a5ac45d02c8b10ba082e0545426cd2cb58e8ac49a56d861066c916ac3f32165b0f2dad2c42f16084b059982f6c147615db0fd1830cc18e608e2d158ce64c1332d9c1042f7f2c618022e813c2b828845e66cd410bdf732c72d424d2b6c30926ab696308dd069e8596c12b6178b05258336c17b61f3b0f118adb411c61e2533d0722c66602785766a08227b616308dd0af18778c17c617e3065982acc151e1faf0edf87b7417ba17330f9987be43c4acb30db98c28ec2c761e3b0bc58212c14960b8b0b1582b6c3d961fdb213d954dd1861cb31d7e8b94c3166308010418b82443fa1d33184008332c3d96092b0b6d8776c3fb608310fe88d48484f679b70f118338cb4921fa305c088275e421e531ee188267dd862913105e6a9f84145a162d0fdd87dfc2cfe17bb040388afcbb8e6eaac898f58c4172a1f15054a9e9943fa5fe31840082b6419b28e310f658292c12365b6ac718c2004106262ff0fe8758c78c621dab0b25824ec3fa5c631840082b6419b2d23105c0834842e4208a10fe882b2c2f160d9b0636748c610020ac10f6082304106216cb042585a6c2b59dc31b2f5a90c5d8630b8b0bc5828ec3fa58c318f1187b8be8630c0105a08ba0417e21ea10662690c619161fd3051d858ec3c76093b0bc58212c1496164b0b158276c15b61ecb0fed876ac725a50c33e3b892843fa2082d051687e8dd041afd1859287c941abe099f0fe9828ec1276178b0b2582e2c3b56d580fde8c2375caa215c505aa821543caa9dd10af18778c151eda90e9e8c2e2c18962e030bc58292c16e217cb0495b6e8459819dd18b7ca1d44179aa7e10fdd85eec2fcef4d105c78293c14ee1f4f04a7828b4169ea221057385b9c2b760bbb042385e5c3c8e0c8b0400ad285e5a2ad616c30a18448b560cd91c968d04c2cb61e5b04ad85e642f16084b052582e04159615eb051d8232c3e76f2110419830cc13ca08531bcc85e53e5a30c0148309430c15b21e21040c8306412320b410bc7a8a843d221eb9041985c8c172648e0fa68c36254ea2c4d10f24825dc17eef1a0e268c2da5eea2f8d1c8c0bee4371a308010600bc3441702174105b082b448eadf0d186008237419ba1e2105a0832d43fea09b50f3a85ef416b21fbd0bbc834f43f221ffd06507dd479242b4a16c08a5d468d669be10b8469d462d66170f444861d4611bab351066182b0c2e1e1f4f067182da417b6211974286cd4786a21ef7052782da546a390517dc870d477aa2e200c1a8d28dc9ce64db2dea8c20041b120931069882cc412ee0bf70f009fd2cef12634b78d079547b7220bcd4ca8715463c0217010fc483124e395d951b6308237332a31ef9040083625c2a209310698879242e1e0a8f3765785473ca2a65105598333c16d21625614896e533ca308dd066182b0c3e9e0ce305b482f6c2f160b8b0b12ba1434ca3e45104ca8365548a292510696824b59f21ea5185c58792c2f16094b0b0d82f6c16b67394c928f8645f8a28250d128c2cbc2e5a1f2ec128c34b478b9fc51a9cdb51442f160acb05ed909ec3dc60d2b30d58308c40d1d4518b1582ced2bc1e451fc28a914698b60d2d53908353bf0a30b690496834b59f22f790f428c7f6c18760a4b04a5820ac2b96ef90e828f00042dc590518af582fac2fd6178b05258592c1716082b04e5bbe461612ad910b8473e4615be55bb0f6f7de474bc2178b05c5858ac16762b6d4af0b57842f7dfb9186c487a945fc5db91fd70a4e456b21eb918bf38265c9095cb91846e834f49fb60a031fd074e46d05208dcc9c8c36242d4a1ea50f7b8293c3df20b69064582495db2391810bca6b646100208310fe887d0454e9b591ecc882fdc2e1e0a8f053b87be42c4af1a0fcc8c2495b0220908ecc8c78958d2199918f1387b9c7bc2175d05c4834ccd4f63e9106858dfbbc323080106c4858b4d4b63471214d93d2c607a08310bc48e3043d92b9a12ab88248417020d513a6187e2b8d2308dd74488578c3bc6da91866787be416d21fd36548c28ec12760d3b0bc58592c12960b8b0ed5b280385230a2d52f085e2c1716162b58f0909ec73fa587ae648c8afcc2bea221057385b9c2b760bbb0bcb87c1cfd66b11106af85d046a06b460f448fc2443e9e1ef94448e9184af65f0918f7c8322d7e21d09186279517c109de09186609256b41230a2d346d9759c6d3aea10df88c20056942af1171007bc476e220b80d788c20b4145ac3110500adc465f7e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcfa9c794b9aa43dee0bdf6ed4834359f22609b204d9ce8c13f20c8b0f7787895d753c2610f7185b8c3f863d210b2dbba842f160a11056587aac4d420bd0fed4c57adf8c20beaeed4c7b7cc1be1fbb0403bdaa41916fea8fad4c2d2c15961eab0b0d820c49b920d10e2d4cb90d13520b8b0bc587aac2c360ad90afa85865972189a98400bf8c4170215ab05d58292c12961ecb058d8a72bfd539ea9056f9826d20819ea9bfb5ba9459a826d9734d18347bed531fc5051282e7c66020d1ef354c23750952fca9066182b0c2e1e0c7f06719826c81360bdb061d85e2c12960b8b0b158572c725a427b5a4082dfbf953a4a949006f2a6d4fe392cee54c2e2c18961e4b32e885e2c1496094b05ed87cec16b6625ef254d377caffda4a98400baca41b1184a98400836254e52bb2904cabaca4178a08251a389b56dfe521fbb0403b22c4cc7a0c5f66a09b65bfe531ee7306fa66442eba4b2b044f8267490558f2985c4826ec6ea636050add82ea49585a729846e8330c1586170f3a986eca610020d897994baca612620d31059885cc58aa1f3299fd89a9fc725a679b1ad19ca3ca31e2b6cc194c322cff21fd2985e6a9f843f7617bb05bd827ec100e09870fc382b1c138e0bc7045385a9c2fce0a17054b8265c2df2d128cc94c24ed9542164b0ed5956831253a0016c208240c9011d1298416828b42c5af6297f14825ddf851fe29f714bf0a5bc530bf721b98203bdc53d6e10f12bf0a42e1ef1a0fb14c36243d4a09a5051787d7c15be1edf66a090dccf0ae6d97331e82e7c1a3e0c8b392285c4c19620c330544828ec2ca609713bd0608a63cca2a70fe14f20a4172a1f15054a82654725a7a650b15824ac2f160a4b0f5582f6c12b6342d046e82b6419b20c330419879f418060d3ce414e6f242b8a0ca5059287c953f92ffc90ad782f3df7921fceffe4f6f258f920c8b4be467f2618020cdd0f3185f543faa1f3d0b5eaf884127d97c9e8e087c7c86e6ef40e3e4e4584113efbc98645ad285e681dbc986459298b37930c0105c4833743cc698c90bea87f54106a0bbd0b5f8210414821f3d0b5e824fc167ed6e10ffa9857d9a82a221057385b9c1a8615bb05dd8345c3e0ed2c97b6487c2553920ac904148984353930b8906998798c1b3a0acd0b6682a8c3f2216d10bd4877bc1ab216630505827143f3e0999066c8e00cfa91f6c985c485a258d920ac906ce856a42d99c6c98b6483475c912096f054c899b410e6cf210b8f911dc56da84490f5974b2617120bc5041287e7c2e3e8cc90b44857c415920d1d724482a659e42266cc664c2e243cc60c710f8482b241b3a0c15056685b342da20d5957908598b31930c01066eb54243bd20be90bf487fa42b5e0c410f5e82cbc3e5e615f66a0a8884f65e0ae70b73856ec177608fb068b85e5c3e0e1e470f1282e254912d3890658bde2456daa2490fe7b392415920b295ca482f3d4a92a349369582b6346930d890f55826ac2b56178b04258292c2c560b2b05f58352414ca16110bca87f242bcafbe0d2a4c7b3d5de20d653b2f8573b72930d8941a0b56050c221eab04d5856ac1a92178b04258292c10ca17ab043582fac2f2a16e50f728573c3db216d16b44739261b120b89069985b2418e20829061482f3d0682d5814308856ac1a920a4b04f282fac760217950f5987e9413e61ecf622487ecb44930b890699a7e24179ebf89056485b2410520c29782482b143ea61fb3043987acd08921ecf6224c5c8c2d71844986c487e9418320ad91491856ac1a920a4b0bf28cc3be09316e5062ab16843d9e1fa5060c85e5415b2202d05f56fe262be20c15066267e2617120c711c3682b24182a32fcfbc4c2e2416761f3b223bab3c42f160a4b05e787f3c3d560c4b04ad831c470da217d05648cbf42c2a15cee9c4c2e242d12097176c48adb488eeacf105e787f3dfe1222acf6c4c34cdb5121fcf5678ae624179e3f6d6790825543f2a1fb349b0b89842b9db98986c482e250682d581430887aac135615ab0bc58212c149617ab043582fadcd120ac90594856a43b520d49043285e543dca15cf0f6cb5a263cf2b7717e7079a261b1216c97244835243d9e09e5281b76a261b120b8905c2857c4159216c97f8482f3c88eee4890f6787e9418320ad9149187aac2b560d490bc58292c3cd60beb05fc85e54cbd617e5314b7922613228670d244c2e241916b4a14d84b3c242d12bf090fe7857c41592aca1051d824ec2f16164b0b2d876acbd460bcf7f84c2d947ed9bf09ec30b5605a3620bcf246d87b3b9e131f097e848798c198a1ec5040a82854182a1ed105698598c2cea169d0ae666c26171209890f44bf4242be20ac9301482f3d20c26cd3051d85e2c2cb65ea2fe84c7f3db0c2acf168d8b56043d9eaef105e78573c1acad170ea84f642416fe0c7f66a090dccdb2e1e2506459e18bb2139771313d85efcf65e615f66a0a888415ce16e70af3856ec17760a7b04438211c2f2e0d570f838791c174e09170f2b8249d19e2a609042f82f15b011a609860082e25e41215c104e082f05ece2168972d0857c455824836f904c300419ba0b4105f887a8415421689760485fe56812730312d085ef3d8130b890638ae02415920c551ec86d0261a6617f97a1887b14142a7eb30fd995e843ce1b809f03882e23b0131ff9042fab3c456daaff105c5a0d042f161f1f0f5582b6419b2081904cc85e643f320bef5850bc5c41addaff18400830041712e5f10b4485a842ec2174104e082f0417021799066c87aac2b56178b05258596c3fb69df10eecb9684906e0d1d39a582b242b521da915f8af68417dd9df185c4835bd5de20bef04fca19c4159216150ad4a0183cbe30801060082e241a6615c105a087884154209a105c0a1bc41adeaef105f7b1c8413f21fb3048e85c8c11ca51831e4e8dbfc2d3208290f5c6bbc613320cd90f55856ac2f160a4b0bd5831ac17d616d972a061bc61a661dd934f5830441432e5a104d5856ac10960a4b043582fac62021eb304f9857943f661795048e85e943f4a) (ReplayFast.packedGroup 6 0x1e91162d82b23b8730d437120670e613762a6166006b0e6db2e0d9f0bb6bed03e87308650b5885824c06e0b04f21cc24ac725ad330e21cf80e411b984398f72bf6a50682861149ec8e4b410a641f8e41cc20b595d2bca95df46c0e76fb2cde8e81cc2fad83b217eaf01cc2e2c8da237c30bc587ff45f41bfd9846e87aac2b56178b05258596c3fb6342d069e6df662f321f7125b865f675de21ee5281b69f674fc264970fdd85a9c2fcece60edecdcd243f7617bb79ec6af663f766a36e5ecc30143bf18bd9866a9fc6be7b316a73330b5583a7b31f5532d564f670682d581430887aac2b561dab1c9685e2c1496164b0b2d82fac3fb6093b05e98244c16261eb32b758579411c66a570bca6e76619ba169d0bae82b9c3dce15bb0fdd8599c12ce1de70b53832b51251a1d990d08354383b3178b05258592c171615ab04e5bbb6619b28e31056c73b66105ae200c76cc20041b1296190b85859541aaa1f55066a8d8041b16168b04c5895542f2e1f97042b8295c2b760bbb0fdd829ec1af617fb0b838329c182e0b17064385d1c3b8e0c970bdd82b1c2fce0b076c4c82f3413a21ef90b16820b4145ae0596b70b5d6412620d310f24825dc2e1e0a8f558c829dc3c4a6d9768e0823db01b308dd0fde822d41a7acfe90fcc826d4168a0a6d058a85794fe41d759e5ac85acc2b5e342d0fed8292c3c4a1e3b5230830cc3e9e1713723072d6768b21e2542ac8237415660bdd2961828ec12760d3b0bc58592c12960b8b0b158596c3b560a2b066ca3404199e4c2936cb8357c2f3254c2c2acea56532b20a4f05b4be34332b3098936cba386352b3d8115a50a856522b24c2936cbb6a6322b30d4f05b4a5d4342b3f459464c82d3c81bee4995e2c82e145f7e392d04008337559422fbf051d878ec1276178b05258592c3e960aab06cd8596c3d961dab10be833646e021f8f69f0bf1642f7a1fbd5150a8c441701fc598631bfe0378b31ff90627b6185ab0237010427a316610321e84fa2cc28257381b4598600833743cc61de905f487fa4145e1faf045e87af4165e1e2506a1ad284141a16756dcc82b4c158a1fcef02cc300419ba9fc979cc877a417d21fe904bb828bc2b5e1faf045e87af43c4ab4a155cc82e3db7321fcf066287fc415a60ac4edccf6185ab02397305e76ae6616d2c3615de082f3be733080106c4b766412620d310f2485c3c151ede295ecceac6414eddd99eacc878951332167f296190dcc199e0b69654875666685a0c7f05ed87f6c86e6178b052587d3c3c4a0b8b0415856ac16d2587ac4cce2a642f7e0adf0f1283005694259e706a7b3a642b820b410f10a92643e3e9061286173a6618020b890b4485a8416821dc104e0baa641a3a0ac90af889805b533085f79a087c7bd5330b891730834a443818a9986c490dcc3c4a82990b5287a94149e0b6976c860a67694208010600ab2641682174141886b26610021e2177886326616d2f750fa4cc2005bc420b815e08b4043c933d119066e6926618020b89055085a851ce21688ec4cc23757e3215e30ef1832cc15660a8f0f6e85ccc3ba60a3b0bc5858ac3df2392d5b986fc6610020d895e8c824c41a620b310b988792412ee0bf70b87878042e021f8906249c72c3df2ab19053ba4465bc51ab1985b4be6439633092505b49089de23292e91e5c85b8c3dc6178b2d6d8596c94a1bd19846eac46419860ac30b59856bc2d7e1f6305ed87f6c2f160a4b05c5858ac3c761ef91c96a9ca418fef1190fa790dcc98524e30f88cc2495d0a1b1198b7cb8463a233177d0f49644663c4a745af08ce4804145e1f5f4f0c8293c16d2092551a867867ec32098936cbbdaa51c330cb12dd17d86686e60adf0f12a15a32c330c01066e82745f7a20a095858bf4a568328fe905f485fa412ee0a2f0ad787be52bd21f2f04969ecbde83234714b7490a6cd4b6ea510ae787e45c1d2c019212f7d0675fd20b2eda0cc300419ba1fd5041a82fdc3ebe16bf0f7ca57a4167e092d30afa20655fd2093ec40ce5ba485366a5b752887e45c1d21ecd600cce4b415466f5167b46ffa617860aa306269cd2c1599afe9a6ef92ffb9fd3172d3daf63fa7b5d2e7e90b5987be54e526ae4f3f4c5be583d275bd1fe6a57a504a1bbe98400823751dc21fd1052887944ee6ecde90bc582f6c2dc667110f5185cec11760d3d04258252cf0b608cb0695b57a39bd3080105c587d2c2c56d5e9f90882e032bd3539b54f482e5456da0b3b045d85e2c12960acb0695909eb53d3fc511c96a27a62c560d2b30d585e2c12960bdb045d9378383d30cf571109e1c51dd2ea516b7499e6c132a0bc5517463ba61b2a0b9553b4a5ba3add3092d0f6f65ba6172a2b6d059d87cec2f160a4b0625a4ba3b5d316f97d34a05a43c4ab0e8e574c2b2c2b96178b04a5830eda0a192e985658586d9ed1a2e9840082374acbe6a5b214db3da42c361e1b048d82c6cdea2178b04258292c12960aab0b2d822ac3fb60bab0f71a23a415ba0a7d046c8348414b188e9846e8e28c9f91b0e986c4bdda43c92f1a0f074c58ac12560d2b0bc58292c1296161b05ed8256c11763abce7b4c77d5166215f4fbb4c322dbad1b7699ad1a88043d66728f28c769da610020d890424b3e4415be0d0d3fb5b16a5eb52178b05c5bf8c5135215ab05d58292c12961ecb058d820c419821df4eeb4fa5a5c4028569056f90dccbb8e17bb0f6f9ce8c3f76eba94cc8827e43ddd8569846e9fdadd4a27c1b6550b11a3d2d308dd059287c95f0d25dc7710082e7c1a3e0adf41a09fdadc8d18169846e8330c158616b30b87a9ca419c60c7f05ed830ecbb8e178b04a582dfc1716162b0ae5ba843f4d308dd67d485714164a1f255e348330c158616b30b8785b743cbe0ce305ed85f6c3fb6487d061d6f1a61916080106c4b51a412620d31059885cc43c92fea0ea34fe1a51f02e200f234df06d3252c469869eb4e441065f869f100822cc3dbe0b9f068fa0d05d752d5810f55856ac3b56178b05258592c2cb609db0fed824ec2dc6d9510419b4e443f45)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3790b7487ba43e022ecd183f827e48b764dbb0b67820b43b5635bf0b25830ac6179a145c0a2afc43828b0c9d06a460516100208dd0574b6be3bc8baca1051d858ec3c76093b0bc58212c1496164b0fa582aac1b36165b0ba585a6c3d961dab403cb13e3d48b0c0105c487cc41162175706bb85fdd694286f90607bd1142cee1ded0b4485fec100e15bb0fdd85e5c3dcecef8fa22c2da5e931b445f8c282da4100208dd72c2824f41a6e08810beebfe146bc688451766aee14436188458f5982cec1176178b04a585f2c1a566800e022c2f342e5a64c6ffc2e1e1410a615e50419828ec1a767a650bc58252c2c560a2b06c48dee4161209c91dcc61e165d9a32a55dc2c28ec1276178b0b2582aac3b5669cac5c2c20041b120a81057085b841602d811176682c243ba20acb0f6585e2c14960aab0ad5878ec19b2083305228314c14b1e585840083625d30a0a817cc2c2b842dc2aca15df0878ebd30b0801046eb8de42dd2a0a0f8c2efa1415d216d705bb824bc171e86f9476c877b4165dbe858400836256c0a0a810b4082b842dc21ee10bab82cdd247208d705e6858b4145a082d0f9b832dc3bda4cdf66a09825cd7ae1fbb206facb0417f608070b5385f9c142e0a973c2b87f5c186e6c210b89830cc1476163b0f1d85e2c10960a4b0fb58366c18b6165b043582fada60a1eb3043983194c0e615d77f8287d543d1209710b29b6305b20a0bd6ff82c33741a66a2215cec9da6c15ce16e7042a879542b760bbb04438211c2f2e0d570f2387ecc133a31510bde87b4c11fa0b232470822e5447215d8e982c33741a6609f305998214ccb420bd76c82a8884f65e769b057385b9c10aa1e550add82eedf8b217970f2b85ef43f6609230bbe88963b20b1e630b2a835543eaa098b1b00b4f6413121e890bcb87e5c18ae09710add82eec10f680d90b238785c2e8e086705239f8ac1a85b605840082375800aa0050f6a8575417aa17f70f27b50143bdabc05058f85c4c1866093b0b25876ad280a179f0592a30148956f4051b006f0163e4a8c050b2a85a2c8956c27921b963016938e769afa02c215c57324372ea02ce48cffa5940586c48f5cc2ca60a3b0f1d85e2c1496162b06cd82fac725a17ad0636832a41a9208650bca8211419b1a005d7fcba7e3800b0801046e85ba43dd209e90af4835dd95f1aff98400ad28559422fbf051d858ec3c76093b737c8e4b42f16084b05258592c3e960aab0f3587dac1b360c5b0b2d82cec2e96169b0f6582fac3b5695f90f5997a8d5ac21df90b29b3de5bef20b8104f287b95e42195f98fc997a8d5ac2ab79627c617e62cee0b250f9285bdde6820cf6f4fcc30041712d6f90f98822c41aee1677437c8303c3bda16890bfd8201c2b761fbb0bcb87b9c6c02cef986968a2fc2c1e0a2d550875be7cef2faf9697c79be6105a6290d37cc237415ba3022c37cc58b50651faf9840082375b5f316e90f74827a42bd2caf98f17824042bbaf27906c774be769422fbf56508e4b41476163b0f1d824ec2f16084b05258592c3e960aab06cd8596c2e96169b0f65876ad89f30801046e9cf25907245ab10be82b654122d3e1407c8280545420d21483c8344c12fa6ed10ee8603e610020b811f3eb37a3bef30d890bca825143cca3782e7bcc20042de2fe6104a282284162a6c78f3bcf75e56942aca1051d824ec2f16164b0b2d876ad00f1ab7986c4ad7042bca1df90bca8251414ca3782f1bcc200546f3d8115a5091acc11e2c21105c0775e6100208dd0fff82ba42dd21ee904f4857a415ae1e770f17822bc155e09af048087c042bba8a7906c7824949d820b6906aa8d8042f2e0a570add829ec2e0e0b0706c482e248b764dbb0516820b42b561dab17668b5542e5e0a4b0b258d6fc19621ecb061582ca416120ac90f948347528c21dd0c53cc7895e4f330bf059287c949b7617cf20108773b84f30d3304dd85eec2b761fbb05138215c6c02284ee63cc58b524718c7992d882b2be8f3ee390f9b6d1e63df2a6392d2d651e615da080ef23cf7985087293d90f55856ac10a60a530bc58292c3d66bfd904ed87f6c6045b079903892ffba0f34cdf0b07641e610020b810688834843ba180798400823746e020cd90b0c82864b765afb9840082da45f9a46b2fbdcc5c8c1899b7b9846e82b2c3d560bdb0fe8820c419b216e3257f87ff5cb019bb986458310dd4a2e221658c62ee7027216250b21826e59c720bdb0bed87f6c1876178b04258292c1296162b0555822ac2b5615cb6a806d6e6124259caeadcc20050b720d88f2dcf7b84cabe465f78dc616e61a920d110f9487d04b39599b985c48241dc371a9b9d5209837b9373c1b92230bf143e3731f3b045d8292c1296548ef0dcc7b9d548236c0e0dcc596c12b60b5b0bc58292c12960acb04958792c84f58eb98504adae3ed730a437e286dae791720bcd0516823fc3df2162d0f3f8574c19160a430f12b12e43d12d2b90add826ec2c0eac38e95cc798c2d8e0ca7060b8350d9e729c3906aa85db56942aca1051d824ec2f16164b0b2d876acbd460ad9462c8367b89731e630bfd8301c2b76087b04dd87a9c2c2edc38e45cc5be5c17208ff505c85cb42ba6e4a8f05cc290d2bd1a0b9e89c879fb81730c01066e85f543faa1f3f0f5f82cfd9fd2093ee79cc78b5c4818f398400b38e417b617db0fed830ec2f16084b05258252c1716162b0555822ac2b5615cb1c9693f243fa28e31069082b64178a0a58e19cdb30c19160c43258e6f4e61802092d04ae82b9c2dce1ee70add82eec3f7609bb0fd382e9c100e1e8904c4a64e4168217c137b0664e618020da10fd085b3392731f0b044583654172ab768e89cc278c17fe0c8b0621b04e615da5630c09cc2374107a0cc3056188574183dee398b21a48e35c730b8b721c738e69f7e08dcc71cc5db51db1f639a961828ed6e62178b0b158e4b34c7395e91acea18e62cb6095b05ad85e2c1496094b0565824ac3c96ea10f91cc23b51db1b2398476878950651923984db85edccd35a239860082e241322) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4360b287cbd44a28864f48afb054165da915860083375642a1ed50bea87f54106a0b3705fb878bc3df2ea15049f858b5182a0b3f04969857cd796a221057385b9c2b760bbb0bcb82e9dd02af41504b78590d9272d964f50ac33d58172ca158516a285782ca863911de6c8562ba6fc14e90ace4b5ed7192158696949ebc42b0c8b0f1285be414868924fe0ac290ced35bc158adf85cf4157a8eb8f60ac33d50029ac158be597c6d08498c158f7ca98e3e82b0d33520a8298c3f66091d7bdc6905617121ecd056685b44e6960ac904c882933d02b0b951c96858ac1256178b052582f6c12b6359d0b71affa43dc580158400823743ffe15d306458310d5bca0ae90b7487ba413d215e9056b87b5c3cee0d770417830bc3c5e08af055787abc135e0baf0bd7824042bbac3e504748363c2c5afd64e1f2e77941b1e09250f7685be598499de58b7c8b51d14f1ade5846ea67942bc61de3065982acc2f6e0a8f0f6e82f742e661f330f7c858b57ac999e5e4f287be42c5a8d64e4f2fbb957dcac1e548f285add35c991e58fffa9b943d6e9ae4e0f2c7ffc2bbea6e50eef6fb963ffe1e0f53728343bddcb0a09049287bb43df2162d05b4bd1e49e9668614ddc69b97d6caeae504748235c14ee0a4f4d72c7be5eec9eae5d97282a9415da1ef90b16a446365cb16f956728235c14ee0acf066b8293c119e1677791c835b43c4a86f8d672c30041712f0e57072878c43e6208b10bab857dc191e098f0b16a239411da9ba1437cad1e42b8aaba0c472c35b5a1c9f0e5849b858b521c9d0e59ab9b1d9321cb08ed488c78397aecacc7957b287bdc2fbe162d77b29730d1db1ef6586b68956b5ecbb7650b16a51e52231f7658b16ac1e36ecb162d609c75d963f6e168f051f858b56471c765933d89e6c95522efb16fd87b8b36cb1f55475c7ad96101e0d4f053f8303c3cfe16df045b82b7c11d21ef961b2c5db43c4acc24feb2c7bb4a175bd65be618774c14761e3b0bc58292d5c718d65846e828f586720c7eeab2c7bb4848d9565db9894b0bcacb15eb05f585e2c14960b8b0415abee3b2cbdca972dc8596c12b6178b052582b2c1256448ee8b2f56e42f121ec95adcb37a382cb0a2d4af460597cccabe64ff32c290df249be658676b2a45b022b4a10619820ccb0f61f93062987aac2f167a20f332cbf2419da162b0bc5828ec186608330fc98314ceb81aa658521b049394cb162b38d1824abe4cb1eb30432b051418159265e132a519411beac64e132c30bc115eb06506c5b41955372175555ec6b196171294650664bd1962ba60c8b0521a229328cbcfa5783285d5554821fbb0bdd85a9c2fce099725d990a5c3d0688658645a1e93e0cbd0655832c322def49d06585c4834cd06a217ed0fae82b9c3dce15bb0fdd826ec3bce16a77f1073e962e160d8b7bd2c290d0f49b7a5ccdca0e843f7616a7050b8350d9e7187a585c4834cd134a17ed0ff6820742d6e1e0f0487822bc195e15df0b9f87cfc15fe16ff52d2a16942df21e25609285d3c11d2c8395e9c82c943e4a0a5f064f911ddc8f1a5a584ae82b543cb985a58573856ec137643730b7c878942e9ec9a585b4a9493134b0801046ebb2943daa09d50aea8775417aa093d069b877dc2fee092f0baf8237c197e09bf06808220413ba17dd6d52ae095484a1e4f0f7c82495fd89daa5de529af5cc1be1fbb04fd8201c2d4e16f90f12b0a95258af5c16e1270a963c9e16ed04e8b0b13794b0ce90b7c87895fd89eca5840082375114a16e90f74820bc3d5e0baf7252c5be43c4a1f590f55876ac2f16164b059d824ec2eda23bee452c5bb5414188a586c4bdc94154a16a50f52858dc3dee15f77f92602962dda8ed8ff92f7c95364a0a4eef92c24951c720a690b7c85e542dda9180fb92fac94166e0bf70ffb8337c2d7e1dbf4d928253c124a16f9609266c9611d28e38f592c78956a4a17b7054787a3c2c7e52c3051d824ec1a76178b0b258252c1716162b0ed5828ad1c7208e9066785be51a01b525dc92878dc13ee1fdf6292694970a4a0800e292c5be5f24985258676a8de3f24b176d5f886e4962df291250b6b825dc16ee15af4492e38e414d208e9681282e3b224bae250f188223d8049c1258b76b6045694208015330b7885b04a0b80d712f88951c720a69056a823a50c4a170f1a1687d3c2ddaa460c312c20041b12e0250498834c4166217310f0085c043f120c49053b85bb4a095e22584008362419020ae10b70826ddd849dc25c5d08d80542c1ec25c61285db5984ba1c55a226309614d21dd10f658292c3c76176d56506909611d26bd721b9610962f967c9104156e09619d2fa40ec12e004412d2166917e4aa0842c562e190bc58e623a04b16ed5a50bd263c04b176d5a50b7913804b0c0105c487cc4116217490fa485d5c1aee098f63e2b9f143bdaf1c505b4859dbcf8bb9c505b4bef138f8b0d6d0676bef162cee08e951e285a24100e1fbb56e28e4b5278a89e915d0ad003278b0bcd0516b41e3478b0b250f9285bdc19eeced9223bb8804145ae478d6e2c5a242ff608070add87eec2f2e1ee71b00834b4517e160f0516bf143738bb4a171bc859dd0bf208e978c283355d489f1c586b6ad28410020d897cc2b7913438b08d5066a82d55fe89fec58400823743ffe1ed504ea857543baa0bd5069b85cdc3bee17f704978237c2e7e08bf055f856fc1a02088104ee85f75258a0a6904748793da58b16ed766264b17458a40336a0268b162edac2c5da228335416aac4c50f2782da5d98b2ecd1af1aee1410660c330fc98784c3d660b3b479085ceb898b1ded4c62ac314bace392d546266316bb8e3eb32c9b6a317618a64c7068685cb52d01b0c585e6828b54fc28f29069f87eec100eac80ffa2c2005aa8a0a810b6b82cdd24720bcd0b16828b43e6e0cb75aa28235c3bda609754dcb3504d7ae1fbb04039e15d59426d970f4482624186e0a3b0b1d87f5c12e20cb10b2985e2c109617130fb582dadaa82d8c10aeb827e417adb54585b4a2e13aa8b0801046ea851416d2) (ReplayFast.packedGroup 6 0xd2d324b6bdd617b60c3b0bc58252c1716162b0ae5909ebceeb0b89069985fb43fdaa5a4fdbac2b555481bb758fff8275c16ee162f065785abc3b5e086f710a8290c3c4a0c8b760a82cbc3bda8a54febac2d3c141edd7585b4a64d33aeb080106c4b285412620d310b808312547aa0a76cabac58953969e5758bfb8223d9429c5758fa78793d9429f975f89abc0d372eb0d8904e8b2854e0be0bcd0416a44d4169ea9b90fdd85eec16f609fb0fc385a9c3cce0d670bf382a5ca692eb9126d982e4c14260cad3eeba8ad5656a0c4f443a88ef416c60d630b2d8796c12b60d5b0bc58212c1496164b0f55857ac197608eb0f5d824ac3e76096b4c1aab7843f1e1795423aa90d465820b07053d8295d526a084f1d80bc99308eb08d504fca88842f1e0ae70fd2856edf06a084ec43ac200418020d895678b6b553b6a08d551109857d9a820ae70b73856ec177617970f83aa4d56222084f0ba082f05bcc28341653282e043fea1eab04d585e642de209b50bc58212c4e060b4506a582cac13ca15e50650835243d6615d105d8a08a33b6ba435052a8cb043c0e0b0705dd829ec2e8e0a57549a8213dbcc28341653287aac135615ab0bc58212c14960d4b0b2d8236c13b616bb055d87b2c3fb697d9046e87e3dcd6a09e50af2ab7859bd21eb304b185e654df24eab069e79ad61b120cdd1d8085e543d66086504f98352413a60af1064e85c0d71a20c0ad95adfacd0dc20a5723ad8cb03456b2b6d0bb1911dd59e2d090de5ac5f9d8869dcb597e4a3953396b08dd5c9a8578c3bc60be30bf187b742e661f330696b14d41b16b8b50516b9753716b1f7f4932aa6e43f7617bb04fd85a9c2fce4db34b9a87db52f82afb952f087f2c1056178b04258292c2c56174b040d85a6c3f361ecb2a9bac4d32e6b082d0fb6b95952f82afb90be585e2c3ed60d9b062dbb4d42eaa32c175c894d24160e0a7b052baa4d4fd66099f06af833c568c2d8c1709a7b4d79c6a8ed975c894d242ec6cc91437082c541abe7f217a30714d614860c8b6baaa5593726b0c8b0521af993326b35a33d5ba9753526b08a575c8beb54a691f1358bb1ba983626b61d1135c87cd3226b0ca5293d784d6162a09e5611a83624160a16b104d8835245d42e2350f15738d611ba163d0af18778c2fc60cb30f6e85ccd546a0a430645bd8e4179a0a2d44d287dfb546b0ca5045285c94199e099f06af82da5d869e2358425823ad6fb1c23586b582dac2f16084b0fb585b2d6071ec358fb6833c5a7a2afb95a30bd0e42f9609e5184e8b303486b15d3456a710d7d7227eb329a47e0d62f2efad4dc1ac24ac4512277ccc1ac26643dca1e450bacb2f642f29f03584008362411ba08950b4a85d8c56da2223059d85cec3e76178b04258292c169617cb0f558232c1896095b066c82b6567aad3e12ce582b0417020d21042c877441a7a1ec90b0ca41e367ab080106c4824c41a6259cad1eac2da42c4a35a32ce587f442f96082b0bc58292c3e96165b059d87f6c477aac1550ec797563edac6d4d2eac3625142a35a3041887f44e51e518f15b6afb54477a165b04ad85e2c14960b4b0be5824adab7238c10f64900db7dab080106c49a9fd8872eed90f55826ac3b56178b04258592c2e960c2b68b271b572f82b1e157dc7eb5619ba81e1069976b562bd60beb0bc58292c17169d60c56af89552caa8cd50b1b820bc2ebe1f5f760a82b7c7f9a99910fdd85eec1486437340528293b19ab08010645a43541b021e770f1787abc175eec15069787be41a5a99910fdd85eec3c4a0a4321b9b309419da0d8ec86ac2375ceaa163d065985edc151e1edd0b99bb0542cfe1ef90f12834b41486f6396baac28b560ca1f7ef3aac2375652af555402aab555baaa8b550f1f85be413a2162d572a62d57d82a0a4375b282824124a16f904e89a79dc4020b7b05e6a2843baab08010b40bb0543e6dad55840082605d82a080efaaac5be418020cdd58aa87b542faa1fd5059b82fdd942a0b3f0b96a269533221e830fdd85a9c3fe9b155fb2abf95502aa0bcd0516ac194196d81558521a48e3fcab1e256b8a8290dfd899e558521a0593dcab0a4375926b95611ba09dd2c9b6395619da7b3afb2ac7cb4888e2b994cc86595615d216d704bb828bc125e15af0fd7bb054165e16f90f128290de4a98a55c0b282e3be4abe20160b282f3560ca1f2ef12afb15415d216d704bb828bc125e15af0fd7b8853d8ab0801046eb11542dd21ee9041787abc175e0c8b522ac290dc949c455dfcaa01543df20c8b582ab2155d82a1f376b8a72156137e39236ab2878fb60aba0551c918793ca48e1e3ed02afb055f82a0d4ec02ac7b55d82a093edfcac33d5c32aab957dca87b54166e0bf70faf85afc3b7e1def605c833e4145a0c8b75ca7ee57b72a0a43284d76e57ae2afc150f277ae569abed214d5cac20041b120c8b0492bf6542d020ae10b7082cdc136e17b7764a7f65613a21ef95aca87b5417ee1f5f0b5f876fd352ac0b8dacac200411bab1956b8a827542baa1dd505ea877dc197e09bf06808220413ba17dd78cac290d4589b1958baf82f7c187efe94f0cac26e59d2a16370bafb5c53fd2b092505b4a38e5f722446112d8857ab9d2b080106c4a5a54130216496b8a65a57152a1ed5059b85afc3b7ec0b90645b2a55352b1ef9051682da59371ca95f38a8253b152b08dd494aaca56187a09b76b8a64a5610020d894b8aa3c55c92a1681057085b8411aeec958f7cad254179a0a2d4932832db692b92393df8a31e488c1e495e24a8793dae29c4958f7c82da5112a0bcd0516a49941a7ea8958f128322dfcc988958400823755e2a09d50aea8775417aa0d010440827742fba64c76022bbc561a1a9264d78ac24941486e200c78ac23742c7a17b76b8ac290d1c7197158504bf053ce2b08dd518a830f4147a09b70b87856bc2d7e0bff0b6e87775f82a9215063f858b42df21643479c68c5619ba0d33468a856f43b7a1fe3060987edc2d1e17af5e0a63457522a0ae90b6b825dc125e1ef9748a833d42ba6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1e37059b87edc3e6e923905e682da5e38ab924e826c5adc3c1e15df5fc6681362ba6fec4e026c77b54d1aff8dc74690dcb7f1b1fff0487a5a3419fdef8df60a824fc14fe1fbf059787cdc3df2fcf506b6a1e358f1bec15056f61e362df2ec150407831fc3e6e8b8d1a768322d4dc98b8d85b485895eea1b38d860082e2419c215e10ef082f843eae09370edb821dc2df20c8b0f12b8094725a162b0495b2995706a29230bc58292c106e17d7040c87aac1896095b066ca01e50c221e990eeb828dc13f20d65040a87ce45dc21e78ff46e9a35dd1a0a090492b87d3dd1b0a770474b78a51d1b17bb0fdd8215d3ee9d68d8af6adbd32d1b174f0ef6adbd34d1b0cdd069987ffdb11a09e30ff18304c3b661fb7063b85a3c131e17af051f856fc17fe173d055e877fc3df20c8b0696ad23414d208e905678290c124aa524da46f285411fe15d30f128290d711a9b6564d282b3b711b1e635bd2762361b121fff48fab1c34154a1ea50b1b824dc3dee15f7041785d7c3bbe0bdf061fbbc543dbe16f96b8a829a411d20a4f0b12828b419160a4317f1b40e56f71c70d846e87ffd061a163d0f1e832cc2f6e0877054787a3c2c7e15ff0b7cb5c5414d208e94aba8333b061b08dd0fffbe434187a0a3d04db876dc2e1e088f0fef827fdde2a0b7f0b7c8322dae2a0a695fba7e4361916bff50b7ca243419c21f570f6ba0fd3121b1fff4806b84341a1e0aaf51fa784377c1a1e3106bbb95d5feea160edf06c2005de2adc0d7e06b58341b021e770ae98290d86c9d60d840082375ae2a09d50aea8775417aa1df706808220413ba17dd7106a90d42b8adbd90ae98290d2589e20d86c58290c3c4a8bd951627f03614d208e956067703613ee0c2f046fadbd3581b0801046ea10342dd21ee90b978363c14860a2d0676982eb081b0801046ebc0343bee08810bee8793c1486092569627c037a9ea0a0f0516a75d3201b1fff0bab87addde2a81550516832db7feb08010fff823e411aa0cd505aaa9fd415021681067087adc2ba6ee54d3fac7ffd57ea1e310bfb82c3c2ba61e250521b009357eb0801046eba7d527ea16e90f74a915327eb1fff61faa8fd6117ea894e1faef7d507eb17370f12bf9937beb0801046eadbd413aa15d50eea82f5411be0d010440827742fba85f54932834fb0beb09d105169e11d4fb2099578ca7a7d610021fff0f40826043eae09f76b8a8343b23eb0d2d50fa787d73aeafd74d0fac7ffc13fe15ff0f5b8343c155e1ddf045f87be43ffeca150f16835fb6debfcf50fdfa1bd41a5aca155632825fb0debdaf50b96b285412fddaf5f3ba82b9c2b7609bb21b985d3c2c4add75650a820b416d2097f7cbaa0bd62ba6f7a4fe7ae33d42dbeecf505e6bd193d9eb0c8b05218789552818cf58645b53d5942a8250ea7af93d42c4a9e54f27af5c5414d20ad50baa823a46582fb7506a782c1c3f760a7b0bf3b15d414ae0b4f5632ac195526abcb5331eae5d3feeb15d358326fdd6145aaf751cde67dd66c02) (ReplayFast.packedGroup 4 0xbd3051d834ec2f16094b05c5858ac1456dcb50667823a5ec720bcd304b7fb361002eecd0b40826dde599eecd846eaab34187a170f0fef85afc2dba1ddd5d6687d3c11d2ec156026831fb759b9acd0ae9bb933359b162d05b4a2ee3559b0801596682605e59b0a4369666cb361486ae4ce966c7ffd1c9ae4cd0f1885d5c1aee0b0f06478263d599aec1506076b33782ca160f0b96b53342ba68864ea66c77b5de9a1676f266c7ffd7e9a1e770617878bc115e0aaf04d785ebdd82a0d2f4866857b43bdaee4d06c7643374d1a15d30645be9341b1e08e97fc66fd375e9a15b70f87ab933de9b0c8b7b266bd363ffeb74d0f5b8343d5c99b74ddda685adc3c1e1f3f0f7fbbe3419eafb4d8645ad933769b080106c4bb53412620d310b24827dc17ee168f0ae98322dd82aad557ea6b7535d649fd4d86b6877b57b31dd4d85e685cb5fd19ed4df0a6ab93410020d89057085b843c6e0b370fdba48e4179a0a2d0b16832dc3e6eef1552128235c16d21dd1056585e2c16762b6d417a785375c9a1fb7491cbbe342c5a15ed0ef68235ddc9b0c8b7d266b9363c4a0c8b7326639363daeb38cfb26c5895cc99b64d8fdfb1935ad1afa4cf326ff99413a2a04ce326c7bfda09a1fbefd26c2495549a16b7045782bfd54c9aa4d846eb3134147a09b70b6e877741486342d3fd9aff6417b61fdb0bc58292c1716082b0676961eb989b0801046ea91342dd20ad7052182da59149a44d8fffbe1343d6e9e54fc26c290d02ca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbcd7652748b6149e1ded4d92788b63df20b6917f1708b619ba882d5616826f43e860abf0bffaff33585bf42d049787ebd3f99f42df21685fdc111e1e8f5fe6790b63ffeb82d04ff857fc117ebfccdc16ea0b5905ac02d04f1bff33505b17374016720b62b7ec02cc416c7ffc19c217570b6b87adc2b6e1fb76016c5be55f99802d8521ace33ff9b0bff5fe6c290c2df2d2cccfe6c5be42b5ebb74d7e6e1f342d6e1e0f045785cfc3e7e0aff0b7fb4b342c86fb4cc3e6c2005d79a0d810f5782ebde599ebcd846ebfb342c7a15e30ef1832cc2f6e0a8f0b1f876fc3dba17336ee6bb0542cfdddcd867a8322df39a0d6d0ef68333c124a17d3051d834ec2f16094b0b15828ad7481f9cdd346878941486) (ReplayFast.packedGroup 2 0x3ffea52d057487b5c1aee082f0557826bc2f5ec02cd296c36243ffe892d0f18879243eae0977068787c3c2d1ec02cc496c36243ffec22d055287a942c6e09370afb85d7c2bbe1ddf0bef828fd8f1a16f90ae98322c14861e25691682da5c45a15eb05f585fad2302178b05258592c1ada0b8b0ad58272dddb2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 65, 85, 87, 90, 113, 121, 123, 168, 193, 207, 212] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 123 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h65, h85, h87, h90, h113, h121, h123, h168, h193, h207, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b42 b43 b45 b56 b60 b61 b84 b96 b103 b106

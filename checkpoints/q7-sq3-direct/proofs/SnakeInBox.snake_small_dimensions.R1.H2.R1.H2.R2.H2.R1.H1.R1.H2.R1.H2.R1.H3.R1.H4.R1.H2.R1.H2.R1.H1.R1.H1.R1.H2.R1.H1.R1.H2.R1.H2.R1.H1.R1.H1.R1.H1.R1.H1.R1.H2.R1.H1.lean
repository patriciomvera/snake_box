import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 10939834499) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 110512261243017))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 81000834017453136196747268)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 25840603766799)) (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044522893318) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 9346855575561) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 48932092846103)) (.fork (leaf 31337759285257) (leaf 48929945329673))) (.fork (.fork (leaf 48932092846101) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (.fork (leaf 3959676955) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 51129237069845))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24741763391493) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (leaf 88859811120685952419553314))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 128104447402149) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 128104447385737) (leaf 128104984289417)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898317) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 34637770711055) (leaf 61027123585039)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (leaf 62126769446953))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466)))))) (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (.fork (leaf 33538661834773) (leaf 33538661720085)) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213)))) (.fork (.fork (leaf 134702322573477) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 34638307680279)) (.fork (leaf 34638307581975) (leaf 65425170161687))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (leaf 98531217821735768226848834)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127008023044231) (.fork (leaf 1646665) (leaf 57730333745161))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128106595147913) (.fork (leaf 114912455598217) (leaf 128106595131529)))))) (.fork (.fork (.fork (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 130306960662733) (leaf 130306155323533)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 131406606508239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 140244250521373594172883088))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 134704470319301)))) (.fork (.fork (leaf 117112149942421) (leaf 134704470319253)) (.fork (leaf 121510599237781) (.fork (leaf 134705007206597) (leaf 141453323896930263275028676)))))) (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495))) (.fork (.fork (leaf 135804653068499) (leaf 135804116164807)) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 53332287332425) (leaf 53332287332377)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (.fork (leaf 136903762043033) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (.fork (leaf 143871470702081848601313436) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (.fork (leaf 53332555800657) (leaf 106390194929471083827036192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (leaf 7718346851))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15369789603) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 135805190037703))) (.fork (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574767)) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511223) (leaf 113039213253971786519593046)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 135805189939383) (.fork (leaf 2039929) (leaf 66528440393833)))))) (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554777) (.fork (leaf 136905775554745) (leaf 136905641238713))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (leaf 8255332443))) (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816731) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 68727732084797)))))) (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (.fork (leaf 69827243728991) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4243717))) (.fork (.fork (leaf 4210951) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4260159) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (leaf 4358465))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4227413)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4227425) (leaf 4260193))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4309353) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (leaf 4358513))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4456847)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4407707))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (leaf 4522421))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424129) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4506057) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4473317))))) (.fork (.fork (.fork (leaf 4506085) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4473319) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11274616843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 1925131)) (.fork (leaf 1925259) (leaf 942091))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (leaf 1335363))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))))) (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13691740236) (leaf 13825957966)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1925179) (leaf 1925307))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (leaf 942147))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 14698512460) (leaf 15772254284)))))) (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (leaf 14698528846))) (.fork (.fork (leaf 15772270670) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (leaf 1925235)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x14309fc2874603b103bfc1f2e07d6025a816989a02843027f3935b0797d3f851d1e078103e601f581f5d3dca9fb88f16078f81430096b3df29f8c8444039e039f81d1c074a074f81d540a1804b502d3134059f9c4dea0e990b0e047f021dc9cd2874045bb82dfc9e2895b69f7c874903c103e581f7e07e502860169a0a0c17810cbacda727d7217a00bd20c57033181d4c0a1804b502d31340508603c41464f4d66828601698096a4f7d27ce210010bc0cda70206812e0097204ba04bb01cf40eb0075a077f01e266dfd340508603c4167c9a32780e90076503e501f7a7a5cf105193c4f8427c70409e7c45369c0ea80e976680af36c10ee39fe9f0c87d59ee74f5a43b94f808230839dc0ec6076e9e9704b5264fa10c27b9c16966f5425bc0e7c075903c001e0c0b4c407945bf93d2c3c95369e7b441235137e4f674230812701cee075a03b181db89eb6f1069acd327e9eb2853c03a301d881dfe0f9703e893d6c0fb085a605bf81432045c32780b4d3d2e9b4e3c41464f0f36c9b4e050c02d313405204e4db0273513d309cf3359a9bd43a5e11fc4f2944df8142c0a664f4447cbcf42a6f513cf05f7e90c4436521a080d021225993f040042f03369c15ae056c02b701d281d9c078307df01f90080c040802f201f659c7e85bd20e1210c264fd369c9cfa4f1e456b81d281d9c078307cb83ef80fc84e710f314ebb273822ddc9e280eef079f81d009cda843002864c9f82462156114ec050c11fb1327d5f7e8430024001214242c84310303019f10cfc867d067f01a601a6e0d56034a836dc125c84a92765105049dea074c03f681da41fad050e0802855842f0a19799db68c5f031801dd0478e87f657d42397d0e648afe17e981b800dcc4e87037701c781bfc07b342dd21438279e125108fd048d42f0b369c9acc893e03a72531015fc257712b921d350af42fd30b83817c19d0e4bd20e85040142f0217859b4e0977025e03c5c0f202d7344eba2a7c26dece8703210d740527c12350ab0893f074781d900f0207cc07d703cbd0f9c8a76030a812310ab0850c11fb1327d814c843002400485916ee0cf6433e219f919ee067d067f03e7d1aee0698034a81ae81b6e0afe049722cb89d24850e03d621546743d369c9d0c859917e993a1c0f58b5f81d3b8cd750f468572623b045939914da70beb2be456bf037d903d623db90aa2054459e74dea45bf137801f2f39ba9b4e0ad703a503b380f060f9707df01f90829b38fe9cd2850c80f3050c814d4da702861356a680c1cf5fea410019ca8840a0222039dc0e920e9e03aa03a5d0a184da7272d039fd9c1a3cdb788309bf272b8ccec7575369c193c4e0d8075048c671ca26fc0a164141271f939050924053319b72347d0d208cf7067f01b001b1c06c40368843111fdd0221193d02ba9b4e074a03b283b381f7c07e480af4da7271822b5c0e940765076703ef80fc8401a0f31050c20a0937b19c4c873c03a030225982a0c9e2706c0c68200212310ab0cda726f6b385908c20462023181db40ee437c84296829d8761abb0b0eeb05586040a327814ec0615270623b781fec405d42184d0182f0a19799b4e4df41ff0231780c604b9c196f08f1d75e487304399229780dc406e603e4217340e3a0dfe09e782d7d0f66c08c47d704014246b369c08c80465046701dd26a343ada03141d300ed10196204e0b7e26ee937809b7c0798077703ad81cfe0f2e75cb096f03c001e0e021c142c9bac896f039f01d640f0007837ad54da726e6a2b5c0e90074a03b283b381f7c07e47fad040042f03369c80b284b8025c812e812ec073d073f01d600eb40efe03c101e2a650426fc9b600b7e02f03369c9b568ad702f501d200e940765076703ef80fc905420e8a076307cb01f400a18d3fa0800cda84204c0439fea404382f0a19790bdc0cd7033601d440ea40edf03c601f480fc20fef03fe816980a1804b526ca22c389ad534029b223c4142184d0082f021975193c08fe17dfb3205268423f6090b210c410dc2121467b219f10cfc9013467b819f419fc0d7706cf81a600d2a06ba06db82cb85fa620a409cc217cc0b3485d0022f01995558aaa660240095e890ca4d0881ac3f5d701ea4a15c089035843b810f09abc4d5a43b981f940fd8bcdb1e7d046103b301da179b63ada080285e166a922b7c0ae0057107cb01f8209ac1005091a8558669a2119008ca08ce024e81da51d6ea3f0053b015610bc285c50a6205ce8471005f04b83934e50b02067a02dd274d8b99c17850be0970702c08e958a29d34c90fa1326a0ab0cd2d453b0f36c1fad220e0ab0865d43ce901890f348b771f87214b40acc0560029c9133914ee079551fb048590900043104370befd19ec867c433f240390c0c0cf7033e833f8153e0d5f06cf81a601aac0db7055f2cba90a8c0f374457011640cca8afe03ca2c6f4314c409c0800cce242048102808880e77039f01d180e920e9e03a881d4c0ea8330843442345d19ee068206c701b4c99c60e97667383ab94d5a438a0ab0be4402e11051c73fc543862b415610bc0865d6658a17a00bd20c57033201d540ee20773078f81f580fca07fa03fe8178c0bcc0cbf0330893e90c0c4cbb44df818380c1a07ec47ff3330914ee0b8f12bb3ea291fb014cc48328b7702de891a9095321fe1e7cccb607ff22dfc0a6aa1960ab08a7626590ff6c3f642df8d02410010bc0cc9f4206825bc097004b9025d025d81cfc075803ad03bf81dfe078203c501e301e3d15369928876303e501f409932389a1e5d285f46c7233dc1abe053327d7040042463320508180461023101cf00eb2076203b301db41dbe077202ac2d7f80eeacc8224420eb69eb21f3f82462156193fc4a312609a14b498324c6d603cb31bc1ddea85f52b2a18340d908792467f029de5b1c156114ed222a82824c6a45bba86582ac33175137e0a76029d029bc0a6c408b5c5022c3816fe0f7e5cb707c9a62c9022d94740b7f0f410558464f029dc0a720a6e2627a12311e7ea3f60b30ad97a62521e795f7eb2c51ee398408246330741d6e23e703cb21e551e5e2fbf51fb0cb1489608606049721a4d0d288695467b819f419fc068806af8367c0d9c067e045fb30981e6c865d479babdc40f26854417f3a82b15a260cbe599904004a2701039084a065d4314a4a890cec0673722f048c542fa1b2119fd2d8e0802881f260a92c343a04156114ed26260802848d65d12207c0820088f022401124093c093e03a901d5893128c9e24ec92f2d97a0074065fca18185c4084e90b8b81d05934c381b0e8505e15a9012fac0e98b80f608d865ec0e9a971703a721d052988381b1c3287428200212310bc28b0e02218befd47ec092e4349a1a5519ee0cfe03440367c0cfc08bf605881d35289c074e42072531008b0074265e8c41b826c457c82f8a5bc94188a17d7b8e256564e7074ca5e281d0150623dc712b2b26503a6410010918855842f0a23f85f7ea3f60303065ec125cb52003a621a4d0d2abcaf067b833f80d10067e0a62022fd08c0cba603a6a5138113e040e43a0a1160143c40b0974b184e0e9d05f04276213603a152e6d16ee407920a09022d814d246675cb25d60bc2865e65b122f7817be0c5e062f818c00cd40cd603ba12dc092848f3f64a212e250c2a38100fdb040142ac232d91cbe8732437001b980e3c0dfe03890e0400fdacb734b7305b9d0fecc44b03d52287809d892c142c032e583f8a15e074c0165a0918a831142faf71c4aca87ed436421fc50c0c193303fb233f86be00695511f048c4246a19799618893f053f815000a82054203b201e040f9807d3066792a581e5ec936464f1026916fc048c42f0a31380f9c86152596a110c28bc8dbf46e728fd80dc00dcf049721c080e200e57072f81c940d26b2be067b81a2008c08896259703e79113e07a3427d227bd0bf0187231ec3e7e091888fe11fb024b90d268695467b833f80d10067e045fa11819632040057c8a5f59089835f80207211603d6410010ab085990a270227c1f3e840e43d1a2bf808b00a1e1d3b87aca54b048c8246212350cbccad342e502e58172e0ede078b81f800ff0049a049b92be150be86c8467f014cc0d2a1ff1125d079d656a2327895c896e74cbd83f598f1c3cdb4a2f221fc0fe686e14371037781c7c0afe02dc22dbd192e11fa1fbcafbf4cbd83f598f1c3cdb42bc0517908840dbf437001bb00e3805b045afa18f8239d23d6045c10050bc2ca9b44bb812f0097a078d040f017b080f2c88a42ac2313895440eef6554a16642dcc16e76225818180ef28a1e027521bf10dfa8dfe437001b880dcc073406eb01c0c0e58073208350197118ec061c08a5a13e10a9811561e1cafbf45bf018180f0aa3c80c7b078882462a17d0d908cfe034a814cc3fde24ba0918c141252023278951ea85f46c721b2119ee0cfe034401a54aea41005091aca6e4232023380ee00498049b023f80918afbf51fa0181832f6092e5a9001da50d268695467b833f80d10067e045fb29d088d698f60ed904004a270103908b0173a11c443d0820021005091885e1432f223f85f7ea3f40cbd824b989608693434ab226919ee0cfe030b030b80c30079e5090a1a201b3e067e0a27022fd08c0840e622581fd1115c0458044b010800f5087b1495404a6c15fc04124a2f02bd8131e335d48a5a4a78388d022d947448f1247b02dfc91061e82091889bf142fa95950d90860d0b4b233f80d2a44d6080085e0456b815b00adc074a076701e0c1f2e0fbe03f081f90080c040802f202f3882a0405743cc22ddc0b7a49ea464f0123111fc053305bf01f658384c33f425301231125c9005434a234b919ee067d034101a140d100d5f06cf8343c0dba08bf42302f86808a28a8f0b3186298246212a4091c49e9456b81d281d9c078307cb83ef80fc207e420a81015d0f308b7702de927a9193c053390530b7f1f9d04014246b2621103e04100447811200892049e049f01d480eac4989464f127649261275a16ee380f02e2874ca4cd327080e98c9c903a02a17d7b8e256543a7244040e9a860617b8874184df818546a402fbf64e1a5b9a4c5d02c43a6c15610bc2a8310cbd85c380e80971703a6a1d390e82b81b050f01d09934c14c41c2ba1cd10dc00726072f839bc70b0173360fe017c10ac604d802c2461482ac2502d09d009cf0390a1c890dc006e2038101c1813de8abf0a09381003a6326440e80bdc712b2a1d390e9a8606816509bf030a8d480816896e617dfa1740889710f64adb022e0bc2865e64a0a2f7817be0c5e062f818c40cd2066a066b01dd092f0497442969223e4a142ddc8116b80f02e287ed8200b25601e7ea831142faf71c4aca87f643f6a3639220207f143030183432660b4e067b83ffd0d0a068811e3a11811cbe87324228a1b800dcc041365f54942464f012350ab085a82414ae0400fda861511e3a397d0e6086e0037101bcc0e1404a0429881ef9152c95ba329086065f7f49351fff048d432f322588282491c453f815000a82076403e9924d00fb08b7f81170c9e205322ddc925e852d9105065d649083cbd50bebdc712b2a18201b1c8d8f4880833dc0cfa2e4543671dd485bf01f390c2a05a820494829a48ba2ddc8116b80f02e14065a483214b4911e408945bf81561920e89bf029d029bc0a6c05bd1a80a3df90f928b7e72d705bd91ff05a8247d9223c8112c8f6247fb23d647ec2dfc8f1a1e82137e48f191e548f02044b23c491ea48f445bf87fe85bf87fc91cb226fc6ffee28216fe1dda0802848d464f1235908ca0466024e81dc091cc05331d6f2fbf4298829780c0c197b075f21d810ed285e152be853102e740c9711dea295d0af45c66091a865e645c21728172e07f8029981e750bc2afbf4298829780c0c197b07bba1f191facc05d431f051791b7e8dce43700373c0e380e5f039282d7d196c857a2aeb48a2645981e7950623dc730a5055844df8befd0a620a5e0303065ec424287bc47c7312c12dcc063e222581ea1143c297e79d9489f1967a26fdc34c2c38913489bf12b2b225df514dffc7e1cafbf43031f3d83c083c5c0f1a407945bb9223891148c9e9105052d244582df83c2d222416fe1e4a0a660eef430a814c414bc877214ec37ff70d305a8243fa2ddd206c17850cbcc85342f6817b80c2c0c2e030c0335c0ea4077003c601f840ffa055863c681e7914ec240d45bf0befd0bba0fd74303060450ba016e622259105d88cec78523a681ea1899a08bf4230228781f1c88ae022c822580f62929b0a2f12918200a15610bc2c82944b7825dc097804be03c081e0c1e2e0f1f03c8101e58f1a05dd0777a29d80ab08b7e17dfa1818906a854e054f815440efc8ef6464b81439057415618e6a1e5b63c0a5b988896446743bcb1334143c077e49e904ea8246a19798fb2893f02a0015041d1e0764077f83e5c0f9807d607d7102990ab0c78d02ee83cbd14ec048c42ac2197516fc2fbf43e7218188fe48670239aa33788608b94102560154419ee07c04ecda1eb11a7e06a6064b826b80d12850e04ef01440415c867d04bf01a8c0d520a2f027a03db9131c1e8e0ab0c78163c291d340b3216e622259105d117e8f9f43d1b119d115c0459057f02878899a07ac43e02e9dd192e09ae043f882b98c284182080285e163e722b5c15be057002b881e080fc007e503f341358246a19798eea85ca05cb02e5c0b980750076f01e281f7c07fa07fb0903516fc2fbf47eb218188f1a05dd03cea8f9c80ba945e46dfa1b851b9c86e003710373c0df8071c072f81c340e340725195f11e7c8f02c74d0b73022fd0fe688ae057f018a5187c168e0cba8670239aa17407282054e02a883f790f8c87b042bc0325c135c32b745afa13a90a389a668f0c3f5a0cbaa85f5ee3836394d728cf7033813198c0bc05d832ea15640aa6164b86090400424631d342632b482445fa118119ee05530255022bc38fc42a60bc2865e63972315c18bc0c5f031801d580ee80f1e03f2010010918855842e6890355f7ead7c02ee818180fdab2de23a291d34117e84604255012b008b208af0e3f0103919ec8cf7098caf71c113e0f3f4954029d89b6c1a210d128cf7033e836381afc285f207205d3832ea17400ce0473551f589ae4153e055105afaa17c0f90c4ce03d9a1c751e7e91e6279f065d465f019c086088abe467b81b36349c1001091a85e0447f0903516fc46eb4303093e87fa82fbf42b6015b80e940ece0203010200bc80bce03ecb05340f30c1c2619fa4071163e42aa02a181c850e448723439223ed90dc006e2037201b980ba00def038481c701cbe0706037a81cd80e1004a0637883dbd0a8807a442ac217347c168a6e065781f050b64847604678cd44243415610a72063e02388147930a695160918c67342cc91ae08db4855902a9812b00aa243044ecda33dc1a2e86cd034101b4c414854ee0800848c432eb1b10117e84604255022bc38fc46bd1fea11b283cb6840e4338057c067b41d281d9c07d9595b3053485541e620cba8689468b219f40d000d7e035919ac83f6215610f7a87f5429ca85da343812310bc0865d634690c114d720cf7035301b348d260abe454f812b03b36868943452345d0cfa0cfe034101aa41afc0d9703698174d197e0cde1fea0144041480c564517a17d0183c8bd6615387d9835921a001a2c06d2045fa8290cf8415180a88348243f621ea55ee21fd60cba8661065f0154c7fa81668467f019f80d2005d346bf219f40d1208bf627621d281d9c07d96153905343cc41001091a855842f0312bd0930049922aaa17a80fc60406020401790179c07d9595b23ed9829a0798619fa1f710a860559057f117f10acc0ace0567815800a720a6e07b7a1f050a8c0544023b01e918bfa867202ec0c6a9115c045903d6b18400b9a4636467b81a201a3e069c023021219112c0629446781454187c04a84270ac92c6f7c17850cbc86aa036f118890c84064a0657033bd253a8c3e02670ecf5766e8706437101c880e6a05f0430d066d82f0a197563880629461f019cc253abb3d426701c158c2806e002f82397c96ac18900c0a8a0f4a688e56832f2367d0da286d3467b833f80d0406aa03480345c090c84604467814500b9a08960a47212a10c84c72a508d157228a014c40b9d117581ede863e0238917a08be405d08ab9040142e6816c98af40af60b838104910ae457c158607ad82462367d0da086d14369233dc0cfa0cfe0340034bc0dac06da036f01a340d2006b20236103958cb412310cba854602a201e918b7e8d9f4368a1b4919ee0cfe0340034bc1a7e06a4036b01b680dbc0690034f01ac809dc45ab0ccb048c62ae219c88b3e868843452345919ee0cfe0340034bc1a7e06a4036b01b680dbc0690034f01ac809dc31965d9c012a80b9a07ad42432233c0a2a457a0270a5c1c099d15f209188558432ea1979117e84604457012a808b2089603d6a14348ae28cf7035301aa88af086294288230f80ce60a4f4267076782e668e5f439821b800dc40734039c019b566b0861a0b8381785883017c20af4063c0b650558432ea17340c528c3e03398523ca7bc15611a3e069c02432233c0a2a05cd0314a1385187c04ce0ecf05ccd1cbe8730437001b880e0a06f80507a1588254419750cca86da467b81a20117e845974f5040042f031529097004b9025d025d80f1c080f02f282f3dfe0415610bc0865d6273a18b00c5a062e02f3032fc0cc207ec43f8293e92dcc45340a4783e3d14dc1450229903cf928bd05120d548cf72a9114500b9d1144c0f7a863e12be811c48a3c9548467b833d80d9a15404344a19f40d5a0549444f8dd650ae4524a08029e5b42a702a7c0aa205cd07c7a1ec90b648c9712bf94b182002123189fe43044f2da33dc09580956067b01a100d6c1d9b4344a19f40d520a2f42be8130409c00429081d05590aa4233dc19ec0d2f0366855010d12868a433e833f80d520690227607321080088ff023a892bc28cc1001091884aa04578cdc42434befd89b007e86235a182050bead9756c42440419fc0cf71722a1ac41afe0d9e2d4b3dc70b731105d0ba0446742ac912c1899a44ce0f9ec14496b60558823b10d3c89828cf70349834bc1a6c06aa036d0cbc108b22f070c530400432ea1a201a3e08bf4a270121908b208af1052018a50a28386b4207219cc0cf893dd0a4d44a60ab1055862520ff50890007d903b481d300fd0bdc703cd229da0a1c12350ab085e0432ea17a00bd2062d031701d540ee605e6033081fc12dcc04a04379a37b90dc00dcf072f839b820d42fca453703e3d08ec15914355235591aae8cf7033e833f80d10067c06cf15408246a15617fa84446223b21d281d9c0f6f4250214e52af415615f7ec4602236af71c0f748ed6029c89578984511ad88cf105e0ab08f36476b029d9be445b98889605d002a4a1ab119ee121e81c904014246a1561111e044903a6a1d0d4aa244174b73014e40a863dc703a03112c0e82c43d44c7028780cdc40d613df05e048808227c414813226eb3441243a501d355f7e96e6220ba15180a883dc702ac217850e808a7603a72531088528cf70344022fd08b220a40314ab4190e848c3e02f885c1c0be084d8295105e042f0a19751a7e06a406c701b68721204ee0332a2f59767005f103a125c1c0be084d8031214a8832eb0c113cb68cf702a9930282002178187e226b92201a15b00adc0ece0203010200bc80bce195430534867e1e620918afbf542f90fd43cb684ac02a88766d87a08d1742f881a08273086d341490558453b029b872821e5a091a855842f0219750ab2054602a210e245f7ec3bc467b834bc1a6c0d3f035201aa81b1c06da090f0e42409dc285f05eb21995767005f1033910f41159e0a7621c523adc0c8452ae0802848d42f0a53102758170702f8212810b020465046703add0eba85ba426c01c790ed886e003120397ca4ec10010802848c4246a17810bc2865d43440347c1b3e08bf4230212a8095a04590457871f84148062942432e1ad081c8c3e0339814500cf88681433e81a080d300d3706ab01b28291c285f05eb217c4871414c409d605c1c0be084a042c081194119c075d43b0216e93a6c51ca29d81562091a8558476710534094087984379a1bd10dea8dee437001b880dc80dcf072f81c180e460e6e195f041a85f948560053701f0508ec434f21afa33dc0d100d1f034e0367c117e84864457011640c52851503d6a30f809c284ce141f065d4349834bc0d5406da036f0487865e08665422c819c80f5a93774321033bd187cecf60cba8d5f4358a1ac919ee0cfe034001aa80db40690036901995090c85140314a19cca4741231091a865d432f309b90952048e215503ed90fb88afe2182233dc0db42fd3055f21ac10d6286b2433e833f80d0005cd02e801a340d200d16036901995117e84604339022b80954089f062b218a5090c87a44303030f8119e046c6183012810de686f4437b237b90dc006e203730373c0e38071a038b039ba169415610a990c020918868806af8d7b445fc12310ab0865d469f81a900d5406da02770bf4c157c86b14359233f80d0005cd02e801a401a2c06d20332a22fd0ce43b380457012a80c5287ad4243230f80ce6050d046790b650ac00a6e215e21f051bde9048767b065e4b9d10b350dc00714038c81cd0165e066d42d0a31d8163c16ca0ab08def072f90b210ad45cce091886b14359233f80d0005cd034803458117e84604255022592b841561159c0a6e03e0a2a7c08ec0abe4358a1ac919fc068002e681a401a2c048642302233c112c12a20b320578214701561838607a443ee22bf84aee8539053703dbd0f82897f054f811d865c88d5f4358233dc0cfa05dd069f81a8c1afc31aa42e9a11656ca412350c0c058e080e216400e4287224391a1c950dc006e203720373c1c5c071c073781c681c7c06f5038a81cd81b9c04a042ea909bc1ede90ce0272a25fc0f48ae7a4ae9063e84a30558432f308f41ede8539031f109401f6cc253480e21c850e4687244a0521b800dc806e6033302a5c0df40709072f839bc0e6c070812a2a9549e9f4d48031ec1f7208e2936a0ba2048c4497240150d288cf7033e81a200d180d1f034c81a701abe0d1e0230211b0157c889f0ad69d6f8246308d4157c8d5f4359233dc0d0041a7200b048c42a7108bc1f6cbb4002e8be228246216648436846920d0024b9200a8694467b819f40d0a0688034e034dc08c088bf4228a25fc09c289fe09ad065d60f7232f80cdc41f742509073c0f48930f0246a197983868606080e218480c548721439121c8d187c06e0037101b901cde0e76037a81cd883f804a04835091a0336c17850c94064802f825d15c27412318340092e4802a1a5119ee067d068f83478a8b4123183ae41e00497240150d2a8d2e467b833f80d0406a8036a035380dba7e120cbac1cf03d22819d83868cf7030301b684b1818aa1b3e86d0467b819f40d4c06da035481b54fc24113812fe0460434421a250d148cf7033e833f80d4c06a9034f1d9a97b887dc82ac219757d448ace02b2014e414dc0f6f43e0a21dc831641a642a2906a8157c855002e9019950db48cf7068f81aa00da80c6e466d048c435921a001a2c56c2832841a05eee22a7c831a86062b471005467b81a140d1006a206af81181157c8451454f0154012fe49da0a8c054420c68401519ee0685034415a49eee21818a8dc123582f084a91eee211d80c0c101c4390a1c8d0dc006e406f781bd4094085cd062b25b0d0da288967bbf048c432eb05750ab2054502a301510125c9005434a21a591a5c8cf7033e81a000d040688068781a940d4206dd045fa13b80cca9ac3045b22678280c12310ba2092e4802a1a5119ee067d03440357c1a1e08bf455f22a7845b505340b4c04b580af055845bb82dfc16fc0fce43eca29d82864145e79b73cb17e1d0fd71c34879a8200a178515ae0adf02b8015c40ecc07cc03f001f880fcc04b52069a2ddc823a88fe17dfa16f45b2e853316c4243110c1023f6067f033dc0d9486950358835fc1b3c06821a4ea1a04244a11017b930799447f411a9c08970e82ac2befd5af80b7f02de818180fb48fcf51fb029d84ae48430206ba5b980fba85dd2080817340ba005b045afa233c0c7c40f9429887b8832f21c710e3a86e0037101c780e68073066b704004246303ac125c8693434a233dc0cfa0688068f8343c117e848642123e1a82463039119ee0688068f822fd0954121a080085e0432ea33d80db439090332abf4c27309e0542f9822bc7da8103a5e663ede0cbc870249f3a541a045a23f85f7ebae5152eab8440c0c07da429682978177e85c505d7a34f8200a12350820093e03a901d580e98ae20047f0a97514bc05c51e578d4800e8893cf03a1302300e9a97180e9d0b4e79bb18f60e9d0558450f131aa02d0e03c0e800f3f03cc81e781d6e079d807f048d432f229fc0a800541074781d900f9807d307d71026880b43cbe0ab08a761c0781f390c2a08fe02e10a9750a620a5e07b721f010c7c0c97528305d0595340895ff687d8a0408ccec1d5e0fff03bb01ff80ff80fcf8089407a1ff683ffc0eec07fe03fe03f3e00d4ffb4757c1e041e2e078d03c81019d137e380f03c2a156111fc2fbf60342a9750c0c0a7602988297a0334ffb43c94f5a8777c17150ee41da41fae07ed80bd0f3f03cf03adc0f3b01121fad015e0ff0230c1e53879da02c40268307348989a1403b82002178180344044420301020179c079842858ff580fb2c049429a01835d9843f398074843002998c315ff1d01090a18e03e0a18403f464f333ba014b00d080743d6a0f3512524a7b05585f87214b40a720a7705373f4582180f5a80f34afbf4303023f847ec2e111432a14b40b8a7c56775e87a042180959521888d8e436421b292fc28cf7067f01a080d1006950340a83684df814307fc03baf42180ffa4701e400e1c512df210886052d75e53ff24607018247360102a5ff8216a01b1c8d8f436421b296f908cf7033e833f80d04052d034281a200d440d5f035f0367c1a1e06ce034a836dc0d02e6da0b5017aa7385197859b22415d35e414d45f7e85a81d7735b682002101808100fce429a89034510c0bbf5431ab7f82ac2327814ec3fd8430a8f36d28bc85c225a9386943eca582d0c0cc016080085e04206825bc097004b9025d025d81cfc075803ad03bfc0f04078a03c603c78101e05e505e7814307ef68b771fc283bb97f40843012b2a18180c1a2d9e43c8a95d809188558429988fd850f2869c434f233dc19fc06931d7381b44125c877d4254829b8192e14501d150f6803bd4156178828c9e1fc4816f416fc053303c22fc390a720a6e11fb03bdd0efabae7467b81a700d5006d4143ca120c0a3293df18dd0558453b8fd207ca01e12137e3f811e20a2df9fa542dfc16fc079151f501e112864517a7e920eee5faa210c07ebe07915fb40fdc508863f700f090535511d060c120102efd6d488cf70b0824879156ee2ce0918848e135f88fd10886078443060b7682a2ab87a0ab08a76028601231682e28581447214c41deea48d1fa707849e20afd290a1808fe11fb010f05c1e0bbf4d0e869b4d3c4f36c3c241699fa3c10f5418c23f80a66f5da0918865d5fa081725f9d41d140ec207ca03ea03cb90a163ce527d7048c42f0219757e4085e80316818b80ea60771079f23e3d0f7a850b02d308fd87e5230c5125d0400434a21a555058867d067f023581aac067e297f3f17473fa142c0b4c338105dfacd410c10060b502f050c02d30fc450eca07985862b0ce952ea3ad97ac8cdba204e3ea203cc03bb81cfe0eb6079703cf80b8404b402d30fb480a183efc57dfa18186a4017181e6f0f36447f0befd0c0c04004200a17850cba8c4e02ee08fd82988173a1a900a0c850fabe5b05a7a2bf84ae4857202bd02bd80be0970702092c5e8084007945f6a04039081c8551067b233dc1abe0d9f055f218a50ce0dd8e10dc044d6eb3040142f0a31380bb8055c11c7229785f7ea53603cb21818192e238f0b9d018f86a402545543eaf96c1cbe8730437001b880e3c072907270fab4169e8afe12b9215e815ec251742f821049167e04de0c0b040142f0a15e00b28858202c0810490be084721e6fa2cd82d9417810cba850b1f28217a00bd2066403a981dc40bcc0cbf0330816980b843e8e03f8212d449f486061a9024a98200a1785189c05dc02cc812d049f4860602998f3d00b9c35201419021dc47ec28654a620a1f52e743e5b05a7a2bf84ae4857202bd02bd82e0e05f042092108062f407b24200291a90bba045902a88766d63549e5b4aa421a2511fe0cf7033e833d80d0606ad020721134287c20de1c6c8e37437001b900e6807310835094312cfe8cb745af324f82d30f64c7b8604b50200214cc7b8c3d6702002f90d081411d1661110c421c5040042f02f7650ad8056e0203010200f4885c21f1803ed90af007dc45a70f37520388721437001c40b35412350b503e2b5e792f67080e421dc091887dc457f0f8647bb823da5da001284200a892e467b81a510d10067d045fa343c463e4a8a0c0c101c42e801c850e448723437001b880dc80def072f81c180dea07360246212350ab0865d432f2ed050952048e0819a128119ee054c0697834fc0d4806aa036d01b78243c04ee17e9819950ce43b3802e6819b50f5a8c760286895150c840c970677a1f052d868c56461f011d865c6b7f05d9ea22580da28562067f012a10d207bda091884a9024732b68246223f87ad4ad8856cbabefd0b7a0cf7067f018201abe06be034a8367847ec092e5ee385a95722c5afd96fc1d140ec207ca79d5040042f021034097004b9025d01cf40eb00efe025a814cc09188558447f0f5d50c0c08771ebb28fd850f28b77034e21a7919ee0cfe096a01a4c75ce3a2a0368824b90efa877a42548325c0aaa0629461f01734a45c1c850e4686e003720377c0dea1458048ba935048b410010bc084f11eba21034097004ba039e81d601dfc04b5047f014cc7aee0877143ca1a710d3a869e467b819f419fc06da035181b44538213fe1d90862982de821dd44744338271414cc11fc04b41eb5a1d140ec207ca09f5a43216c441709eb4ccb517dfc10017abc840c1eb2021dcad5c347d0d208cf7067f036380da243b20800848c5eaba1028088a044608e888be9eaa8f3c17dfc10010bc0856c02b701018081005e405e70f4a41edea5361e9aa40710e428724437001b980df40709072f81c200c7c25454200a156128148c97054b814480a3a851e441f101e9e98821dc618a17c6619905bd0a620d48010ee3d1e034401181113ef3f60a88097f1e8021818734a85bd096a053106a4008771e8b233dc7a3407dc457f23d68246a24bc09423249200b048c434401a700d440d5f0230222fd09c28abe42270c61813fc092e434a21a590cfa0680069b81a8409ac89de14e0afe79e7d8d48021640fb64c2707dc880e21c850dc00710085903ed96fe41f722c8230100ab116ae0a2c1580886221b290d04068179d70c97196d1219220313eb46afa33dc1b1c10c44d410d5f4358a33dc19fc0d8e08623b01831e8265c2fd417146a4046da0ab089bf053b01854794e3cb142ac2f2c10ad0056902b2814380b8428321a900f2bc0af011b642ca210050bc294c402c0816082cfe85f042092397d0e60863c04cb01b800dc409d746fb01be01c9c09be42fd28e19166e0b36261905c26ea705c26a43065e437e237f926deb6c5437001b98191edaa2091a865e42e401728172c0b9702e603a780eda078a03e803ef80ff40cce033401708783e04b402d301fcd79223c4f1fbd055842860f2150ad0056902b0828780a1c2cc147a7a1ec10ba0b5aa080285e15e35a2bf878e60f4f42e80b5a80f60b5f809b00165127140af602bd013b10be089af2bdd358202ca22bd80af43c591e32af0040c944d7675e48a5e029881f191eeea38c217b040142f0a3138271412f342f8213b10e44842d037101c680e5a8fca080293ff49a421bf10c4806e006df81c64082488b70b4705584627015e02e308b4e0388a1b881c5e071d0396016712710061d450f3ae88246a1979775e85c802e502e58172e05cc074f01db41dbc078a03e803ef80fc007f803fd03fd8199c07fc5e102f0880f3a85c005bf8156175d83b0c429d0ebc477f83f7a0a16060d65c3386a1fad07f3457f0f0610dc02fce457b0eed82ca415610bc28ddf037e01c400b28857a057b0f0240be0bc011befa13b111be0568122f0401439121c950dc40dcf071f037382a2016e2080285e144db0181025b0104a0ab085e142bc0eed8778ebbd302ca216040b043be042b40ef9d0dc0072117e7217c111bc099602d8213b523cc1c760bc286fc038e01cb809da8b5f5979167782f0abf745be085f0446f0bf395f9206e0084981bf00e3837ed42fc8b5f881c2bf752070858c0390a1c890dc006e2038e038f80b60848a0b7104014627016490b2c8582081c218500e42872543700373c1c5c0e5706e7016750b38966d0c3b07104388a1b800dc42fce438e823782d8412310cbabb0002e48ee850e8a0761077f01f281e5c8faf4285818340a689a8276b8079107e703ff80eea0eae03d02142c096a23961dc10ee4c0fe485a476e1048c432ea16640b4c10f205dfacb7d26c493420b4b23639094a0cf7135ca1af80ce005bd6a073b6e02d30ede126c48d8e46c7a33dc0cfa0d9f0360b5db92b2a486519ec867c467b819f41b3e06c147e332df4b5f13628246212380bb004ad02d30ed8c0fe4b2df43040182c0ba0572a0b3232df49b124d081b1c9101067bae4582f0219757696862c031681d4c0ee20f3e4285818340a68065246d7a33dc0d2610d702d324fa82f02ecb90e90076505e701e610a16060d029a02dfdd99431591b3e8cf702e890058246222b809540a0f426735ce822c930a82ac22b3c0ac0336748270a0f825a816982c86399c2c23040042f02ec79097004b907772142c0c1a32f5434f233f80da205a618ad065d4332a19d8b34410010918bb134222811181cfe850b03068169821c404b5117d3af6475b2142c16fe04b502d3333b825a090f829abaf2868fa1a410d248cf7067f01a081b1c06da036881b65bfec19f934fc26fc75d28461073b81d680ec60ece03b701dcc0eec853505bf8ebb011fc050c72df05a41cd801430bd545ea97318da860aba055e1ccb10d782863ae49d0db7c9834981aa8a774b5f1a44c17810cbab8f945870eb3d0bd005e90316018b40cc6066403a981dc41ffc85a6025a02dfc0a6a065346d7a7e9543741001730490271d540eaf4757e3ac6420501699d5dc10010ab0b89a1d53210300ee43aae6fff073d03ac3aa683a481d99d534123175668495025a02dfc66568c0e0304a81782ac2e268754c87721be4214b414de075e425a02dfc6fd2cdba0ea20edf1c4d012d4080085e042d30e95174ca840d025c012e40974097603c101e301e3c0bcf1d33a16641e1e88fe02ac22dfc0a6a23f602e80e2555b7206061cff02efd530a85c0057f033dc0d4413fe03bc2287874e8077a5d3ba14d80efaba791c3586299533217614424cdc115ec057a6d79065d5d37a19d453f0933e54cd065d4332a4a891b6c8551022c819f40d4a14020f0c8b4e1e1f3a5e05bf8e6d00b5035b9738507f645a707f182f021790179c07dc45a703ed916fe39a52f5505ba46e78e3f8200212310bc085a81cf0a1034097004b9025d025d80f04078c078f02f3c1e1e8b7f1c5ba18180a6a39e51d058e8f450b0b5ca0ab085c016c9a1c410e2686e006e7836fc0e420dff1d13853300ef4ba2a467b81a8853820778450f3582834981a905468a87a0ab08a6f029b03bdd0efa8546031a89b19145e8a9f03542544d50f4d6080b268aff02c00418025e684ed461b01bf56fa486e2022901ba01c5e0b3e42d7083f82cc817400b802d93438821b800e280719059788fd85b7239fe057f39e8836121b0d0d8886c6467b819f419fc0682034981a900d5406b6036b01b680d1a06a3035481ab40d2006b806cb81b616fb42efd175e1e9c0b410558429d017186bdeb64e091885e0432eae6b8738685e405e702dfc0a6a39a519800590c5ae4b99c05dfa5841094c04a30b01033dc157c8665468f836bc1b6c890f432a219f40a460dae191d35b95f7f040042f0219755c3eadee0b79a48bc2066855a055b8297c66542efe6bb8b5ec220317aa460701824734a102a485cb6a1847f02dfc0a6a05d01979a30380c1239a51cc62d8582002178115ae056c02b701f840fc80406020439978362aaf580d0038920369062a830331558349a1a551a5c8cf7067f01a081b3e0daf036401b75bfec1b090d8886c5467b833f80d000d8e036d01b600da4dff60ab0879107e703ebc0eea0ff7075703f3c0ffc0fff1bffa14b40a740a6f029b03df90f9284b41cb70169952ec16f472d605a65f7f05e0432eae501197c05461cac04e610bf805fd02462169847ec3918467b81a4c0d54092e454f811d9ae7412310bc085f202fa017400b4c23f61715048587282092e4349a33dc0d0a0688035101aa01abe0460428d22af911ac0a9e24ed0a9f3cb7390d42d208fd8723436d44200219756ec6386b433a819cc0aa0376e467b81a201abe3925434a21a55722e867d067f034dc0cfc04d4490b01094ecdc10010918892e5c8ea19f40cf812160cbd1e05834c034dc1aacb87672128cf706cfa0a4820021a510d2a867d067f035580cfc35ce490b023b8cbcc169847ec1318105239018246219750d2606da036f04878125cb5cf0ccb065d4314add8c70d68675033984c6519eeddba71ee05a871bd05e0432ea17a00bd20c570316018b40c5c0663033201d4c0ee207e503fe8178c0bcc0cbf033083ff90fd885a50306016f84954b4ff0ca338971c4c8e278713438a01c588e3580f22e28a718a855d086ba1a4d0d2a8d2e467b833f80d040d9f06d781b200dba38c742d28c5683c201f65bfece3040f0807d902d332d682d28e2f82c16e1aa080085e04206812e0097204ba05e7814d42c8638951c422e1e8bd18414d70f49a9c715a87844306079199b2236390d908cf7067f01b080d2a10d71c51216986d42d6e60fdc85a570e30b7f05bf07ee83c481f780fd4b86a1fef0f9669fd04004205b875820021025c3c4e244712417a80c55386f0cbb048c432eab0c857ac0bbf42e8858085b72092e4332a18a90aa212fc66c5164316b9211380918848e16ed0b7142fa4adbe43512af5819ee584208140e975c350eae8200210300ed0b86a0eeb0fce1c0787ee9c35a19d40ce610b6177f12ff0cbb05a569bd384642180e1310b4ae04270ae8734439aa1b800dc4072603950e1600be0970702c20189009b0181609905b720cbc906a1c27819b5709c8c76039c24aa432e418957814156166fc197a0ed004b502d30befd0c0c130b3a4904b502d30e0400fdc876817dfa1818703e2ff011fb015610b822ff20a6204b50299807ae5c15a15a4143c35cc568b01e956ec6062946cfa7e94b8b419755ff8282e196e81e950f72aa5d42a20d4e5197c2cdc167e9021847f016f424261b436b9710e2081a810010918b493540d2116008b2040e444b90d48587997b85bf0d225181e060a0a87236391b1e86ca467b819f40d040688035f01b081b3e06c10340b49e858701699be44197550c8902a032aadfd80cca86730c5105e0431982f590bfc18a20af005c02cd506a603550287c293410052184841252c00df7868fa1a4919ee068206c701b680db2102a12c42cdd432a415610df406fc02762275d143c13360e20871343700373c1b7e072106ffa82e8200a1bf11bfe86e006e7836fc0e26041242c005939ac117188200212316a1204b51b1da16646d548b77047f0dd510860145e443f836fd0dc286e346e721b800dc406e406e781bf00e380dd7038d038f80e540715039b01c94165e37a74231360285bf8befd47ec1f3d0b73010010918855842f0217850cbc8fee4314a829015fc0c3e09cc217c40be605f05baca227c1eac8a1e1bb0819b50cdc376303da2136009d4860544c7019080c9c1efd03e4adda40b9a376e467b81a201a3e1d9b4457016850b468b1e02da016c1119e0486425501090125c88b6599f0694824621a4c1a5e0d3603552e13832ea2ebc0cea05a34332a22b893ec19756da24b7a091a864c02ed018150b468b76426c0257c22ec11810d108689467b819f5b564dcb95064352002ac217850cbc8c4e02ee0d465298832be543ea15a40aca0a1e072fa1cc10e6286e0037101b900e68072c039c038dc169e8afe11ed2cd750af40af60b83817c10c3c2dcf4311819b518eca2420ab0b6fd427882dfc0eea23f607f722bf8113e05d01b9121439b90cdc805ad41ed20802b70e437e237fd271486e006e7813600c480dbf038001c140e2609df02ca2141915ec08b70825048c4276a13b1279e097e026c026bc0f92b2f2052f03df90a882fe704f7224b90d4690c95fa305585b7c2287816fe07756def0b7f1ead35821b7404ffc09d884ce05bf88fd80f68b6d102e8019752e7e8665467b818849acc19750cbc86fc437001cd016fe23f607f722bf86d9805944336a15e815ec066e1b5e01ed16da206654310818a51b3e9fa52dcd048c436ea49f50d04045924d10afe02ca24e290af40af603260188d6e7c17850df88dfe437001b980e42073202f8218f12864100527fe9348437e213600c4806e009f2236fc0e280719020922cbc116e05a342db2b0b835c81af083ecd9556d2eda720e6807320336a31d92864123150c626bc125d102a4304830380d90900665e908fe02e80ab150d2aa49534db040042462118808c604041b010d81c0eea85c21a900a0c86cd40bbf42e682ebc6a3285584627017700ad00565050f05ce82988287d59278caf91cbe87304398a1b800dc406e4038f037580df00e3705a7a2bf847b4a57245b7a95b00b5804560951055842f021b0d0d88867d067f01a680d4606900487a2adc14bc0531075fa1d794b2c8a1e03ae2227c13dc85f4098b33510200215610bc0b32b171121dd50808336e455b814c414bc05c503af23afd4b2c8a1e03ae231592164889f03682bf090cfa05f6034d04c58200212316bf28462023181da96c0436051b168d8b8665607755a90360885bfb60a8200a15610bc2b60b45bf81dd50af028321a8928f204ae491b657f905ce82988050e02c101604657c841242f82397d0e608996031e01b800dc409d746fb03938137c85fa51c322cd92b64d81c0eeaa3c80b8c0ed7829a81825b01c17142a181dd6181c5f42086035fe03baa1708f9f414d416fe04894b79a4fb068fcd7c57dfc1c410e2686e006e7836fc0e420dff299908fe6b9b17184388259b16d0412b055f412310cbab5e504972174d197c0a8f667b0400424621238151c044e16df22af9117c84fc6a0535da6bad1f570c5305d209aca5a150ca05bb60918892e59a00b9152fc286502d4b05fd09a905532fb7052e149f05a86b8731430ab1048c432ea8fd85c22121605dfaa6dd2e42766e6b70945e46dfa1b800e2035b902e00a0c80fe498f61fdd0b7f6b6f05c06b5b0535081521824181c06c84bf0a9f7019fc2d6d434aaa7a9ad2a367d19ee0cf606c7040a8242c17166b133571455b815646aea23f619dc0d6615064352017f9053102998358c6a4d0fee43f9263d90e20871343700373c1b7e072106ff853300f688629432ea1885a40c15616afa0f5647f721fc9143c18f6438821c4d0dc00dcf06dfaf2482ac2a0c86a403519543ea28781e9c8b4e0f4d102a4364233f8677059a26acc902a46c721b2119ee0cfe036101a545b0a853505bfaa7a9aa281fc947ec225f4246219750e20871343700373c1b7e072106ff853300f68b54b0276a13b15df424a407bf214c454bab539465f0b37059fa24ba0ab0856902b08287855fead166a7305585a90a15a00ad2056102870287847ec2cc1568b0d4e46a48d49a0918b52d049721a4d0d2a8cf7067f01a200cfc12160ecdab32c2304197508b20551093e8b3cc0cca85d859ef0f5f4b8c0f5e838921b980e64cafe5064d4660e208712437001b980e680732083532bf8200a17855fe414c41a89213b115eca1ce080285e157f90531009da84ec52b92160410bc4ab60c0c06151a80a12d40a6a0b7f2de716650919336a21790775025a2fbf997d90d78246219750a78053d029f029f81d1c0761077f01e000f9407d203ea01f540b4c34ad1a742181869d48615695707cd45bf34899a6e81f3516fc34894607818282a1c86ca434101a05a50416f9a5741561161c34bf42b4815840a1c0a1e07aba1e89096a34aa055f229781efeb4ab4200a170825a80c970a2f04dbc196ea38f072fa1b800a62070c03db297285a28275e695685c2096a0517866080f7f452f012d0157c86b0433e81a8c5fe42ffc0276a1e8912fc13d20c18d2260ab08a76134f0faf86afa1ac10d648cf7033e81a000d4606d2062b25f6483e412d449426ab6096ad27269341232177e97b46931074903b3092e9a458a05c0918b492448f281992508460832ea174d197c048c42eca1248095a4a320ba016ed0c53048c5a1b215700aba0ab71a3e21259a3f419750ba686654aca06be99c08cd405dfc10010918b47242310118c18ac86d1467f01a400878243a688e102719ae0d19868d6112d1a1c0bbf824621975092806621a2f0c568246219752e2e8490024a019800cc4345846cfa1b4919ee0680036001b14838417810c5490191a2602efd0d8486c4467b833f81b1c06b80ba08bd68a98a33dc1ade06be129a05d382462197566b8112d081382efd687ab42b462b229f8b8b412310cbab438424a019899dbc40d0530ab87e0918865d59be017240918865d5a0c214f40a7c074503b0b42582f02315920a686d142fb033f9076c143009680abe46afa1ac519ee0cfe067b01a400d7023f70244acdd824441431a0b41710a11410010918865d59e12cf59088a088e020182038123e33e819ff8cf500c548d9f4369233dc0d0006da0362819950ce804b4177f05e0432ea32f80ba033f60315217f817acb3dd1b1f05e046cfa1b410da28cf7033e833f81b1c06b5035c02f590c00058845cf0aef82f0219750bc433d719dc8197567b8062a4339819951b6c867d2a1f06d0433e835f80ba68576678305742d8733ce425ab3d282f02cde032ec31590da28cfe0348336e99e3031591b3e86d2467b81a002c8617422155065d425904be90ce658c20b50ceee1b3e86d1467b833f80d6c06b866cb065d59d8a32f99db419c032ec81a462b412d448ec865d43380cd1c62b412310cba8c5646cfa1b410da286d24369a33dc0cfa0cfe034001a080d260d8e036d01b780d780d7e034801b141a2e066559c90ce50096a0bbf42e9a247cba141231123c174e672084b566dd33834200212310bc084450447016690ae80bd6461f8cc21156c05de19df10d70ba10bbf8362a1a001a2ccc220cda854d5c8d050c0813812d42cc85bce0ce605fe2b95285c080105e0432ea18d40c6ca1ca11ac103a27fe93ef0b29040042462118808c6243e08008415020a04f3832f21cd5584415f82c44543820541fba0d4a06c1036705e080a00188a0c2a1652206a928627a885da03240b6f82ac219790ce4066d42a6831d80b9a19c6219a1a4209188493198421a211a2e8cf7034101b000da68fc61b3e86d2467b81a000d8006b20b188abe82462b7c8497419f4687c18a52ba62afa6658860d09b1239fc0f380eb606c721b212fc28cf7067f0357c0d2a0db7029aad8b8813814d4b79c33dc1a7e06a4036b01b6818ac86d04368a19f419fc069a035181b540db03311465f033782f40065144ef0323909ec905342f1020bc262c12310bc0865d4332ab5c90ce804a50328abf7831cc100109188445022308be82462197514fc076165ed0d5f4359a33dc0d0406c62c21104f0d270dbf0389010490b0016564d283cba0a688f6e4d4a2efe0b485eaa080290630bc3048c455f215140a8c092e490f095e832ea2a7c65c68abe42ec2f50821705ba854f943c854f811d84af412d40b4c12524acb043032910531052f01ee50f86863e08da28e30d7941f340fd4befe21888533143821b29213648960ab8053303cc03cb81e7c0eee03ce01e690b4a2fbf42d2818381e5c0f3e077701e716be4c32c32e415610bc2856902b3032dd0cb8864a264d0c970a55040042f0215b00adc05ea03a503e5c1f7c07e30203010200bc80bce02e00c9a80b4c30c4194403f390a6a329d05dfa590c5b7210195adb065d436121b0d0d8886c54363233dc0cfa0cfe034001a080dac06da034681a400db006d203598c21c4b1291ed0c55327b1940a14b40a66053103cc292507b7c1561618a0798453b0bfc84790c84e0ab0856802b4815840acc283217f90531064de247642ac2c1c5936c15610a6607984a660287961ac156116fe0fce42d30c9250a5a055a0242814cc0a620a5e02408a0c85fe414c411e401e611ede87c158bb0533023688a1e02b48b458630c2da16355170742bd04e210b6a95ca099c06e04d2f0558591f21544153e07ad43e0a29b85fe431a949e7821dc3cc41005091a855859058a0c85fe414c411e40c6a510ee079858bb053300f5ab21342b4815840aca0a1e168b01e915a3a0abe42a203dbd0c7c255e12be8604d09408e5f4398211c40dc006e2070781c280a3c8a3e42892139809920c974b052ffc124a013b50f488f6f44bf015102164b4220ab08566056702b3c0ac00564053b014e414dc079847b7a1f0510ee047602ee8c6a9115c045903d6a1f7115fc31f3055f217358f54357d0d648cf7034001aa80d9a06d20314ac6f4311412350cba865e433801510637287a4467b8b9640d5406da036f03ed90cca867218de833bd0c8413770250218a50da086d1433e833f80d78069002cd21219112c08cf0254237bd0df086e0037101cd00e604dc20cbc87214391a1b800dc80e5f039b1370832ea30f80ce631b1149f0d1f034e0367c090c8629428a830f809c284ce0507a3839294886e4032503958302cb3d0ecdca0c8298823c818c30766d0d108d16468ba33dc0d000682069781b340dac06da036f01ac80da61d34055f215610cba85cd02ee819c012bc8665423b01f050c8c0c970677a30f80c4214900f5b040142f0a11640f5a87dc457f016510af40af602f825c1c082484dd0312052f90dc04f920ab089bf053b066a8183caff20a62036591b2e94cc067b833f80f5a8d2f034501ac462c0100542a8811643b36848039910558425088e180f828a5e054f02af90a8a0a8e07b7a80903d2423f8096805c01865014300ab085a818a0a14b40a660531029a829780f308f6f47e721f054b2c8a1e02872fee986701e610918865d588904015125c8cf7034a234b90d180d1f03560357c1aee06be0361036581b3e0daf033e81a08177e8c1e468f01b040dba311702360243d11deb11c055f219c00a9285d3444f859a832ea33b80a460665466f2c79832ea7bd4157c85460da6066582462c408177e84a602e901975620e8cf706af82af919dc819a0cba86da093227dfc19dc9faa091886c24361a1b110d8c8cf7033e833f80d04068e069f81b680d3406a3036a81a401b2e06d803598307961a830eb0251890f832ea23bd147e30cf07b7a131461be0abe42a4019950c7206440ca70558454f0148c0f5a89de163ca14382fa4063203d22811c9ffc156114de053607b7a1f050a8a8f9210ee1f43145d048c863b2d958246212a4091c050c02d430c4843ba40d82ac2197560f886c24361a1b110d8a86c6467b819f419fc06800341034bc1a6c06aa036b01b680d1a06d503480365c0db006d203598c1fc481a887703cc23079193c30870332a48780aa60abe584ca29bc0a6c0f6f43e0a11d80c889b6a6120847603e0ac2510a269e1a0cba8639163ca19cc314c243d12bc846c422c8144c0a2804d402920a03c3e0c1975197c14f5163ca323908ec0a9f183e890f8299814d460f4500423641231177e85cd025701760095a095703ee22bf860e08533043ba4058246a15610bc2865d43cc2c0e519ee068803460347c1abe0d9606cf836bc183c8535055f2243d0a8606700467811b10cca88be428b015100a2a051406db2225858f287a4536ca18a50cfa0642050f030f81aac052442670c0f413ac84ec44c781320159c2dcf4370037bc0950ac920df8938a437001ca4302c1a4c6022a985090f21c451f6c866e037102d380af00e2f038e839786050852d029a895c87e741785549a86b04358a1ac90cfa0cfe034001a340d200d97068b0243d183c88be4467811b1193c089602d92144c167c8bef0c8329855a11300742b5051610de68dee43700373c1cbe0e6e5f9505e14c00865e82ac22c380c1c26a743cc229d8096a2ff117fc2fef97f901704298812d45df505080284814280f5a87a449ffa1704a1d414317f542e397f442df95e7415610ad0056902b0ac358218017056cf460a8b41c19750d268d2e467b81a081abe06dd0a1e21540332c17d44f7410050e42872543700373c1bbe0dce048ba245911bc54420cba85532b270f7e43e4a15109fec10051b7e071e08f804129257065e8200a377d0de286e00373036fc0e244cfe18ac96c3496e8d9f847f0b88916ee0b7e05bf816f45d4289bf02f0a1979584a2e2411fb0bea05f3e85ed02f70185819ae066c03a901dc05bda3f5e0ab087f143fb23ffd0fda8a76030a863d926ac8f1e0ab0af9117bda1d401dbc0f1703f003d3d1fbc87f351f388c301fac8a1e5f090558474781d900f0207cc07cf21e8d1f3e87d843e72287814ec06150c7b21c410e2686e006e7836fc0e420dff0a2f2efa8200abdc1103e041003a6a95b50e82874c43a72b88015fcb9660ab0af4f03bb03d590f240fcf03f923fb90fdc8a1e05a7015e015fc2f60481c29a58b3b4156131ec87104389a1b801b9e0dbf0390837fc28bc2efa4296829bc0a6c0f7e571c07c982a3066582ac229d85e888f0e43c2a1e21169c0578030a82bf8479016460ab0af3803d323edc1dac07e8450f050c828bc06150a62050e977d4bccc5e5c876951f80a1743b6410050bc2857003ed2b7c43eec156128642ee2179101fa51e9c945e0a62050e8143cbbea0e420dff5df514c411e4050e831ec07a5424621561143c2ef60869824b95df4945e0e71831590da086d3433e81a080d0c0d1716dd21181095408960228a6e70e3f41975243c06654339830fc9db415610cbc8666032401768155e0cb7495516708200a178509d8a3dd09db0430090b21214090617180c1c8533009da8cf6467fa1ee50f5c897e067b81a005c542d7a43540353c0a204f7e0ab086150a05a18400f4a87e94390a1c890e468a1e037001b880dc80def0381038781cde0e3e073b01bd40e0207360835090680918848d42ac2197921a6092e4254812810a9805d502298bab15c8c90604333019200bb405850a0522dbd0b5a04a842b1019e1187c0625031521eb90da6845924d3055842a60114c5c8c89ef56d4219200bb404f042b10189433c4b88c1e5e07a0479f81e740e800799075b83bbc0f34879e161281e4d5cb4901c4390a1c890e468725437001b880dc80dcf0388039bc0e340e3e037a81cd81b9c2e24079b215e047ec0f37457f02d380b2484300246212355cd604a0425482ed8125c8693467b81a140d100d9f16dd218a9115c8fce0802855842a60b9190c9005da05bb2315910ac06d04369a10490cfa0682020981a181a2e569247ecb90e0ab0a57751eba2b3c0ac00564038821c450e2486e0037101b980e420734039d01ce00e642e4642ed2e34971b065e834281a216dd43cdd15fc0558571203cd94aee852d029c829b80f2a8796571504859717c19b518ec954a0bc28648033c219610c464c9a091890d4454f8796d0a8c546e19ec867e467b833f81abe06955b39241a2dcf10345b1117aa1612ae1f91f7074c847f2e12847f2df58246215610a5a0a760537814d8157c87c947bf21514276c24ba5b56b7d20d849513557106c24361a1b110d8a86c6467b819f419fc0680034101a4c0d4806aa035b01b580db4068d035181aa40d5a0690035c0365c0db006d20359aa4a96d98123147eab7aa095ab6ea0c2a95de122ea5050b6105324b1705e1432f230b96e8c12310cbaad72465f031590da086d24369a4c3d0cfa0680034101a180d8a0d1712512dba8344234591a2e8cf7034001a080db406c50369a5038617818612b8c10050bc28dbf039081ca4082485f0481c0160c136c18161a1c8d0f467b819f40d840d9f06db25038200222f908c08421116d2db508010d9f4369233dc0d005c6a117ca818117f1033467b81b68173c2dac436921a00b8dc5e383154484c173e12162efd0558432f227bd13ee8ad64278230dc991c40d090f41c4924a0b6760c0c773e2fa8245e0918892e454f82af90a8c4c660cfc06c85b0d063c26ab09de5383040142f0a16590b2a8af602bd02bfc0b0041720cbaaa4d15318665867b036382188b5ee16fe102a460701824177e86c84ae5233f80d2aa99a16fca9ee244a95960cba8cf6433f233dc19fc0d9f06dbabcf83c0a11596b68174d177e8d7e433e86c38af8121e8537029d83cb42dfc0b7a05dd11fb0b4840800848c432eab4e919ee0cf60349834bc0d4806b9036b01b680dbc092e4332a18840c528cef436821b452630867d067f01a8c0d78069005970b4fd0954045a0207211405092059a441b0106813dc8ab7090d05e044af2140d08ec06010c8d040042f0219751aee0d9f098ca18a518ac92e703108437d2544866542f9836d91b6e859a433e833f808a00698033f0103908ea045a12bd055102a904a882be049920cba8d5f4359233dc0d0006da036912df832ea32f9688413252c141231504aaa7521a72d0347df03f390fb2a83211e4051780ba00fb64b8c07dc86cb0367c183c315a0918a3f6166e024b909522cf1422c815440cba85dd03380b3cc3cb69d9b42408549034444859090a54860f6887ae43d80a0c8479014c40b9d051780802848d42e6817401ebc857812b9259fd0b040e5f420921b804ad852a60d268694434aa33dc0cfa0cfe03440367c0d9c067e090b0766d08c0accb03d0a82b14148188a0800845802072113408980f4f07a721e991eaca85d0f4b048d432f2b2790b940b9707df01fe80f60aa5d429a814c40ff88f775654ab0c554f60fd642e803f790c7c057802e28197127b82d7e558a865d434aa34b919fc0682033f01b74242c06654310a9b782f021975586a85e80316018b40bc605e6065f819840f5287b2527d2b2250d268695467b833f80cfc1216135e156f955c02efd0b9a0baf163c233dc0d100d1f06cb036bc58f20c1e421e067b94d7824a8512d05350ca70cf603520485850ca855a055b814d40a620a5e07ff21ef51f1eac64060f2365d0d988cfe034001a280d22a25a0800848c4246a197933dc8b9f0497212a408b20957064b8a0690d12868a433e833f80d3406a3034801ae0121c88cf046b816a4081c84c502c4a10a00a068c3e04f722258587886e006f78397c217006594250231dcbdfc12350de616704250231dc2170a5780cb32bcc161301e91618cb05c32ec434c18ac8d9f4368a1b4d19ee0cfe0341033d80d200d17555f2c24120d17178200217810cba856c056f010180bc80bce03d6aaf39161c2c11160021a4d1a5c8cf703410367c0dbaaf3e0cba8cbe02e803ed918ac86d34987a1a082c868459068b814d40b8008bf47e7210c055481f7257ac0bbf42e682ebc57320fce55eba14c414bc0f6f43e0aafb119ee121e51d701284335414c40a1d092351c3412310d100699035101af40d7c0d9f036a08039098a101906378af71094a17d2427f08be8246224b90ba6a6bc42410b56881a29b8832ea1b090d8a8cf7034001b680da429f20ccb07d9421e289782002178155fe8406020401790179c07ad43d22af0508786b0a0cba87d955d321b090d8686c44362a1b1919ee067d067f01a000d0406da03518365c0da406b3060f214d425be8a8f055f218a50aa204fd0fd4100585dfa1734175e2b1c15cc83f39183c8d96467b8a614475c07dc542e8fb6832ea14d456fe843015c0219b80ba00cde1526a3ed90d6286b2467f01a000fb886d8036901700309c86534314a1c410c840c3e0370167095acab7c824627d0c480a24ba0918865d55afa33dc0db42985090f219950fb88fb642508128c094a055202e006139157c87104358a1ac90dc00cfe034001a401a2c090f445f211d0115c83b20cba8d5f055f233b80ccaa3941b6d048c432ea15640a880a8e07b7a24b9243c84a9022c8255c0bb02405467b81f710cca8430034401a301a3e0d9f06d782bf81b6c88be4487a19f4112c04f2044f8233c08d886a50314a3ed90b540500461f02d380ca684ce03210aca90994057904eba4fbc2c9c12350bc293e44370037bc217004a0437a21bd50dc406e4039501c8c0c0a17c20cba8693434a234b919ee067d03410357c1b2c0d9f06d7836b80dba0c1e429a8ac1896fc1884314c10051b7e06e92a2907380338866d832ea32f8151e0cde055f2194d153c323a0bc0865d553d8ab310d268694434aa34b919ee067d067f01a080d0a0688035101ab01abe06be03610367c1a1e0d560367019f80d9006dd05dfa40a8242c29b7445fa9af02b620bf7033a85c742730a46a4951018890be205f40337013f853820f5643d2a3d390f4c85c50f8097d7952ea1568156e0535029882978557a048c432eaaae0177eaa660332a49f5095aa23e0cdc2aa307ab21e95555c86c2436221b1519ee0cfe0340033d80d200d16090b2896824622efd0ba405d0049721e993d3685c5021803d3947905c620918aa8205dfa17480ba00baf049727a6d475c0430090b233d919ee0d9f0314a8290187c139842f88aa1c0fdc87f243e4a3fb92e308710437009538b384aa1455081ee64230863e0b83a345824621b0941400cf70497233d8242c478e54caa14620548d8e4bf0a33dc1abea9360d268695467b833f80d440d5f03610367c0d900abe4fbe018a5414804fd0bec93989527048c8a87242711fbc123120548c0e030489f704d425f860918865d5432a485919ec867e467b833f81abe06c2034a836dc177eaa4d0332a1761447c12310cba85d22d1f040042ac21781081a04b8025c812e812ec0e7e078f01014101e05e505e78a71c53e8aa321515214200a1c2a1e43bd2154408b214020ab0852d029b029bc0efa8ef74a7721514a804197554388cbe02860a7dc0918a9c6060f2a879091c14f50a7714f682462a15c497419750ccaa9f714e30a2390a180c1e4218032780c52848d42ac21975187c0673033b018840a4a0abe4787a1de90efa855504d7096a8279ea73e437e2144c0dc007050be0a283d09e2045c0874054982a90501829a830790878a15a538a29c253e105090310862a832ea1e115390a9d60332a19b85382077854ee01e4547d405c2096a0517853b2a494031903bdd0a620546145f048c429a8a6f032a41e4547d405c2283b065d4339818844b12077a43c8a8fa80b8412d40a2f0143047ec14ee09e8877d8286062a830329c4821e288e82840c5694e00a61108788ff20a1449aa09188535032a2a6e8191ca85829dd065d43398c4f8b2197429445214b40ab8055a055b814cc0a6a0531052f04a94177e85cd05d78a6050c0c062a46cfa1b450da68cf7067f01a0819ec0693034801ae01a2e2982118608eb853140f2f077783cfc0f3c079903d021e550f2c879a480e218f8192e07214955250994c20a6190c2a07d9512d0fce512d05d025f70791430a8784942aa89b94bd21e300fc2a5621cbea38c4370036fca2f4a5781e5e0eef079f81e641d6e074003cc01e740f40879543cb21005091aa89b03cd2325c0b84238f0842895780c7c23c80b9d032d91cbe86e0038f251f94ada25bc0f06a56252a68e7e03a508fd809189a6d145327a6c497412350cbca939453f815000a82076407cb81f301f5c07d843e023db9513607ce464b817080c7c20b0465b2397d0dc00dbf038601c84494814aa0802848d42ac2a47508220464023281198119c049d076701dd00eec8760475f2a26c0ed285c2064b895f40b728a57452b21c7909b40abf0370084692a7c10010918855842f02a2e5161c28fb456b817a81f7c07e4020401790179c0fce43e0a3dbd401c8cf70349834d80d4804d502e0096593034248d0a1d053100a1c238643d6a12842bf6140e0918a3f6147b01e445176a29a0802855842f0a197951c08bde062f0317c0c62066a03e421ef90b8423c751b0a397d152c06e010582a1891b7e04c94b0328dd43f0017091a7c10010ab085e054678a2990b8004b9025d01e280efa8ef74826096590a1c1dea0918a8cc43c528bb94648a2f95064517a0800855842f021438517e84b9025d01794179e20110ef528bb0919048c524a03bdc3d362863125d2897144d81e100fb407ed07eb01fb90f7287c3545321561192e28a7145409671143c20ac0f4b23ae26df23ae3b9f062a46cfa1b450da69a6d067b833f80d040cf603480345d44b4a2642e5c5da2181e060a50ad1ac20fb304004246256c43b3684604d77892e82eb067191fa092e824621430481a23f44f3f050c1206812313e869e7e0d849a5329c3065d434a255bd0cfa0674067703558292c10050b2a859642c114b1820021781097004b907772142c270c15e884542f590c86199650bea86c2fc30daf4a89a84f942fa36390d908cf7067f0347c0d2a960e0a189aba205419520a1869b60ab08f3f453b23c38285843112b2c2bf92bbc2c5d162c841a0427840e8247014311fa41430d56c10010bc0856c02b6858983050303ccd441b610db28cfe034101b100d24a0be08008414020b059a82462367d0da086d14369233dc0cfa0cfe034001a4c0d5406d6035481b540d2006b25047048c49fb24864095a57520b8a51420b4a060e4acb2583177f04ec525204ed8349a1a5519ee0cfe068f819f8244a1226125c8551157d0c6e032288cd8125c8a9f023b05645157c8514090d24a13b3724a12b61041408a3040042462178108140445022302f592d2222fa16fe0400424629f51091c27dc420403dbd0a8a27f005dfa1b090d8886c54363233dc19fc06800341034380d1c0690068b01acc157c926442a9022d811de08be4251090f93f4233dc24c8865d4677019d4157c92a40d65048c432ea347c1abe0abe46770128c0ba4066546db2243d0cfa8eb60bc0865d45eb21b2119fc0db702e908eb0332c12310bc0865d53e083dbc17ac8d8e436425f8519ee0cfe06af81a541b6e092e425701760157c86700ccb040053cf09ed82fc20bbf481521b09080c0408067b89034802c12310cbaa7a413b9824b90d268694467b819f40d100d5f06cf835783b368abe46770155113fe18a609188546090f233dc4d781a6d125d048c432ea21b8086227860497240150d288d2e467b819f40d040d1f06af81b081b5e0d1e06d701b74177ea6df055f233b84ed019964efe854613b301e6026c495ca42ec17e193b982efd0d8486c54363233dc0d000682036681b480d661d34157d048c425701760157c8d5f4358a33dc19fc06d6090f21b60191c06350ca7048c42ac815100a8c2759490f2255c19ee0d1f034c8243d098805144db305584bf082efd205486c24362233dc19fc0d3603480135425dc07ad42aa826b8279e86fc43700383c0e1814614288819080a52951a423a01458487c1001091885e0432ea12e0097204ba04bb01cf41cfc075803c481e38101e05e505e783bb90f228ef74306014c80f088b7f136089bd0177e86c24361a1b1919ee067d034101a4c0d4806da036f01aa40d66092e537c215640a8c0665538889c1ca8d415610cba86420339814040ef4855504d704f3d20a851860ab08c9f0677a17000c420f0f43bd22bf80aaa09ae09e7a1bf1271486e003271461832ea2af9145e85534dc1048c432ea9b64125c8693434a234b919ee067d03410347c0d500d5f06d7834780dba26df055f228bd19dc06350ccb065d42a30199511de06741363890f824621975095c095702ec09b180cca921e46db233dc0cfa0d1f06af836bc1b5c090f455f232380a2c194e0a8c0635055f228bd20ac1ac20918848e409d044e0be924318230412310d1006c2340b048c46c721b2119ee0cfe03440357c0d2a1d9b455f212b049747d0d20cc10010918844503a9811812d2240aa1f9c860c0fb3048c42e8017442b9485d8125d05a64d3b1225497504b44c6904b509f5a95952bc2357e0dc294650dcb0705141f1038482d145e82f0a98c40f9a85a51337a133809b204da04d703d5d0a122676025a098d04b768faf437e237f90dc006e6039081cc80be085f112d0233dc1abe13eb4298899c83db410050bc28734495987368835018f4192e19660ab085e1432f213b10df886fd437f21b800dc406e4070781c300e42073403850387c4c8804b50286099494ca6906a12eaa1924192c066d42f8295912ee498d07d7c1ed916fc043c029884fad1abe86b14359233dc19fc0680067b01a401a2c903e0ab084b102b10143016fc043c131a03ebd4c6607b64288814c40a5293eb423a04794358c97612e5c325c0c7c838a0ab08b0e025a098310ac4050c02d3096ed0df88dfe437001b981c1e070c039081cd00e6425ca130e297354bb097320f6c85110298814a527d6847406afa1ac519ee0cfe067b01a40242c048845bf897c07d7c16984b7686fc437ea1bf91bfc86e0037101b900dcc070c039081cd00e140e1f0399014304b9425ea03db214c427d68d5f467b836384be00faf481525cb8835017142150065c49b7a31d92a7415610bc2865e52e6a97601f5e906a12cb297550cac0649064b019b50be08a970265014750a502b5a0a6a102a486393eb82ac2197941c48c770336a2ab815ac8a360a5525cb124a0faf829a966482f0a133809b409ae02f823d5d0be225a0467b8357c1b3e13eb429a8315941484e6209da93cf02762967012fc0f57426c813680f6c85090830014c427d687a24358219f40d4613d2080285e14379a1bd50dc006e4037e01b8c0e46239209db05e046c7041f0209a2f5a0bc284ed4276246d1099404da20b725360a2f046d1471806fc49b7a1b800c920c9612b2250c833b0665832ea59092c3c14d432a414d432ac19752c22903351d1964b8c42848c8296211f420941b88370c11f4136e14b20e18870d437001b881cbe955625521be247908f5e0ab08a77288705980229859d91e405948b4c0fdf82432233c254411c428f42dfc757c2bd808e0059442d9216c118ec05b34681053349ab05e1432f21c840e6805f0463f066d8379a1bd51bdc86e003720373c1cbe072307372553839101cd420386062186e95221d5e863e0e8707090a3d05e1432f21c840e6805f04326866d832f241a8263a19b60cb48cb6483525d1480e41c090e0686e0037115af8200217814a6e84b8025c84338271c9441299c37392880606a475e40c6204e252a429984fad1abe86b1467b833f819ec92ea21e40bbf462b212311b3e86d3467b81a080d260d171269892e928b816c908e20472025028fb10824885747c5040142f0a15e815ec05f04209216189ef41231092004910299a502839081cd0203841fa0ab0865a465b219e8a88c1bc10dc41c763efe18aa0cba90f205dfa17482e84a357467b819d4819417810cba85e802f48315c0c58062d03170198c0cc8075503b881dcc1e3e07d603f281fe80ffa05e302f3032fc0cc224aa49290937811fc23f4086a048c82462123849b2053349a505d50b65112d02ee854752dcc40662b8c315a2cf0577a095a766e0800848c51fd092c919ee0cf60366892e919fc06ae035881b100da20abe45dfa18a912ae0622424421a450d000d3e0272a54e8272410010d20069e0244a122109ca84e4420c951782462347c0d8446fa0982103a0cb88cb7432404b0c9d64928079f45c603fac12310cfc8cfe034a91b78200a42302f0c12b45dfc5bd0200423f84892852d029a829780a620ffe47c7a1ef548ce241a49250cfe414305c20c0d183992362325c4916a48d123c07ec830a81708c1d4156148f007ec430a817083034238f0c1ca15a4143c180943d4a397d2e2c1019037001fc130988b4e0feb19ee523a844b45dfc123112ae04ad0ecda1a2919fc0690035c05cec4874123147e85c7e091899b8125d0bb70cf1055845bb82df8090a07ec430a850e829881432031f0325c28bc0cb651c3260e51cbe8730454b011c4143c06e0037101ea50e141716051f218a909cc04ca061f13e482462156147ec145b07ff229d848368b7705bf01fb10c2a143a0a62050c828bc14cc03d9290d021a8845908711d9b890b210c409000cf6433e219f919ee067d067f01a201abe0d370352835580d2a06a00812a56440aa20459026a82af9117c8500427904ee920ca40d490b41231481a092e4349a1a5519ee0cfe03440347c0cfc04604f7d9d9b824629014177e95c84362a12a80d000d163b37048c44ab812b4f37c1b090d888cf7067f01ad80d70057e162d23f1177f048c425702558ae4441bc20041231091c04a146630c3e0b4506260b471f570c550eb7430a87768757a18543a048e28246c15e03f8c15610f228a761ddd055843fe229d83cec2af90aa0499211ee05820e9c216510af45c1e0990098f2115060d09c512d40a62077791eb42d38c3a41005091a971802ca253fc0af40af6025025c1c08248bb6047b874e118ec8d024772197a0bc2865e462f0317c65b417850cbc8c5e062f81fd915fc74e20802848d423202338b6cc1c410e2486e0037301cd00e64106a065ba19710c904caa20cc7d5e0b804c2e1a3c23be0918865d51d182efd2c228cee0253040a9218e2afa0cba86c2436221b1519ee0cfe0340036380db006d20815019510ce618aa0a6a05330f41067d0360963182762136809b24ab626f815620a6605310f2b0e5f4bdc8732837981c30a8fc18f00af416c60ab085e1464b852c046f60cb6465ba18f00ad205f0426d04ec8200a12350ab085e1472fa1cc10dc006e203798383c0e18070a0250211f029a08a56426c813680a22841242f8218f8305c847204cb8159451f412350ab085e1432f2317818be063103ab01dd045321f220cba8665436d236dd19ee0cfe06cf81b20876410050bc2857002b881f880f848c9705b7a1c79359a38fa196c8e5f437001cd020d459c20bc2863c0b83817c10b02145342ca2373c16ae0e3f16df046902a281461090c8521157d065d5032a14b40ab405350299829780a6221084330819c8197c231c45bf010f0463c8c0f03051aad8d618629906c05d545dfc8ae146182314518803cfc1e5e07a042e1230983e701fb40fdc85c14613061507ff81f600b808c261fac87fc430a879d82ac28be80f0a07da07eb81fb90f8687b943cd2325c28168721431f01b8045d8502a0ab0a2ea03cf01e641dde079543cb21e8120388c970390a82a90dc0063e033d0397c32d412350ab085e1432f218540c22061403c903f3c0ffc0776075781f251efc85f04390a1c890e468725437001b880dc80dcf038481c400e38070d037a81cd81b9c04a04336a51780aac047c063f82a5c4578052c42e881fc90af005d405afa16d43082164a080289ce026c885ec51f41005091a865e5154229fc0a800541074781d900f0207cc03e721f611e5e8f6e505e07c08246a15610bc2865e51492317818be0631033501d580ee807ed47ffa1f210b840cb6472fa1b800de6070c02502155897bc12350cbca13a45bb812140ba2227f42e502e5c1fac87fc47bba1f191fbc8578031f0325c16be93dc196d05e1432f288080f240fcf03ff01dd81d5e07ee43d021f251efc87f242bc0899518fe06400336a1cd10e6c86e0037201c400dc607230a2f14599113051784488225e437001c402e303fba0802848d42ac217850cbc86f3038601c840e6804a04336a155808f80a9702962136809b205f04209218640994047202fd228f90e5086e60e17055842f0a19790c9c222e437001c840e6805f04336a186409940a9702fd239391c9e86e2037201bf40e7211b442b4a1788200a1c400e38059442c1016d4082484720b63048d42ac217850cbc8dbf4370a1b8d1b9c86e0037101b901b9e071c039301c340dea07360392812810cda8556023e017500b64a2094327017c10c3204ca0bf505e1452b214b1146e04da02f8218642fd487440bc2a1fb42f701d480ee0078c3023048d42ac217850cbca1dc10df81fa10e98076903e1a1ee50f34863e064b85310196c8e5f439821b800dc406f3038601cd00e7004a04835019b529a08a97026d085e02f8410050ab085e144bb812f0097c0eef43be21df90c7c0c9741e704014246a17850ae00571074b03b3c0f7087c2431f0325c196c8e5f437001bcc0e3c04a0423e05ba8200a123525a8217550db21190119c0ebe4fbc0ed690bba325c42f484014246a15610bc2865e4a6205ce80af0218d4447811281cfc074043a1a18f8196c8e5f439821b800dc40729039a038bc0e70106a0336a2a5c0ba821780338a16750be08c3702c6813680c0a8741461f20ac8200a12350cbc945e03caa18f8196c8e5f437001bcc0e1807340250219b529a085d4042b816c908e4104a1e6c874d28bd0619263b079643a2145e908ea1785192e216145eb8160427581dde02ca215e00f748f3643a683b582610863e026d011f0196c92aa41d104014246a15610bc2865e4627017702988173a0eef017c10c78057a065b216510b2c8e5f439821cc515fc06e0037101b900e6806ed072701ce01c6e106a0336a2d3d0ba806190338a16c90bf48a970232020f8239c10010bc0a10f421808499097204ba03c501e300bca0bcf03c8a3bb90efa878442e10325c26de13cf1009077a832ea8280242c8bbf4cb98cf682f0a17b40bdc0752415707c543e1084583e2417850c7a5c8e0f748f764eef17188200a178512ee04bc03bf24f484ebc12310cbaa0d805dfa12940cea1b6808c1040142ac2178541e08977025e012f80f020f1703c681e401dde879243be21df90c7c05c1064b883bc0f0a86151058283880aca13aa41988b7e021e20db835c0b178246a1bcc0df204b00941048d42ac21bcc0e1804a042ab052c837e237f90dc006e6039a01cc820d4196609188b9f106a95b0820028281101e694e0bc08688468b233dc0d0006c509322178c0bcc67720802848d432f2826514fe054002a083a3c0ec807cc03e721f611e5e8f6e43e0218540b840c97031f032d941608e5f426481b801b7e070c02092136429541475279432da09d493400a5517160c5307703023079e03ce81e640f2a87a0431f151182f0218a517ee315a0cfc485a0d8486c5467b81a0019ec0d16090b15b18200a12350ab085e15037a315c0eaa077303f281fe80ffa07ec47ff23cf90f7a8f8f42e101854192e12d409b7851782368856902b28604d1cbe8730437001b880de6070c039081c28094094d0426c8136809cc041242f8218f4a554812040d6130f10200629824621215034454c86cfc7d4093247d3c24645e3c332c1001091885e04ff8a25bc097004b9025d039f80eb40eff03c101e280f18078e078f0203c0bca0bcf1027221dc09c29f4d0d3d0eee5011880f8261e0629502024c3836141bf10dfa86e003710383c0e14051231a10bbf4bc79f7f82ac22ddc16fc0b7f03c221e4514ec06150a62050c83bbc145e1012a10050bc28c3e0787a2bf80b288af602bd010490be0970704db14a88987200e850f183982ac219c840188b7705bf02dfc0f088791453b0185427b614c40a1d051782998077a42a9018840a0286a4467b836581b3e7fce0918865d4ffa07fe8177e84a50677019d4157c8d5f4359233dc0d000d0e0352034580a0208b6117d06c5436321a000d0406d203599ff28253048c860f062a8fb4065d8fc807facfc7421dc3ece90c4484e1f758246217810cba8c570316018b40c5c075503b983c7c0fac07e503fd01ff40bc607ec4fca83ff90b8a1fa6443b87ef119ee0cf60fa707d550d128d17433e81a080d5206d3062b21818094c048c42ac21fd515fc04a302e8814600fe087bd42bc02d380a72777e0800848c43440347c0d32069c03540357c08c09d9b444b81138094404a4028c01219157c84c6021205748270c1138151c13da3f463cfa19ee0cf6242d05584fc801fb13f2a0ffe430a829d80b8a14500a2f077780fea971802e887f085bf87d0d0ca692164a9c0daf85bf010f0fa1c7de9242c8cf6433f248c419ee0cfe06af836dc0ba25a160cba86654637015400a2014620cba8bbf42e911f285bf840a8b08c12313ea27dd60c7c05780b9d05b18fa707d550d108d16468ba33dc0d000682035901b4c0918865d42531f4b8fa48abe824621975206a1f4e0faaa1a211a2c8d17467b81a000d0406b20369818a9094c11f424c9065d433a85d98246211813e9004a2090d0cf6467b81a20ad847d04246433f80d1456c2157c9264433b06298200211813b3688970212040e824624999094a10d00d2105332b571f161d6d0400424627c550d8486c44362a33dc19fc0680067b01a4c1b1c0690068b024b9218805a60ecda1181095408af020721134105c1f16079ba3cd9169c0486452f014c40f2c879542bc02bf8192e063e02c8a4d5865b44b50a2f412313bde1eba049721a4d0d288d2e467b819f40d040685034401a880d580d5f035f0367c1a1e0d56036e816983b368460496a1ef7852f014c43dac1001091084894212172f8a2f1ef4846784868b35865d82e6810050bc085e1432ea7af029880629461f02fdc273085f102fa017c12e0e05810f6287b68157c867604ff84a8824ec841302092215ca54410010ab0865d4338019950ba6867303108227c116c879442a4a1090084a0513094e81e590aaa1472426e0544872fc29780a62079643caa7ad10c7c047c0e9c22ed879bc16f42e3a4d66095205cd0f3ba29780a6205a60200a123525a8145e03cb21e55192e063e0b9d032d91cbe86e003798128108e205b242bc010780af40f36420925b9810ae13e4461f06298200212310bc089570256817600bba1d9b434421a250d148d174da1833dc0cfa0cfe0341034d81a7e06a4036681a340d4606900369824390c52846c45fb81889080404190417013540a0089ee09dd048c496a051780b4c1e6c44ab812b40bba1d9b42442479034541231177e85bd0f268796d0a9c0a9f0256015440f2c9d9b43ca2325c1a2e948b4341030f8d40c100109188abe46afa1ac919ee0680067b034583b3684604255022bc38fc103a0800865d42ac819c03c7e86da46dba49f519ee0cfe045781a202632867e32f304004246215610cba86654f02a12a8115e045903ca2787c08c09c7e0207233d90cf88cf7033e8367c1a6e0d5606df05f6c0c529398426a030f80ce605f1094e85c1c29201e5a080086884344a1a291a2c8cf7033e833f80d000cf6069f81a980d0606a3035481ab41afc06d5034801ac8081c89de02e9a12190832044d37f3040042f02766d0d108689467b819f419ec0d2f035c81b780d780d7e04af25f6c0ba6847509cc210390be60b2e0226859a82462182021888d8e46c7a1b210d948cf7033e833f80d040688036701a540d021dd8125d0591438821c490dc006e6039a01cc8b9a416980cba96b50ecda4d6508b20622465f016a098cc12d43a48860d0305818200c1c15fd43f603a5c0f9a07d907eb81e140fd407ce03c201da021888d8e46c7a1b210d9286ca467b819f419fc0680034101a200d180d1f034e01aa00d580d5f035f0367c0da80d1e034c034dc1aac06ce06d7036f80d2a0db706a781a04ecc415610ac6168120d505a6117f04e149100a2e8200215610a661d7f429c829b80f7287c34ec30653d08d20545024322af911dc15ad020721304270c11d8153e0486455f2145011ac10a20a49048c432ea4b503ae6194f4eac247b009580abe42d3019c02d6a174e0918848e024621298eb741318270c2af90802848c432ea2e7c0b9a04a302e9012190cca8c6e0b9d0154011de8510021001460082487b9420f010700c7c16ca0918994f48f6051403a9e1d3244ab01221177c74d60802848c432ea2ebc095c095702ec02af9090c86654322815180f728a1f0236218f82b22041303e1a1049192e08560216032d916ec935a1cbf1d3242a981544a9dc10010cba8abe44af219c008ea04760332a10390c8c143e0677a138521be135a0ab085e0432ea169835d807ec074b81f340fb20fd703c281fa80f9c078403b401e69372285bd05bf81fb933540a760b9d0531028741bef0e55022fd24fa06884344a1a291a2c8d17467b819f419fc06800341033d80d260d2f069f81a900d7206cd036f01af01afc0690035901b4c20429ccb0e650737839c60abe4338019950ba697db09cc22cb80be6166a153e055103e1a1eb9192e70aa0918855842f024879095c05d8055f22a3c0a8c062943d2a13b80f728bf7050f026380c4484ea426705008e63a1568090205dd12bd0400424621975397a048644ab011d4157c840e422699ab820021005119e08ff04170103908400412420f017340bba05b244af218f0153e05510b8381f0d38541eba0800848c42ac21975384c88960e1d871d4204284ad0255022bc08b204ac03d72143838fc040e467b219f10cfc8cf7033e833f80d180d1f06af8367c0d300d3706ab036f81b6e0486455f211b10a8c06654314a5f6c0ce60c3e09db053803e1c10010cba882e0226812190d208cfe035885654b34410010802855842f0a1a4d0d2a8d2e467b833f80d040d1f03540357c1b3e067e036e87159119e082e02072108008b0041243d721078083a050e0275213600be0863c292504004200a15610bc085e1424321090081c8413022601134105e041243d2a215c143c04ea44c7013200f7285f045fb04e610be40629428d21518b31c10010ab08a5e03e1a325c385407ae422c8116020428695467f019f8081c844c03d2a2878dce415610a1c09ae02aa9ad682002100509188558423021a210d12868a468b233dc0cfa0cfe0340033d80d260d3f035301a0c0d4606a90356835f80daa0690035904085095408af022c812b0081c87ae44ef0104c0a1c0412442b813a912fc1bf9455b814c409e607b944c707a5820021975090c8abe446b010680ce00a1f031c04f0c2e9c1231091c04a10ad8a1a210d12868a468b233dc0cfa0cfe0340033d80d08068e069b01ad80dac06de034181a8c0d2006b20dce86ee50bba048c42f021785094604a6093226ef90ab40a5e0bed81f0d27308646064b817c40be80cef4a58017c113dc0621026d057e8d6b41001090c8abe421201540477c12310ab085dd02518129824c89bab055f215380aa4055003d721f0d0a1c6d72080085e042ad029782fb6139842be819180be805f30677a20dc0c4213c7081d04a5091905584298829780f7287c342a502638192e19fa4275226b8d64c12310ab085e04dad22fd8181c0bf703f7229d836d2848e0200a12310bc285cd02528128c0ba21a6d023021fa12864173a0a6206be90d1485f0467b833f80af8063c034701a400b64926644872107014bc0412421008ef8db32345d0d046a06117e84604db0a1b092a706d2e09188bbf425684085212a1a4e135c0c9735ad048c432ea6cf92f1a12310da086d0c117e84604da582efd095a10214ab7a19d4314c1001091886c24362233dc19fc069303481af0834425e2c68b41231091c11bb2b63048c42ac217810bc2865d4d3686be919ee0cf606c7040a817ac87ee42f8829d8335414c40b83817c1363e848e0ad8a34591a2e8680034101b140da60bbf4314a19d49324100120429b1205dfa1b110d8a8cfe034001a401a2c08bf423025ed4d774100509188baf02568487912ae08bf433701fa50d12868a4a29a16100cfa0cfe06e781a340d200e3f04872122116ec8531042b148d824621a200d8408bf423022efd095a04a5204306fc4c01865c8810a12a8115e172f121d0400424621828181e0b7e0d71210240814044503a9997c820021231340810270d6ba102c081804620231824392f8e543a35846ab60802936f02752107408248856029621c310e1a86e003710397c0e6a41fe1cbe8730437001b880e0007032dbb0621116d04004246217810ad8056d02f501f28080c040802c4a35bd0d708cf7067f01a280d8808bf423022efd095a04a5200b1a470d3686a210d8486c3436221b1519ee067d067f01a0019ec06b606c701a340d2006b8068b022fd08c09a8d0d4b23bf8a87410010918892e4cc5012a82b90890e4298820b823641001091884900d312203cbc44100109188bbf4d402124034c4880f32e306d30c53048c432ea69e11dfc04940331054392a60363e0918892e4256822fd0d1086894345233dc0cfa0cfe03471a548349a1a5119ee067d034401b081b3e06c1045fa2efd2f0418a60918848e0d2982efd094a0460434421a250d148cf7033e833f80d1c0693035b19ce824621b090d8886c5467b833f80d00068e03480345808c084a22a070400424621781341684b8025c812e81dfc04050407868750d8486c3436221b1519ee067d067f01a000d1c0693035b01a180d460690035c03458117e84604d13a123808d4540e0918892e4256812a82b90857e055b816250ae604f408a3048c432ea2efd173e124e467b81a20117e84ad049721a512ade867d033a833b81a1e06a5028088b682462197532e284940331041d8a8745cc05dfc17810cba85e802f48198c0cc80771065f819840b5067ba0ab085e1465b2604d18ee063d02b484cf40be084da09d50629422c86228cee21b090d8686c44362a33dc0cfa0cfe0340033d80d9a0d7e0348034580da408bf423025e20cd6c1231177e99bf467b81a380d2606b60ce52129408c086894345219f419fc068d035a81a400d70665e091890254256822fd0d12868a433e833f80d1a0690035c198a824621a20117e84604256812942ade40960d268694434aa33dc0cfa0cfe034401af81b3e06ce033f055002e9c2af90ce0174e0ab08a762865150e46c72363d0d9097e1467b819f419fc068c068f81ad01ade0d1e06b701a541b6e197f0200212313314848e02e88128c24cc890e452f023bd0804084f05778589820021231125c89570244224390a62046c4201010680afc16260918865d45cf92088b49150e860799718457851382074197520548d8e4bf0a4c5519ee067526b304004246219752518950e46c72363d0d9086ca467b819f419fc0682034401af80d840d9f036701a540d0204604ca821238095a08af022c82efd081c85bc0a270174d0c528cbe0c4511350919060b0304018380fd80e9703c201da0b46417850cbc8bde05ef8315c18bc0c5f0318018c40ea8077203ba03c780faa07e403fc862a831ea85a60286012d40918992203f6a54391b1c86c84365233dc19fc068203440347c0d2a068105bf05f8532164a3209189909079fa51791b7e86e0072f832d81ffe8b7f081525f851b1c86c84365233dc19fc068203440347c0d2a0681045fa11812f1057ee0c1a10c447ffa36390d9086ca465b233dc19fc0682039921a200d2a0681037301c482d6a07f143fb22d38c3ac12d40b4c18cd02860634931d28535029983ffd1e7e8cb64c2a145e8246a634d28bc844206dfa5c5c0dc007aa437601c240e380e5f0c68032d81ffe8b7f0bd501fc50af00b5f42d8a2538239c5b5c79fc1fb516fc5c160ab0854a04c7051d828606309161c114a4c0aa36fd0dc00e5f065b03ffd0a685b5e0fda98b8079fa4f351b7e86e0072f832d81ffe85be2e0b05584b6ba14d00a600fff43df232d90e6086e2038505c5c0f54854a046f851e82ac217810a5a0acf0c3983ffd0b4c1891429c014e80f7c8f3f42858183421c416d6486ba59400d268695467b833f80d3806c8098e04e58246212d016fe18824815236390d9097e1467b833f81a3e069502442499812ae24ba30fa0f3f4c3e01fb50a185c160a165d020ab0945e429b01b850dc40dde071f185b857f015e02c8c156114ee0a6e032c229d80f908e5f479fa12d00dc0050b037701c780b4c10f20c2e8616c0fda8b7e0af6058b92daa315a0c1c07ed43fb2100515fc0b6f42dd22ed810ac11fa2056397e192e144a0cbc866c03a881d48c1e42d3815fc16560bc28721039a041a830128732437301c480b2c859542bc935785a70fee832f2335c0cd80751076f85a907efc6068a2f410050ab085e14c170604d20d4867a039a24cf40dc006fc2fc7040142f0a397d2fce1cca0ab085e142b5015a028b086f3437aa1b800dc806fc072f81c8c09da84ec465ba5c7832e41b8d21345fca20d460221fac84430f3b0f3f422187ed832e25c88c04c17850cbc86160617030bc0c30066c0b4c8fdf8bf505e1832f232dd0cb88648063b866d837001cd08354564025a817f346efa1bc927f886e006e781cd00e66106a065ba19200c944b122ae810060bc28dbf46e721b801b9e0e5f039285d1032e432dd0cb8864a2adb06e0037301c841bfc04ed484604ec86c721b2119ee0cfe036101a549804178117ee4a4a0bc085f409e913552e310f9f4b8c0f9e846f011b892e42a38089c13ce0800848c42f02102c08180462023182f59121e92f61b1d044e023021a2919fc069024cd070003829518837a237b90dc40dcf073b039b89c4c1b800dcc0dbf06ff11b48bd6848c86c721b2119ee0cfe036104d651b6e5c76095409560a9708bf8bd1831591b3e86d2467b81a000ba25c6a0cba8cbe09828c568246217810cba86d1436924c3d19fc0680066f01b600d8a065145dfa3239095a0620030085038a980db68896971d86cfa1b4919ee06800362924e820021231112e04a2020721090487412310cba8675025685d98200212312e2e172e436121b0d0d8886c5467b819f419fc0680034981a180d200d16049721181117e84aa0228a20b8487410010918865d4baaa32f80ba40c56436821b45261e867d067f0255c0d1a0690035c02439162e841a08d904004246231591b3e86d1467b833f80d1c121e434801ae0091c04a3058b22439109e23be20c21cda18ee063d2a9306da2c330bfe162d10f22c23065d436d04bb90aa419960b522c5e0e38871d437001b880e6807300835032dd0cb8863c2e0f04ad117f082e081d048c432ea2efd173c0b9f090f233dc0d100d9f045fa5c84315417c118ee4cf6095a06750ab7892e82fc93ae832ea47cc5dfc2e7c0d8a492a09b417c20af0577e18ac840042462367d0da68cf70341033d80d26440a18ac840046cfa5b9919ee0438021990a982f0a53109ac4100118ac8d9f4368a1b4d19ee0cfe0341033d80d700d17058ba2c59117e8460420c01098207410e093f431591b3e86d2467b81a000d8a58420bc0865d45eb257291b1c867525e90c564200212311b3e86d3467b81a0819ec0693068b96c1827809ef861b015f00c7817ea1d7c863e0b6310e20b3a8c568200217811b3e86d1467b833f819ec0d8e034f01ae02c5e04e44b2d02f5909a406020207215d480c4315927da166a08c096b0117f10c446c721b210d948cf7067f01a080d1006950340810010918934209fb21181289c089e217706f3437aa37b90dc006e406e78397c0e460e6e2d1104592bef05e1432f217b80c2c0c2e0617818600ee007d203f083fbc1fae925f45a707f487e704d891b1c934221c9046046c7233dc344424b90ce004ae157d05e043ec8408524442f5a0ab085e1453b955689aca1748b31c156114ee5602141e904e0e6b05e1480e016510cb88cb7431e0180c2f8411b8822c17e4320c58c82c94367d0da28cf7067f033d8b29c19790e68073a271304520825104728b10cee2c630afe05a70592824621ac41afe57c6094c174e21104fae0cba965f0ccb0cfe034a892e8246219750cec0abe4253131986cfa1b4519ee0cfe067b01a780d70592a0d3c04e54ada84e482f02435d25f4869345ff95e38aca066589de21391080085e04261817d82196103a0cba8cbe2c79101c4391a56410dc806f528b1048c432ea19c018ac86d24987a1a000d6406c50ac90abe882c07108869048c89878c568a9b8400824621975177e962442480198027d685d34358219f46bf412310cba9033467b81b682c328cbe03380499118ac84ae20db048c432ea1995243c867506770129820da18aa206806da032ea2efd2c0416050ccb040042f0215b00ada0588486686b8866f04331216819560cba8675033a018a9219419520c1c060d0fdd04ad125d055843d7214343d2c12310cba93594311232f80cec151e0ba705d3467b86be8392a423420942efd173c0b9f090f233dc0d381044427221340820c33dc0d38139219ee0cf624330b4e0b2d04014a2b05601203887214392a1b801b9e0ddf06e710978ad8092e82a8862282002103919ec867c467b819f41a3e0d1e2b5b05e0486d865d8244254345dfc10010bc08d9f4368a1b4d19ee0cfe0341033d80d20069e068b8139509c884b80ad3856ac08008460445fa20bca9cc1231094a11820e68073027910486429108ef82002123108c40463090d040042462111423041144230431590da086d24369a19f40d000682034301ac81a2e0abe423022a3c0a9011460ce02afa19ee1b6a0ba01996095c2efe153e149a0802848d4390a1c8d0e4a86e003720373c1bbe06f506e70245d122c8479023d055c025041005091a85e14a2805548122e8916446f011b8082484782ac10c960be10917448b211e82ad8846d08250693483a0694831e85f08200a123508f2047a0250210490de68dee49d621b801b9e0af727eb04a04379a1bd51bdc86e003720373c1cbe07230737041a80cb8863c063b154982f0a377d0de493fc43700373c0c780c7603908514c2f8410010d100d9f0a27022fd08b208af0a9b0629820025138117e840e422c01888314c267ca9141094207433dc67b410d89dc41889081c86ce433e867c867b81b002ecc19f40d821766080086c24362a33dc0d000d2f068b02579117c84222443095e467b8d2f8a1f040e855f2432067b453402504129855f42efd0b7a131818ad0b7f098d865384ef85058427040e84778486844f0460842f8412867b8693837014618a05101c823d041286d7064589a205e08856069085bf814d4121e8d1f4348233dc19fc0d8e036891ee84872122514bc23be08d228ba0de693ac4370015e80e20071c03900397c9c9c52443e0c3238329c12310cba8cdf031a018d4157c846c29db0a5e29d70956121f0a762745040042462178109720976077f01e24125c8a9f023b0524867b900582ac21554135c04014a1d0325c279e84ea420e8104908fa042a02962283d0e1c86e41c1d0558464b8155808f814b20802855842f0a143809da84ec426c026bc956c15610e42933d4370019e89bfc5298207410050bc28710072f832d9293a8c76031e04cf40be08581026e8165115ec104a091a855842b182ab80aac137709410472147d06f30941149d495513e48268023b8527417850e0a8706437001b880e200722270305e1465b232dd18ec063c083524cf40e6a85f0437101604a33417342d94325c0aaa522e153e04760a4d04124209846c8200a12350bc29472472fa1cc10dc006e2037981c840e3a04a04a3ba1370136e05f04209218f00af404700b65146149f2211c40c7c057a0b6505e1465b232dd18ec063c083524cf40e6a85f043710160409b8072a0c0b06e2037301c340e10517e1c1e070c0288852a8200a110810fe104a18ac90ca0ca513570b29048d48fb055888a523739288051420cbc87330737134b82ac251342f0c1134230436fd1b9c93db4842a1b801b9e067906478397c0e4a4c9e22948dce496a2373c0e4a4072098004c10a93052e02a20abe837e237f9276686e00373018f00e68073220fd05e146dfa1b8d1b9c86e003720373c1cbe07360392841a828160cb749eda1971191e4c9a279a8dce496a2373c0e4a502e0bc2865e4a050502c282286e0039a041a80cda864809b784cd8992417850df80e5f0276a32d909904d62202c17860cbc87214391a1b800dc80e5f039b041a8280019b60a8c2afa0c90196a20584b6e113e13d6153e2afa1bbe86f243700373c0e68073320fd1219117f0710072f839b80b28906a05b70cb78389a373c6ffc42f83684415c815412310cba853d029f0abe8370019200e6819b60bc287210394817c10b0218160a8c28ba08fa2dda0cfa355a25521c760cbc8dbf4371a1b800dc80e5f039b019b520d44df6192e4dbe192e136f02ac214389dbc10050880043e082507304371070a8835065a824282978090204d3085313ad09dfa1210090a20de157c8549446b051982002139509c48423043b040e84d704ec820022a7c14bc4e720bc286fc49b7a1b800c944aae0c0817c208a013d60bc286f3437aa37b90dc006e406e78397c0e460e6e26c9040042ac214b414dc0796454f811d8149e895e421284d482f022f59183c8d8e467b8d9682ca215610bb8063c032e232d90cf405b505d7138889c385e1833c066d831e0b5f837e237fd0dc00dcf039081c4c0be0857a0b290c76072f865c863b065c8390a4cf50dc0067a072f8cb7832f21bcd1bdc86e006e78397c1cdc132a0cb106fc49908dfe82f0a197918bc12c143d9a32d9135e0732480a04ec82f8241a8992c40a821881e8209b0064a02c0813b116de86fc4370071e86cf8629832505f082c085f08961071282f0a19790e208712437001b980e4207340399017c10cda906a06478cb782f0a17c125e693290e43060a06078bd688622427090cc4c3437e448c02ca4423834a419790e428723437001b901cbe0736265b0401465ba42140e6486e606ff013b509d8898f2113106a0336a192065bc31d8336c1b80135e41560cb8863c0be1064a196f131a0be10aaf0cdb05f317ad06e0037301cd00e6441fe0ba819c609842f5a215a2efe099013b60d7c174e0da0867d06bf05d3832ea1b2119fc069506db84344810c367d19ee49920dc01c3208e012a20b821fba0c4205520a05048d47ef03e78250419751b3e8cf702e801b68332c435c5dfc18890cca86ce433e8db682e8921e82af0435d25ea18aa08f8295a19ee347e21281a4e211e2efe0bc2906002f8213b520a81c860cba8d3f035201b6809dc066543108501832ea2cb90d728d76467b81a001b3e06dc0314a1884332c2cb919ee1ae609da84ec426c10608370a2dbd0dc438fa0c7819621b7e86e346e721b800dc80dcf072f81cd80e4a05e1432f2421520d4064a0324019710be0863a0cdb06e60e65040142f0a197918bc0c5f03d5232d91cbe8732437001b981b7e0dfe08728412837001b900df806e30391813b5082489960be107210be106e01cbf06e20e6105584287028783d0c1b150d0006d20c53048c432ea17400ba248a60dc41c0e156e0559149f055846dfa1b850dc006e2038101c1809f48abf141d05fc19df055844d70155409d892670a0b040042f02303c0c140bd646c721b2919ee0682034401a04117c88bf420a010cc20741b691b6e8cf7067f01a200cfc1216117f048c432ea24b908a28696469721a000d0406a1036e827780cca8a8f09e9121f117f0d2e125d10540e0b048c425184898246219750d2606da0868892e88b204891112c493e0802848d438821c490dc006e606df81bcc0de21046082510352433042e09d906e60de304b4249905bd05cf924b8920924985cf048785dfc15e008c08688468ba33dc0d040d8e03699239890b233d90d028cf703410367c0d940578062b21818205407fe48db21c450dc40e2f224905bd24270582082506c24362a33dc0d000d8e036911ee8497219951a5c86820dbb1091080104b5090391f1880306c8820a040e8290051083410d178246219750d2606da0886892e8200210c810de103a0800886e0218840e82462197519ec867e467b833f80d84069506db82e7c177e910e125d057802cf238bd0dc407110200221b808620877020721e790d0286820365046f00ffc902a206b04b604b704a0833b0abe85cf019d4332c4770874c11e80b0416e22054315a0ce61996080085bd0244a122111ae0475081d06e20dfb0488467f0690820021b090d8a8cf70340033d81a2c445a1c5c8e2f438c21b800dc40dcf06df81bcc0e320711038211cb83442345d19ee068206c701b4c876446b80f50910108e2822fd115c46be1a2e86820369831590c0c102a08db07fe82442255c5dfc18548db412310d108cf7034982e7c497415e00b8a165a080284ed42762132409b2104a21d41fd22296897e0200a12350ab0917e03cf22878131c098f027d242b80f78841242a1812810a62042002548465519ee0688045fa22b821d61fd20800848c467b01a4c0d4c040e4497211a0112e04604344a1a291a2c867d067f01a000d5206900359028b9090c8abe429085108299845dc218804e5434e233dc0d26450a0800848c46c721b210d948cf7067f01a080d10069c034a81a04117e84604270a44d0084a092e444b840e8200a10c0096a112303d42451d19ee0688045fa1181115c08960874a38b90e3086e006e7836fc0e32070408a5a10740824842c02d087f4887385588200a110410fc104a0d260d8e089601e792188048c4871022fd08c088960874a38b90e3086e006e781bcc0e0811340252892e8246a156109520459025021ec50a1a42ba210e1b160802887f0221010491b7e86e00717015e00b9a1672080284f10880844300f3c887f0221010491b7e86e00375038b8222443a6117e84604457811302074123508a8894f02bc059c85cf01760332c1001091890c40819a33dc19ec0693062b21b4d0d040d1721ed04004246236390d9086ca467b833f80d040688034a81a04117e846042260113885dc1b090d8a8cf70340036380da410c418ad05800b430afe0b4305780b3d04a1094109f642b284f984c784ed867b81a202304345d0d0406d318ad05e0432ea18800c420bd64332a1b2119fc36de091884b20259892e8497240d0349c12b82ecc1748332c33f80d1411820d3c8cfe03688c5682141018885a06d1833e86b0867b8d5f882b8d5f8351a19f4344c17810c1042620ab084ed44eba14384df419f435e4325c859c1084207424b9115e103a211e363a0ab08a96095106c4432a233f836c418f865b44065113e06d0483289ee88558558836c233f83624153027d41b145dfc33d82074197920d4065c465ba18e80c9219b6080085e042688134017ac840e436521a08340c1b900e6c41aa0c162f5a122e88de08250629467b8d9f847b0170c48b410d00872103a19ee1b0a0cfa1a961b9e373a099404c902f8226d820941ac918ac86800da50dbf4371a1b800dc80e5f039b041a865bc41a832e42cb82cd417810d480d8e05eb22fdc0bfa14061b1c8d8f467b819f40d8406c102ec8bbf821a810e820741b49157c86800d650558432f219e80cf219b620c81b060cfa1a8e0cfa363e099204ca20b906e40e47040142f0a263c0990041242f8237391b9e1c960dc01c8619ee363a0cfa1aa60df813b20dc01bf209e88c564351a19f4368433dc6d7c1b88383418800c54850146cfa33dc35241b80382c1b80379c245908f012821ade0d9f08188c4f8200236390d948cf70341035bc0d020b174577040e82f0a18500c2217c219ec8cf706cf8c5686cf862a82f022c5d162c857605ff0bd684d784ec83700dbf82f0230380c122f5a091885c90cbb048c432ea198c0cc824ba091887ea03e6892e82f0a2fb8266417850c240c1f0be105a418ad05a50307058a8309818402f841b986ff41001091887d203f083fbc804c100109188f2e03cc01e70081c892e433f233f834ac100109188cf60349810390fbc24ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16373 20468 == neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16373 20468 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b54 : f 54 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 78, 86, 93, 97, 106, 108, 113, 128, 144, 213, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| pos 54 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 108/2=54 by decide, show 108%2=0 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b54 : CertH5.Sinz.extAssign p w 54 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, true, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b39 b43 b46 b48 b53 b54 b56 b64 b72 b106 b107

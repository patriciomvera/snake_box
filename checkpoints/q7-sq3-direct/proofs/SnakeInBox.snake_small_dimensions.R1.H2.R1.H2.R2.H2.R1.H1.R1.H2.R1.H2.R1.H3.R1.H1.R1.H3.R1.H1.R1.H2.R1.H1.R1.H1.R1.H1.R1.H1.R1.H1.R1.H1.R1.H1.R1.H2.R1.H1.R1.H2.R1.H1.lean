import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 40134926082057)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221748859011)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863667727) (leaf 81605370651179753903570950)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719893927177397289094)) (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 46732801155093) (leaf 46732801187861)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 47832446984199) (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48929945346069) (.fork (leaf 18143619768329) (leaf 48930482233367))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 48930482233365)) (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613)))))) (.fork (.fork (.fork (.fork (leaf 119309428007063) (leaf 119309428007061)) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 55528894341157)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189)))) (.fork (.fork (leaf 57727112241161) (leaf 57727112224777)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129363770408741611182047396) (leaf 34637770743847))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633258007) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)))) (.fork (.fork (leaf 105015642841239) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))))) (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 140200686117047) (leaf 140200686117039)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))) (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042086981) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 136616439954784637960077444)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 47833655336967) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 57729259986953) (leaf 57729796874309)) (.fork (leaf 57729259970569) (.fork (leaf 57729796874249) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128107668906181)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 44535523139599) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131406606491847)))) (.fork (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 1712209) (leaf 44535523156041))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)) (.fork (leaf 123709085573265) (.fork (leaf 132505178595473) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (leaf 64327672045589)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237781) (leaf 134704738771141)))) (.fork (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 65427317907539)) (.fork (leaf 65426781003799) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397276985583665217688) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862863) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 123710025179345) (leaf 141302345441489)))) (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 131407277777123)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 147498100627510491568734376) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 132507057856721))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005018599635) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 139104664461493) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 136905775440055) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 70926621139049) (.fork (leaf 70926621122665) (leaf 113643749955258445950812216))) (.fork (leaf 136905775554777) (.fork (leaf 136905641107641) (leaf 136904835801273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607261)))) (.fork (.fork (leaf 68727732084845) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (leaf 141304358904001)) (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4309257)))) (.fork (.fork (leaf 4342025) (leaf 4243725)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4260135)) (.fork (leaf 4309287) (.fork (leaf 4227369) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4358451) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227393)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4309321) (leaf 4211019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4243795))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4342099) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719)))))) (.fork (.fork (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4358505)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4505999)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4571545)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4424101) (leaf 4440485)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4555175)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 4555199)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4538823) (.fork (leaf 4424137) (leaf 4456905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4407759)))) (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4456921) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4587993) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4522463) (leaf 4538847)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13825064971))) (.fork (leaf 14227767307) (.fork (leaf 745483) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904))))) (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))))) (.fork (.fork (.fork (.fork (leaf 13422977096) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))))) (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))))) (.fork (.fork (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11677319203)))) (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 113260972589096) (leaf 116559507521576)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 131952938975276))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 98967723868206)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 109962840309806) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 11677884462))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 12214558774) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13825065019)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1597547) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 13825171534) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff9296914ae052c0a1d2a131908a89661dd9129942e4e395e0ffc4a5a452b814b02874a84c6422a2598776444f90c638edea5059137989c844ee2512a13d00a540a562422a2bfc9490443c5edf0f26d162e16754da7b13e6503c3ff89412096604ff928ec0ff00720075781e040f8a07d607ed0fcd83b641ff838204a2e4da7b13e41ff4072503ae01e100f9407d903fd11f5c76f43ffc9412072a039601cc81cce073c03870fcd872bc1ff81ffc0fff250492834112c072a039601cc81cce0e6f039ca39dd0e78070e243292241158e0aff0b3ab157994124a0d02c44a0287ff117903ac43ff8940c1e0a1ffc47bb0ff307fe8c4b07fe07ff81e1589f21cb60ffc0fff04b3050e889bc8abe22720707138200b4705a3127d10f0a85660e5b0fff24a02f6ac0acc072a039601cc81ccc0e67039c01cf00e1c07354737214d093c684268d090fff2430925bd090049b846a7a1ab90d500d5e036101be0255004ba425ca1264939e89ee04f781cc537c61cc20b528fff2430876811a4c8d27434a21a550c940c970326832780cea068e065d0339c20c8c8bd0398a136437c604b02463073087ff9218493120bae02ed076811a4c8d27434a21a550c940c97032683278198e0675034e0351c0cf2068e065d01a8419ce10645359922f40e6284d90dd8126480e608c17061dabd3d165c050c10500127026f4100190c208af050f9253911cc88c624baa24fc40fc10011ffe486104f7027bc0e6287304dd8022bc143e08e644630207d127e4975025d225b9255089de0dec06f686c32361d0d540d570366836bddec43ffc90c2192e0bf282eb81ffe4861047fa1af12fc606a80398a1b080c281da04a1d834991a4e8694434ab13a00c940c970326832781a2c0679065d0339c20c897fc03982136008008fff2430812e909729be3049f812940e62881f430a012b809d085151cbf07fe07ff83fe80e4a075c03c201f281f2c07d903f901fe81cee87e247eb210d014ee053408e71240092100bae0ed0234991a4e8694434aa1928192e064d064f01a700cf206a1067389acc325c1069031121ff890c206c2025ca129411fe8d7b46ab837bc29c80f76430a030ed182e0608026c018a5145c13a20ffc486104f7027bc1eec87b145d706f38df1c1ff890c204802477a27b813de0f7643d8b23d8175c6f8e90c206c2436221aa00d5a0d4f035d1ad88477216a50ffc486105d7017683b408d264693a1a510d2a864a064b81934193c0675068b01a700d1c0cba03508339c11eca6b302cf122f41eec84d92460a353d0d5c86a806af01b080df004ba425ca6f8c093204b003d8a1701182e04de449f02858e325218491788d6f5ed906ba830a44e883ff122950d5007090386922c108b808e64229022bc46648c170f630c4643ff0512d2930061117a7a3dd918cc0632451b041e8643410010ffc48610361012e90972849924080239908b804240a25a5260103e8c37026c824fc093c07b14e322285826f41ff81ffe48612422a29580a5810134324113790e12870a470b23fe80e4a075c03c201e140f9407d903f883fd81cee86a803550355c369e856206b781b081acc0d5606f7921ad2114047542ee118143cb41ff81dbcbdbe427d0161812ccfcda90c2052d052b9217e26f43ff88fac3eba0ffc0fff242a31eec092204900e0801ca80e5807320733c7af87ff03ffc0ff007f9039003abc0f0207c503eb03f680e72c43c5ee8a247c12cd20260ffc0ffe07ff91ff80fec0fee07f7a1fe00ff20720039083abc0eb0078103c101f140f8c07d607d703f681fb607395426110f17ba2c4de44b302b180fcac8062404a10d08bf2848005d703ff8901c86a806a79206c0f728582902d04004dd8011d908ea88ae33fb08ee430a0f6d128760694627417618200222b8a35435bc08ec847544570241e3d243ff80ed884fa89eb0ffe027a027fc13ee09fb03b621ee5798e3d7a89ee45e423dd91f588fa484f4029491379382047e403ff03ffc0e54072c03990399c0e740e77439e01c38158e073563f28395d7b60f6fa08c91e760ffc44f90da7a3fe80e4a075c03c201f280fb207fa23eb83b7913ff189679bef25a0ffc0fff03ed313e439a41ff81ffe47c1039501cb00e5a073207330399c1cde0738039d039d81cee873c038711e2a2af41ff889f2078507cb03fd88f591ede0ffc0fff07fdb13e473d41ff81ffe47a5039501cb00e640e670737839dd0e78070e8abd07fe023211e7589f20ffb03c281f68186d19e2080086c2036b012e50a5c842202669b1583ff03ffc0e58072d07330399c0e680738039d039d81cee873c073d019208f14852904ff9137978ae70521ffe0c3622f0039b98dfc44b54a1d226b809a804d523a391d68378e840042d4a3119153e467a46a7a1aa51aac86ae435401aa81aae0d5e06b781b681b7c06f206ff0ebd50dfc0d7b070b01be008e8b80d03150e124082216754820017f917ee85b505d3829d82a551a68325c0fff02ee01cd511fe8400435e235ed0d500d5706b7836f81bde04764820061150a9a842530c50fff238eb1a688c5886a806a781b700dec17264200241008e6c04764ab3222b81bceb397103f040042d4a3119153e06b8435ca1ae978be06aa06ab81ab40df80de7038001b84169e8b4e4c22a421d166e04250543219000b6a0be60bfd470043540353c0dec05a9462322a7c8cf40475435c21ae50d74bc5f03550355c0d5a06fc06f381c000dc20b4f45a7313d12cea8b370320041000a9aac740bfd0d6f03791c5b862323ffc0ac20ac7039aa17702874072e634e31b648dcc9c3d46a7a1aa50d5006aa06b781b580de40dde023a21210120e147b0b4b047546b7a1ae10d749ba8035401aa80d5a06f6035881b102550454309750400634d11af48d8086a8035b01bb80dec12a82365011d90d749bb0035681b10a57c241c8be08d8743622355c0d5a0daf06f381ae889d814ba1ade06c222f8847682d4a31191a9e86a946ab21ab90d5006aa06ab835781ade06c2036b01bc81bfc0da7070b01be008ec92a802420241c097285a542972190813bc051c431922578099c05c042f80bfea34731a65084d1a3211fe86bc46bda1aa01aae0d6f0361035581bde0476495445f08de3a64b8e1ec3ffc11bc46804e0e22b1c0e6a8584029a076811a4c864a033f3a15a25aa50e909aa467a46a7a1aa2283c3ffc32b45c9a0ffc44f907fd01c940eb8078403e501f640fe207f222f003f598bd6c62a4a1d2269c8b124665421a98c6a32386f1d8cb68d4f46ab21aa01aae0d6f0379035edcf44100111fe86bc46bd21aa00d540d6f06df01bc81acc047645a726659080087fe0407020b80892855c054b18c6820021ff88c5886a806a781ac88c640475435c21ae978be06aa0356836d80dc20449442382038318c85a9454f99458200318b978be0422089304005ddb047686b781bc8ab341ff889bc85620da7b18900bb81e5a0800843422fcb184d1a9e86a806b781b080dac0476423aa241c115c052e421106c55099b16ee080085a962fe235bd0d7486a8035681ac80dec06c405d7012e50974902c8bff0bae0200216a5097284ba42120207d09421b8208930400423b2eed823ac64b811fe86bc4354035bc0d840476423aa2eb8080084b9425d21090082c207e0ffc0ede5e4b213e80b0a0966026b3f1a83ff03ffc1d74c4f91cad07fe22c3313e41ff4072503ae01e100f9407d903f8917341dbcbc96427d0259809ac3f36626f21618da7d167d09ac04340f7da15888b74192e020026ea435c88476423aa1af108b206a8040fa1b0808480bae097305a9462322cd808b0047646b7a1ae10d7286a803550355c0dc806ee06e701c081b5e0de702d2a16850c540642029722b3c143e3c89457722e5830841ff80f2cc59646b7a1ae50d500d5706f39162562bc10018b20108a023b211d508b2665a1a9e8d5643540355c0de40d7b22c421770da7c1ff86032631a0ffc0fff039501cb00e640e670737839dd0e78070e22af315558ad6072e6284912d509aa4504459b06ea4325c0fff0b5381cd532b410405ef01ae484d704aa189bc8def437c22fe817f60d5706af06e741af606ae0e1e9ae487ff8395d7b8084fa04b3026b87e6cc4de42c33ee8a28e226b889bc85610563915051ade86b8435d21aa00d5406ad06a781ac40d881c3d025d26ea008008a9f89cb0400629b070f408ec84754d72211640d78881f4354010918f64353d0d528d56435621aa00d540d57035681b680dcc06f206ff037781af606e5047fa3119166c045802d2a11d90b428640056782ff973b2f2261ffe072e6284912d509aa4504459b06ea4325c0fff0b5381cd532b404764d72215d00d78854d43540dbe87ff82b1cb9341ac01ade3c6108ed0b4f4379237991bce86a803550355c0d7806b1035c8f184d72426bc0acd137a508e1d2f89bd0b067e6d05a14e2a21bb9166e06a803790b4f87ff074bc390c311908ec84840a3d05a5853b8167808c22bfa082811060ffc0ffe07ff83fd91fdc85661ced05a9462321ff81ffc0fff225aa16f016f40b7b05e7818c00c620e46039201d681d6e0f0607c783ebc1fbc0ff647f7239d90c900491084c237f90d500d4f225c81e557764076e4845067f1162e05dc0fc31efb1e5b81db97e6e1f861ffc0fff2248a14b4770444a403fc81d600f0407c607d703f6c0e72c43c5bfca6cc1091c612e0ffc0fff02488f0a50e54072c03990399c0e680e6f073ba1cf01cf4070e1ee02f2dc0e6a8586027d3dc3a11f90fd88878c4002212310bc0c90447a2242a1de01efc3cba0f1b0fff2240111f51d3c44770e690fff03a0111dc396cf2e87942874288ef078003ea8f2e8793410010b52c4486228a2078092c092e049781020102c417f220122c5c086a442e4527813f088a408ff61e8a1af11af486be435401aa81abc0d8f0379037f81acc06ca070b8263975cab80d5d778f188224c4c80ca3410010b52c44b429902998837c3c7a82fe1a53458bc402a2190f26d77640f1e20bf9100971509040437c235780d5c1a6888773db7881144002212310bc793686481dd903c7882fe4430880507725dd907619db53affa21384008200211908810c4002212219208846840c02068f2e838a41ffa203410010b52c4050200216a57a6ac17f220122c5c79224044447fa1258125c092f0204020580d78c3d16066a1aa078be3c62035a0363c0d9843fd35b50ffe03c141d783c2c1c982990299879263c7a1dee3cba1e3f05a942df02df9e5dc10010b5284960497812601dee8b17816b040042d4a1ff81ffc0fff04b310da514bc0532053302dfc1c6c071c03a683a780ef20f7b07bf01f500faa0fae43ec01f691f6e07dc02048205c16de0b76039a2192086d8436d421a0f2501f3e8bae879d0a9f0221241a435850dbd0b10058c03e930ed81eae89ef21e001805874204ba61e0813143ce42859363437f91bfe8700435401aa81aae06bc06bf8361c363812ea874843b046ff21aa00d6c08c728430601430030e840972c3a6435401bc8302c90d75eaa940f83600267825950e000c02c3964361236191b0e86a803550355c0d7806ee035881bf01bcef79e097284ba449d8d9f8302e8a1f045790e140a5c8dae46d7a1aa81aae06cd035c8271909dc239a13bc09d704732271939aa1ae2153e0dff438021c050d540d57035681ac41b0e06d8025ca12e912760442450f8508513bc14ba79223d54370342401d9f04f404ff8fcd8767ca0b80ffc0fff2130909c9857a072a072b01cb00e5a073207330399c1cde0738039d039dd0e780e7a03870f2dc0e6ac2c12161b0b8c387a0bae0200216a5862e433b46ff21c010d500d57035b01bd80d720d8702e025390097284ba425886c39082c6c520c028600619021aa00d8406d60379037dc0972ad8446f7237bd0d540d5706d3835ec1c2c3ae55ea4aa01481720bf60dbd814b911fe851c44ef1700837701bd85030378116c2236190d543cb6037e313682d4a16d485d086a8037b037ec0e12430e1e5b42fd8200237fd0e0086aa06ab81ad40d720d87025ca12e9094204a0040fa109008ea88e64bd215f1862322a7c0c028600540c0eb955b0885f00d4482fdd0b100d8646c3a19000c8206aa06ab816990dd80daf1e8c059c82d4a1b081bfc04ba42e5060182d4a31191a9e86a946ab21ab90d5006aa06ab835780dac06f206fb837f81bbc06fe070b01be025502c011c55018050c009a89189b216d417ee86400320816990a5c890e2fab0fff1f9b8e5787ff813d013fe3d5a1caf05a9462321ff885048b7e03010317818be0e4f03af03afc1e1c07cc07db03f9c1fee0b6e062b03fed8510c29607e3a10d80bca0b17058701dc10fd884fa214da27ec13ee0f6658be87bc9eab874fd851a0a9f06fb90c39f9b81dc113fe043402c402eb87aae1d3f6145a1aa07a06f402153e0df70d2a9816a0fb81dc17e6e0fc7421b01795e69cf4d5796e417f03ef038e81dec0f7f074f83f181f3c075007df01f001dee1efb2120076887ff03ffc0ff007f9039003abc0eb0078103c101f140f8c07d607ed03f6c0e729efb2120076c87ff03ffc14ac10135eb081c251c2c86a806ab81b081aac0def212881d600f043d5c0e7307fe07ff819201ff4072503ae03ae80f08078503e503e580fb207f103f9039dd3df60ede427d3f1a820021ff81ffe0aff20edb07d18464881e071301e150f10072d432441f583ff03ffc844c0ffb039303ae81f2c07da03f9039dd3df60b071dbd040042d4a3ffc0c9042034299029980e380e9e07bf01f540fb80409039a308587bc23e7e84280b061d9f09ff021a0f24411fe86bc435f21aa01abc06d60379037f839108e1705a7302f417fe8abb2593282e07ff907f81cf43cb772cf0c4660faa317818be0ebf20fb82c1c3b8427fc0868f00682ff061a0ffc0ffe07ff83fbd0ff20720039083abc0eb0078103c101f140f8c07d607d703f681fb607394f7d81db183b890135daf0fd4c7dfc2c19ee8c3ff8837641d61edb8ef44793c3ffc8392864820e6a1c701d3c0f7e03ea9071839a43ffc7974072e438a41bd83ff03fec0fb4f26a080085a960dea14c814cc0f1e5dd903b3d7928f24a79740f2f8313040042d4a1ff81ffc0fff040f01258125c092f071301d000ef0078003c121e150f100408040b01cb50ee4864820bf8eec81dee8761421a90654792208ff435e21aa01ade06f20e44211d9169cc0cd42ae18eb827e016001df6c18a5e2f8f18874c688ff4354011600d6c4c66261c4cb679741a53058387629e5b8f7607bb60750077b87bec160e1da211dc8622454390595140c0504028283a580eec0eef07bd03e1c1f1c0f9720b78f2e83c647bec3dc60765427d0f4e0825a89f707b3ae8e17f0819e60b50c1124298014c416ce071a03a601d380ef407be07d303e9c100c0b5f2089a25983df61ee3135ba13e80b0c3d3803e8304b513f609f707ab21ed5826e88bb028b012300c28059e1ee5234791a3e86904326832780ca006620333033d8751c095713ad0460030a015f90d1a868e43250325c195e065c19cc10438e9b8a0a87c681d212092823fd7cc68b360b4d0c46608e05cc90b428df7432001aa00c0086f6255106ee46ef21aa00d5406a906bd037b834c212a879e33cba0f1d08ee46233036d080a089702268227808f00e7e03a501d540eb20ebb0477903713df61ee3073da161809f43d3803a8a76a5157e042620700567c50543e340743210f011fe84860242816992fe28b3a03210f9810ad01c54453b82be918cc144b4346abd3d0c9405ee029a9d2284fb83a3d14ee061450693cba0e83040042d4b027d09240496049701c440e800778077f81e001e0e040802dc40b6843f823fd0d788d7a435f21aa00d540d5e06c781bc81bfc0d6603650385c75cabaef08930c4642f90131820f818ca188c862a02fc9c57a0589289850f0263909c2845a75e340a044ff810d012dc86c246c32361d0d5006aa06ab81af00ddc06b1037e0379c0e000bae7bcf3f370ec308ee60312201c08700439043b0387c0e320e3f03910393880c68966135aa161880f089fb04fb838bd7efa37841bc2838ed81008701435681bd014ee14dc459d042502d3418050c008bda05f38b86d6ec8843e02233543941a874dc50540e3b455f901a42b3e17f005d7018050c008bda05f38f52514eef5ba3848060045f3829dc3b40907f0ab33cba1c4f402f1e5d01e500ee20792079301e340e844056457f8694c160cf26e8060c0514e18a694d08e46b52809e8bae6f0b40430ad5901110b1040460a078180521ae86a823cb3c565e1fbc489e4899d688452353d0d528d56435401aa81aae06d60379037dc1bfc0dde06bd842c511fe8c464b99216850a2241f27e6ef26e0b5089661fd322498124e0494024a839fc1ddc077e077f01e183df6076042c3013e87a70077c45d7016a5188cb78407732ffd83a6e282a0e9fa18017f988bda05f38fd3c34c28d4f4354a35590d5c86a803550355c1abc06d606fb81bf81c2c06f8189b26a240b6a0ee745fba13440c82052e42850221836b625fa13f609f703ba21dd5142c3fe44d30a353d1aac86ae43540355c1abc0dfe070b01be00c02bfd40c013fcc421e022180de486f4435401ab41a9e06bc03808b9ac0c0286004773a2f6817ceb84a17b40be70d4483b9d09a2051504bf24504264c10f0110c3fb644fd827dc0ee88775450b029dc0c2804600275219e10cf28cf643250325c0ca0242f468781a4008a86b963a6e1d3f5eab85fc00c008bda05f38749119ae864a03370f5250d500d4f1735890f0773c16087f3e3f97474b81f10332a3f530ecd0b1f075703f7c36a6a82a427a027fc7ab23b5e11dc86225fc0a1644164c075603f703f987a7007e4455f8fe0839e8bf87420c02f9da08c73d10a7811ce0ab10c9706939da09ea612a89fa407b8c3df63f7b495429fedea64de107eb284f404fd827dc7b6c0edf03b683b190ec88ec7450b0f4dc0ed28622453b8185028761da05363034990d288695432501934193c069c035081a244d660ace061da15f10c1273523a6e282a1419874fd7aae3f520c0104fa7b4f3e635eb385fc1f42c1bb91bbc86a8035501b587a9286a934c30400444f811401d6c3f37039f227fc086814280473235bd0d7486a8035681bd80d8812a8624d04fa7ab505a943ff03ff81ffe3f2845bd01c901fec8fee473b219200acc3cb71ede87e1820021ff81ffc0fff14170fc69081c0758475d239590c9005661e5b8f7183a843ff87e2cbdc603fb3d5a87ff03ffc7e0c078207d701ce57ba28a560809a1c251c2c86a806ab81b081aac0def7ab907fe07ff8fbc914ac1013432401c251c2c878503ed01fe81cee87e243540355c79c606c206ab037bc799052fa0ffc0fff1f7701f69eefc3ffc7c063dd81eed8fb9d369e0ac70e6b05a9462323ffc796e0ef703f001cd57ba404911e9c03ee97c78282a0e9b8f8d01e74be5703d62f98d0ad03e8b4230022fc08bc07b651c08fab138481a614e9fa18017b900d4f4354a1ab917b406a80355035780dac0df706ef01bf80df031364d44816d40b8207a445fba13440c82052e4285047f50c940cc7066b824e8261416a5188c97f00acf8413d175c1d3f430026f8d7b900bda1ea4a3619456a06a8035501e910ddc3d03036681bf009a205a648feac4d938800ae602cd019280b9404e5431921429f40cf9f82fe0159f05d7074fd0c00bd4943540f40c2118169a198e0cd70dda84c282d42109838481a615599887783a7e8d4f4354a2b380d5006aa06fb83778626c85c102da2309c14f61bcd02bf21a350d1c864a064b832bc0cb8dd427cc09c241eb386008acf8413d163c8dcf437521aa00d5a06f60362150884db8f8f80f6c8bae0e9fa18017b903e484d30a215c0d5286ae4355035781accd4f62fe03d49515a81aa00d640d9606cf037ec09b41b87752f0460030a3e3384fd827dc0f5887b64230018507c660f3a45d737849eee028587c3a285510ef02b387c4688a602032bbad0a7c064a02bf232bc0d1c99363dd53053423621824182c0caf43252f6882d421ff87c2c257a1829a8f25182c8ef60ffc08a611e62bbad106c064a0657834b863268c1604dd02ee909d48679467b2325c0ca00d0f034823b28200216a51ffe0532053303df80faa040905b781cd11f3e8566024881794086c0a9746df236fd0dc086a803550355c0d7806ee035881bf01bce07000300a1801153e10c202212f55589b41795d8b46b846f7c39dd09221b4f7a6b0a1668070fff039c2f74c7df41ff81ffe0f96473321f01369ef2de369e7b8e0ffc0ffe07ff83fbd0e728fbf42b2b76682cf0117857d438593a3e6f7e0ffc3dc303fd3cb887ff8f6d80e74f2e21ffe3bb20e5d3bb2382907fe07ff03ffc1fec8fee5edb0e7687ff3d5d824881599ed3c3ff80fec76820d5006ad37a90fff04fd827dc0e60bcc70e630ffe07ff81fd90acc1cea0b50862243ff03ff81ffe3d5a42d882f3c0bd005e902f50391c1d6c0f0703e401f601fbe07fa47fb81fd90e7489af03240f5890b0c3d3803f322afc7af489fb04fb83d7d0f748460030a029dc7afa3d3950ef014d0159c38c80afd14b95298a1150de6ca0a83a6e0a7705d7074fd7aae06005eb385fc07a92843c044301aa00ab2bd030683a16990c94059671771a61442b81aa51aacb5420d5d3bb20f2907fe07ff03fed0c901fe677643c9e34c21b30297d058613e122eb9305c35ed3a3e5312090caf9a153e08ff435e21aa00d6006c2025d2131422141bd91bdcba4c1bdf05a9462321b081bee04ba56c2217281bdc8def43550355c1bbc0e16189b217c8098849de7174e8564ff62c010dc02c0583ff03ffc1ff40725039301d701d74078403c281f281f2c07d903f881fc80ff40e775e4d225983df60ede5e7122bfc7a2e84f41e6f81ff80fc48b0e1e670fd68487052e827d0f38c4f8405a943ff02a7c0fc48b0e05d7053107a0088ff421f0f40d0d5006c2036d036f879e2bce609750d4f0377040f5e7ccf3ed1a9e86a803790f3902d34f368209c169a188cae6b047fa168536980485032106f4825cc10010d8406d6025d212e5108c0414047fa6c55090a04cd0a5d055c1b470a978823909383ff3c9e83ff0f35c4f881f8a0ffc09fb04fb81ec5798e3dda1bce8d5706c394be8543810d836c43cc80c600e98d0d500d4f1e64904f83ff027ec13ee07b158be8f769d35040085e31b5882c3076811a4c8694434b219280c9a06500657832e8193e14b93dd50f2f5dd90f221e19c13e93e142a1da64c3ffc0de48de7437a21aa01aae06ad06a781bd81b0e07010954018055b0884260e1e8b1cc1cae8735427d0161942043ffc0e5cbbb2792f0426021b0a0c83f14f0cc3b141ff80f2cbc961e413c3383ff0eec83cb410d4968c4b440bb83e7e255a90f2435caf17c1aae0daf06f38e6205a7c11602bb4311979048c5e062f81ca41d7ef15e505c07fe07ff8f1bd14ac1013432401c251c2e8eba07cb01fc81cee86a806af070f02b7206be0aa608ff83ff03ffc78d03c6547cb2399931a4694e391e8b1702ee0fbe87ff8f1601cacf15e746a311a153e1a6908830d6f435ca1aa01aae06bc03848379dc24cf0d40bb8f09a78a211f9447fa1af1789835ea2b563bd648fca353d0d5286a80355037dc1bbc5cca10fe1c310200223fd1af68d5706ab06b0908445f42080099f842c4021fc11fe8d7b46ab83558358484222f9d07fe1c620eba83ff03ffc1dbc8ed703b303b3c0ee00e57432401599d1cc3ffc092004911caf07fe07ff8f0741dbc877003b42395d0c900ac774a307fe07ff8f0541cee8e7a039aa1920158ee8e60ffc1b4f1df503fe81ff6078403e501f640fe207fa03f1210d4162e3c02452b0404d359a87094adc964a9dff867842c36413e0ffc04f4027e013f838628f7643d8a6508169eab36459b034990d289c93432501934182e069c0350818500b00c1020c903aa21def8ef95329070c633c20b4f5df08586c827410d41f8e694e162e0e3a07e303e781f8e04f905d738b38297213b0270ceedd0d5006bc0e4a85590b4fc1ff81ffc0fff07f7a1fe40e42075803e303eb81fb6073943b62247c776a8a560809a1c251c2c8e1743540355c1abc0d56035f0422811fe95642a9908ae332d0ffe1dcd21594b1041ff81ffc0fff027c0edf90a5a0a571dcc01fd81fde87f803fc81c801d5e078103c101f140f8c07d607d703f681fb607395dcc82eb9bfcc3ff9db041ff81ffe0491039501cb00e5a073207330399c0e680e6f039c01ce81cec0e77439e039e80e1c3a39456381cd50852eb421ffc0fff070f21244390ca0b80ffc0ffe07ff8eda5100e0404038721c440e320e36071f81c811c8c07254727826bc0c90056605d73a1d9d28104087ff0ed480fec07f8075781e040f8a07d607ed380682b28dd387dfc10010e128e1643540355c1b7c0d5606f7869a0208018454cd1854d820021ff81ffe3b1f458f81d541d5c0efe03c003e1c1f4e07d507ef81fc00fe487f403fa81ce10c90056604d786d4d0de48de646f3a1bd10d5006aa06ab81ab41a9e06f606db01b800e023b244213010a41f7c9ccc443f041007642881f4587022391c64ec5c764237831f7d1a68082038e49d83a29780e9a077907bd81f500fb00fb7700d0aff56870c4642a5236f90dc086a806ab81af00e120de7038002d3d169cb84903002e03c300cebf5140c074a077701ef80f8807c803e6b80682002dfe9b72ceb8d09240e7e077781de81dfe0f070787b806854f8375c0de4059c169f06f2043fb80d86232eba50bf805fa04c7214483194311917fe84d042f91ad98300ae30430041ff81ffe3ad9475b83ae91d7e0e56432401598135ee8e61ffe3acd039501cb00e640e67073781ce80e78e01a1ffe0ac71d16873583ff0eb09369e9c1002b3010a41ff4075c03c201f280fb2e8da0ffc3aa54809a19200c8c0709470b2385d1ff4075c03c201f280fb207f103fd01aa01aae0d5e0379035580d7c38c6081e8eaa120e8108c0b4907fe07eb21615c62c177075440b07753b07fe078301e111e1c3a7f1ded3a785d49a18080ebc0fb607fbb805820026dcc0892842209e507fe1d45a3a7d0eb43a7f0eb90a2f022f0111048b41ff87510ba801fed07fe1d4221f6574fe3e7a3e048c9f432801a59d3f42eb9d3cc26bdd28c1ff8175c260b1d3c81fe959b426bdd2cc1ff8175c3a7244d783fe80eb8e9ba0ffc3a5513058e9780f9407d903f881fe95a1ce988103e840046f3a355c0dc004150a9b06f2209f040046f3a355c0dc044aa74b287cc07db03f9c1feead0e745887e15a772e904d3441ff80eb4075c43af3a2c9d1d21bd91bdc8def4a8701aa00d540d570379037dc1bfc0dde06bd823fd10fe04863c310d4f435721aa01abc0dfe037c042602080e8b2175ce8b208c0061409d307fa745b06bc435f21aa01abc06f2070b82d3d55722d3a160cde0a1ffe3a231d0ea1c481cfe072c42488e2a00bb83bda1ffe0e3703a70399d092238a858050fff1d0a221bc0e1c8e1f02488e2a00bb838ea157e741e1ffe3a06439403aec1d7c073c42488e2a01f8cba09457fa60b9d03a2c19305c694c76fc3ffc71a4072a072b01cc81cde073a070f013e41ffe39e5072f2dd84715e39f6448f08ff87ff8e7c915fe39b92ceb0fff05a7ae7b8700c395e08c839e6084603ffc1cdcb9e72ce9156611ff390073090fff73b90fff04bd82698738089171ce722bfc73a60e575ce7a3ffc73a8e59e080085a9454f81724104c14ea7200e39608d408cf02348e05959b416007374e6ec1ffe38e65ce2839b973820e575c800e391cc243ffc71cab900072bae0b4f7243ffc72de0e6e5cdba2bfc1ffe38e6458b8e31472bc3ffc73448490048f0e5741cae88ff435e235ed0d500d5706df037f81bde06014300217700e6a9a8642130e64159b4e6340b000fff15a18395d732239991cc92e391c7343ffc09f804fe0398a1cc109343964566d2d6a71cd390071cd069450b2a1935c44c10980b0039735c720e015cc243119166e090e083e1c5487ff8395d1ffe2d6a427e013f80e628730430a0305c566c8d26434a219280c9a069c0350b04087ff81cd5541e90b72191391b457f8e5741ffe39691c72b96787ff8e5980b041cd61ffe0b0772030d26434b219280ca00cce064f8656c25b410011ffe0a4e0294014a80920091e072ba23fd0d788d7a46bda1af90d5006aa06ab835781afc06cc06df037dc1bfc0d9f037f035581b2e0def070b816180c0286004b8c86a240e6a8bda0e2006a191cbe9b8702130e470725607305ba621389082209b6440fa10800842dcf209340a16159b234990d28864a03268333819ae0cf70350812d912fca6b304c785249c73840087ff85a9c566c8735469321a59161c064a0328032bc193e390d42130e36dc72c3ffc7208852a02480e3fc1cae87304236ae32423743ffc71caab33072ba655ccad410011ffe05280248024781cae88ff423721af11af6845203540355c1afc06cc06df037dc1bfc0def0300a180138801a864272a104946e43ffcb934b3910de48de7437a21aa01aae06ad037b01b800e02bcc21ffe0490048f0395d11fe8429035e235ed5e6a1cd60922282e1c5f2225c1d2c0756075b0e31109f0e01a08cce0020d1aacc30d1d0aff1c02ab43839f2694d162e67fe188c8b4f48408b4e9c54013e40bb8e2ce0d042a9a0cfc8cfe4325032780c920cb7032d375087bf83a7c0fbc07e0714f06f2437a21aa00d5a07016f030d4f5428b8269bbdb7fc9c22a37f91bfe87004380a1aa00d540d5703568353c0d780d9606cf01b900ddc06f6037d035fc0d9a0db606e701be40da006e9037a0e14908c81b801c44042505a7c32e9bffc11286f0837fc021e0100111fe90940ab201214087c090602d32207d108c08470223017701e7487a444d3016a5188c8a9f0567871410b4285260320031f80bac05c042e08e161161e0c3e04fd027f80a7207b643d6212880a2a0460024d028580b98ae6a45ed1b5982d4a2c7969e08c1e1ba622e5c2bc4e12c6ff8104f457f8e0712b569ad411ff108a0d34381c862322d3d169c85a0209106005c13a694d162e383548452353d0d52ac011c1301aa00d5406f206fb837782e6442c611dcb74a1bb2212000bb80fba5c15023d91974864d034a2b3682cf04ad127ce503e700ce0821aac86ae46ab835781c2c06f86eb1374a1c0e8dff1c0e4e06c0bb81da234d08431021603559679a1aba1a4c8694432501934195e0cba0f7208d6831c01900e2a43119153e0b4f431c0167120d086a81baf38014f812327d0ca00696566d0b07568727eb080d08ee55020b060836c10016a78880e6e7707fe07ff03ffc0fec0fee07f7a1fe00e400721075781d600f0207c503eb03f680e72b7a5448b829380a50052a048f812380ed888ff435e235e91af686be5bb081aa00d540d5706af01e790d8406cc06df037dc1bfc0d9f037f035581b2e0def070b813e80c0286004b8c86a24388007a64dc3813446f4c0f2742ee03efd34d01a86457f8acd91a4c8696432501940195e0cce064f87c0808da846e4d740117008a40f5e4272a2719093209b6425b212944f3469856c243ff86ec8b79d5bd0013e83b643ff83df604f91e4f0ffe1bc381db13df60f275bca817706ece3efe10ac108a4d638353d0d528d56560081aa00d540d5706ff035981c2c27d10c01376c1bc1b77f8dc0374a843f3670858328329599a82d837b01c25bac43ff81f7eb7661bb3a10c408581a6846a7a35590d5cac0103540355c1abc0dfe070b01be00c009a89362b0ffe0213094801f7eb766021f368d87ff0d3247dfc10016eac880e675506bc46bda1af90d500d5706af037f81bde0e170300ab6683004d04511fe86bc4354037f86e94dd1a080c9ee4298b0b0613e0a82d82722dc2c272cb0042a1c103d4d659719847fa35e91af686be43550355c1abc0d6606f78385d3e8c27d84f3416a56e18b725030022e9c6818847c1b9722c380a70054d46df22ae9a0542ae8150c86dc46dda1aa01aae0dd703790377db89c10011bfc8dff438021c050d5006aa06ab81ab40ddc06ec037001bd0087c041502a6a2c3820d48c46454f818b00c5c059c02d3215702d0cdbc5b85427d84db41001087c0415043f02a5d1b7c8dbf437021aa00d540d57035e01bb80dd806fc06f381c000c0088ff462322a7c0c58059c02d322aecb9943119161c054c46df21b810d500d5703770379c0e000b4e481586008200231191ffc368d45070283c0a100509038c81d281ddc07be03e3211f00f1ab6a45b6422c38671c081f5b64815310dc08d57038001801110c0be76d770847080136a9030022f9c080088861b5d8207d1a9e86a806df0450059128aba23390400420c0211c111c044602110211859128f464354013481b3c0dfb0dc38279c0f6884a6028a960d8200237f96d0486a806a7987e8200216a5153e060146ff237fd0e0086a803550355c1a9e06b10364036d80dc0081f4423811090a988a9744c722c38172e29da1ffc353c03fb01fe00e400eaf03c081f140fac0fda1b378f2782d4a2a7c1bfeb6760e0105a946232710118dc05c806fd2307d1aae381a0d540d5706db01b80152e85c914ed087f6755040042d4a31191ffc0a9f1afaa37f91bfe87004380a1aa00d540d5703568353c0d780d9606cf01bd80df407090358835fc0d9a0db6038601b400dc006e9070701b60103e8418021e04308108e04460211021180f3c844242a622a5d0f4c909404d301214120c0aff1b0f2119009f0362402972d8b915ce0a6f02e02251809ca0f5e5affa31190c820c7f0bad05a9462322a7c0b1c8a7642e482e5818ec0620463f863287ff014986bf60f5e424d02859b0e43ff82f481db20b528622462323ff8153e04641b040163914ec8c3e04fd017040b9207b9463b014540c64b550463b82f78d70416a5188c8ae702c4829bc6a96850242e0230bc0c648c765ac702f68d51427f809fc058e4573829bc128cd5260c02860045ed02f9c6a86841819d521200111c040047ff01f956b9c86a80366036f81bee103808ce210f0090a0906043f82218108e044608a021e793880054c43d3226980b14076c427d0d63835440f5e5ac204e587ff0353c1b2c0d9e037b037ec0e122d9a0d4481e79370e07a644d3055903698043c024282418110c358b1aad2d5f9136e05681ad981db12e8e5892188c8ffe027c0d5940f7289e6428a0190417ee863242e6831b86ad086aa06df86a1915fe358e1ac8013090a4035931acb21928196e0660171da405d1676245a195c0caf022b08d78477211783de623da0b50893621730cd743250349959b43ff809e805261ac2013681ebc89e76aad0ffe04db827d809fc07b95ab2876c9aad226dc6af29624457f97a4862323ff80ed884f81ab281ee513cc86410319231b86ad086aa06df81ba00e0c1a864952058e86bf81b3451b81396094c051502300265d4f960670480ba7b90193c059e0663091687ff013681ebc84f2024d028580f7284c24253014548a143ff80ed884601735210f0dacc16280b12d3c213ec09fe027f026d80b1c88b609c933d1080106aa06ab835781acc0e16037c27d18200216a544cc352f040fa353d0d52ac01035401aa81bfc2c8946dd17fe820022238108e042204230cea959128485043f82418090c06a810b8a36581b3c06ee037b02c5c162c3513054ba36fd0dc086aa06ab81bf01bce07003c3105a95a84018050c00911e42e4836d90b8086aa05f703798d96416a5188c8a9f06ffa1c010e0286aa06ab81ab40d9a0db6036801bd014ec85a645cb02e5c0b429c50463f0190869e089f604db04e48281213684f3c10010b528c4647ff02a7c0c600631075b816d80b720fee484c212441bfc8dff438021c05370006a803550355c0d5a0d4f035e01b701b6c06e0037a0413d161c34cc040fa29d8108e2a5e0800880e020ab3338200216a5188c8ffe07ff825980bca34ab45bd82f5c0bd80630031883adc0b6c0fee473b24261086c0dfe438029d490d500d5704db81af01b0e1b2a025c22119a08c31191ffc0fff1a280d101140c0a0e050781c640e940e97077701de00f7c07c403e321f200f9a047c0316018b81ccc8491021b05fdc0ecc97f1427a027dc13f607b443d52d1c9160e0400443f01054104e0f36450b0d00c1f0c8b0e02a6a36f91b7e86e0435401aa81aae06e406e701bf00e000acf0577a7100300c100168cc86a806df037f859128600455d0211c2338881f42a4338e82002353c0ddc081f420022a7c111c084716cc01684169c85a64587016710dd886ed43550355c1b7e0dff06db8447854bc10011ffc0fff075701e001fb687384248810d836a69ccc437921aa01a9e2d984447101c87ff03ffc666407f603fc01c801d5e075803c081e080f8a07d607ed01ce5086c342b42950123811fe86bc59670d7b820023ff83df61ee303b6213e8670e89f704fd81ee51ebc8b0719cdacffd101c087e03cf22858680607e9429c0d04568180a9746df2cf64834c18011bfc86a8035e06b2447fc16a5174ed0220d5006dc150d043e055d023fd150c90c41af50454060b8cff14d608ebe6754848019ecb3f3850b09635117608be08feac1210c9409ce033aa41687ff0118067d8087f03cf228580878cf5e08008dfe46ffa1c010d5006aa06ab8353c1afe0d8703748207d0b1c88470423021fc152e84b8453784a486df26b719c9c10010c02860045ed02f9c6790081f46ab21ab958020d5706af06c551c2c06f83513040042d4a3ff808300847042302238088c0a9743f2a1e990b9204d119d621aa00dec05c042e682fb858fe8c6619d82167830ac101a202eafaf065ba1929732c35f80d846a7e153e08ff435e235ed0d7c86a806ab835780d600dfe06f78385c0c02860056cd04428c600ce38672c23fe3dc86ffe084a61f608009a850d3f21b811aae07000300a6a743004353d0d5c86a806af036f81bfc06f85e610ffe0e9fa8dc84db01d370bf80567c17b4079e43f2a18010878088605f38cdc515fe33754d4288ff96c226a190d8a8d5e0dc5040042d4a1889188c8ffe047fa1200090a043e0297214500c82099f03d326d30362a84d1025ca1060108e06c246c321b1558fe86a803550357818cc05f006d301bd81b6c06e202e021471152e85cd02730299c223c9b4942b40325c0cb80d06068781a480d4010174f7202b380b320629422f02cf8154e85544309024590aac057c4859066285430a978200216a51ffe3314424b024b80e80081605bb81cb509220436025c21b091b0c8d874362a1aa00d540d5706af01af00db80db606f381c000dc43019030024478e54410011ffe317a444b8227c08a00451070f839fc1d2c074e03ab03ad81d7c08f7072b21244086c32fd427d027bc0e7c8b1733ab32b0197ca2c1c65eacbde0e7c8b1734a70464061b32c98311227fc13ee09fb039f21d211d1cb1810230018501d4e8b0e05a7a2d390b340b3a196a8cb6d18ee05a00314a1d490c12304e1829a22998c9c311938a8863255f6a1c2550a2a0160d4086a1464b819340d1c068805670afb83540355c0d840dfe06f7b12686232cac41d4e8b0e05a7a2d390b3432b642d0019000c008dff4380271410d540d5703588361c363612ea188c9c544dfb218c9216637fa0ad0cabe37fab66211dc8622591ea303c0c140608060b8bd3c1d1cb2614325032bc1a5c327c19470235d08da88a702b608f31106e041902bf21a391a3c8c970326819700d400662047b218a5167cc3ae0b50862243ff0291c3dc8865c432f22ee9173e0c97032801a381a9c0d46057f218a5167632480ea505a8431121ff808bc0460045f8c0680e90b2620833a19710cbc8c970328030e8177485ce06a7035180c52b24803a922cec18f68514028c324d8246b23682d4218890d1a0d26069f81a980b68a6b30314ac9200ea48b3b053d817d015fc8c7b4230014500a30074843a2a12b4097284f04e2d06c2844781d150a3005f5063da2ce80b4caa455501837fd39aa271a645a88bf180d0c8d43dc811fe065788f30237432dd0cbc864a0328034580d380d46181130408477216a160e48454045383a39637a8611030a0309c0c2407485902a34fd0d4086a146a321928192e064d0328032bc1a2c0661032601a500cbc040642da27b9011ec85360236a106463e60916459d015e40b4c859615bd08ee431129acc0c528b2e18ef2c79463d6864a0324832dc0cc004064f72023d90b3c0887048b21450145e04f143a2a3679095a06a8036104b982d421ff81a5c0d47031b217085dd414280a1c0e87449d812e909c29cd51b0d07fe07ff03ffc0ea4ac01162aa8f31087808860447820d80e8ab1c9432501a080d0a0d2e02b002ee90a6c0bdb0aa908ee43ff032dc0cd0066e069b823d90bec0a2f04cba133109a225da0ffc0ffe07ff8c1386326075256008b1554798843c041b8c6944d660c3b434e234e91a76864a064b8193419fe068d068301a198cc41ff81ffc0fff069fa1a810d44864a064b832780d040685034701a040ac0057e42a7015a815ae154611dcaeeb432501a7018768a471359a11b50d408d4651e62325c0ca0053e03470197815fc859e11ed09f704fd81d211d1c8460060b811518394c5b1123c052a047fa1af11af686a806ab81b081bfc0d5606f78180558e6b6121ffe2d6818992109810dc2c73421b0353d0d528d56435721ca80e5807320733839bc0e74073c03870395d0d5006aa06ab835780dac06f206fb837f81bbc06fe06bd838580df00601430026a2460322d9a07372397909f405851502016a5188caca4189b216d417ee86400320816990a5c890e38590c46454f82f990c7078621ffe2d7f16cc0b57459c8307a0399039bc0e780e57473721605892cb610300c18890ffc0fff183c2c1e80e54072c073381ce80e1c073647372c0fc61d4860a03040bd3c61fc257a18840235d3dc8865c432f2325c0ca00bba434703519880c18890ffc0caf432502ee90d1a0d3f053d818a516762bfa0c4488a702b6042f00afc868e468f2325c0c9a2009432e01a800cc4046811e62106420c8862942cf0146448b4c20961aa304e04538bbad0c94069c061da291c4d66846d43502351947988837064b819400d1c065e057f21678832416a10c4487fe07ff81850184e06120398a27dc37be17e3180c839b908a808a703982c2510c940caf06970351c616a865e432801870177485c206a3018a5614e8b2e0285063687ff87b9020c8846d42cf08f31083208ff450f8c29d0d408c9703308c22048b416a10c448c4643ff03ffc4d660629463302cb8177485c20319218d9146c050e0297239791b5e893b20f10fff0324832dc0cc004064f72041910b3c0887047fa2459143e05140517814b91cbe8daf425697ed87ff8c1c860a68e6e430a01cc513ee17e360332d7544fbb07387ff8395d5ef4ad754273027ed797416a10c44a57a1829a309c0c2430604325032dc1a4c0d3f0f72016d10c5288d7429b02cb8376e19620b50862243ff032bc1a2c08d74f72219791774865005c383518279015ca609c08d7452387b9137fc30ee195e8cb64325019401a7e0d3e608108ee447b247f50cbc864a032801a701a8c26b318770fff022e0bfa46070af3b44fd8b5d579c43ffc50862f3f57bd2b5d40e6297e3022f022fc60320e6e580d0c0743ece302208fea1928194c0caf034e030ed148ebfaa0af4057142b8214d8165cbd3e0c14060817a7b01884539f7285871c6f84772c0490c940cb7047b2120047fc3ffc194c0caf06970c0303dc8bfaa0b50862243ff03ffc0cb88cba432f2325c0c9a06500347035380d100d46135982e1817748a7b02e70bfc40c5286080567039b90af88b0e059d0b4e87ff831dc16760c7b428a01460372c397e085411ba136e2f3b179fabde911dc8622422f022fc5f5e2fba4613818485faa2fd3450b8143011ec8629432f219406a3430580c12bd3e11dc85a843112bf010c940cb70338834981a7e08f6426c816d14d66062944df22f6c0b300cee4d2a063687ff832980cea09be426ca10a91bd4beb05f5a8c1717ca019d40d3809be461da13654d669b2b19cd08ee4453101b97bdaf968477218890ffc0521051d0285c0a1808f6465ba19710cbc864a064b819401a5c069c06a70351818768629460b06f585dd4be105f1a864a0338834fc09b226b304df25a9861dc16a10cea069c0270226f9187685c4026ca19117b1430580c122f6217b4213640c940cc7033a812704ddc28597bbc3ffc1caeaf3c0ec908bf17a28bd35182c060917a78bda10c940caf020328f300c98846e4326832e8f72416a10c448d0e0346834981a7ebd520b50862243392339919ce8674464b81934193c0650034701a840d2a068a0314a16d1159c0b3b053d857c82d4252dc311447f80cea2f15427022bdc15ec09370a7b040688fea19280cea2416426ca8f311bd43ffc0e6c8f6e44fbad7587ff813985e6e04601caf1efb17972d7583540355c1b7c0dfe06f781805350c180244cc2eb103b0039ec0eda0710076b03b381dbe076503b4a3b1d0ed48764460b816000c282ec60763228585e1a846102310bc4023fc06750270224dc21782371080d0455020324064823410f011dcaefe428f028f80a2c0c3b434e234e90c940c97065b832fc11ec845548032ee3422a8bafc5dd6864a066b81a7018768a461359a1a810d448c97064f019e419ac04e944bb8137025f423b90c920cb703468101911ec853e02cf0afe82d42bb490c940649033c034981a7e09d65359830ed1a748c97033b01381126e05b444ab040682d421ff80cea0d2e034e01381187689371359a2ee90d4085d0477123bf0300a18015ca086a8037b01c256cd4bad10c94069c061da9acd0d4086a1464b819340cf2064c5d650649033c05fb82034b9711bfc86a806a781ac80d78104f51df82bfc5cd62e9516f50ba885c482e255d2d08ee421d01c881c9c07154717238bd0e3c8a160230011504aa48eba5ce6ba2a11dc86224503814100a0a07c243d4a3d9d454e0454023022f193058ba080f6a07a847b7a1e65142c26b25ba10460173801f441e7687ad43d2a1850142c0515173b222985cd887824792848d171821e082d4218890bd2b8a25cda8f37568c8f5696e829f311e646dc8200416a10cf00d2602da21859718c16a1195e0cd7046ba13093dc88937065d252c82da431190c02860045ed02f9c5ca086a8172022bfc169e8b4e431c22a88200216a50d840dbe08a002a5d23388414042382e9c09708a8644cf012c90dbc8d5e0d8306f6038486a245b342e1b5c5105a842d4a1889188c8d26069f816d10c5285c106331837825509d6824607b913810065c464b819e4080c883613ad2dea17120b88d5c223a9a5c0a1fa25c3e07c207eb81fa96ee4b7dd1ef40f8e07cba3598477210e00872043a038aa38b91c5e8716450b0145519ac23b90898044d022703a190e8887464747a14540c280a16060ba2f08477218890b20059102c90992547628454060b811800c280570457da47e868b416a10ffc2dec42300982c5bb88b5602d703d7d177484544af507ba07bbaddc82d42249c092a0efa4773a3b990ee88775423001150142c051504e7a8bb920b4b6d85ba007d1079da1eb51edeab33050b0118043a4848d045323c996e381ea10f328454060b8285846f42b3c026c89be8230018504800046d4657a32d90c9406500338819e01a7e0d3e1359830ed47e88c17028a87a196da220192e8c8f310830041a041b010645b42ad9d430a090005b4e242a43d0a13456784115011aea58d4657a28e80c9463921e768f6f43d2a1345678c1ea10f328a164d6505a94c1c8c468200216a50de48de646f3a1bd10d5006aa06ab81ab40db806f606db01b800e020601430026a19161c111e234305a9425ca12e939d805ca0b810fff027a0b5e53776282a04f7073187ff8b5a85aea04fa1caf0c464e9b8567c0c0088ff51c321904133e04860da608f3c2d342c5c33fcb4ba1ffe05550dfe8b00458e62ce416ada13d0506a04fa072ba2c5c33fcb4c21ffe0a9f168aa37f91bfe87004380a6e000d5006aa06ab81ab40e54072c03990399c1cde073a039e01c381cdc86b2035e037181b8e06f6070381c240e1a0db6038601ae41b0e06e0036c02a785a600e5742c08b4b456622c70166e8e5e84ff82c5c2acc61fe080085a9454f8b48c103e8540054ba29d9172e084609710fff11e6210685a2e04ba4280027ec58e00730472f2285808a896360800aca80b530fff14028a0610c0286005602839790d500be702fc82fd80e54072c03990399c1cde073a039e01c381cdc86c206df0397d0b0004d116748395d59baacec565fa8f3113ee041a041b010640e628614028a82759132e925d0cf50400440fa1501644c311913fe0b170dfb218e05a7c2c3858b08b4f45a721aa0166c0dfe30e30fff1651ab2dc50308601430021aa00bf20bf60361036f81cbeacbf44fb827ec0e6287304230018500a2a28550203212a413ac8678433ca1928192e0caf032e1eea82002311909749bf64417818e0152e8ab70b4d040042d4a3ffc1bfc870043540355c0dec2c5806c381b801cdcaa041652012e90942082f02e0229fc54bc3ffd646410010b528fff054f8207d0a802c8943540a06158b00dff4380239b90d540d571502036d81b0e06e0054ba29d9172e04ba44fb884e508c01cc60b528a9f036d036f81bfc0a9742a6218050b920b0e14ed05a9462322a7c0c6487094354036f81bee0dfe054ba18050b922f9a08008867042f081f86232b16011fe85111631018c90bf205a01454015790a5c8c86453f827dc30cc10010b528a9f059b817c818ec8440040fa150010bcaf1a161c0b4f459b106882002b111500a8dfe435401af0207a8897073f83a580e9c0756075b03af8101e08f715f2ab4495fd06e000c02860045ed02f9c0bf20bf616028b044580608ee43ff03ff81ffe2c0e16020b05c1e748f1f474f83f180fbc07e005db0acd91a4c8694434b285950c94064d0328032bc0cf806820342832e80d000c9f02b001538080c9cd3045d08f6960aa17703a0c17704c16079403c92816881ea2aec30f2169a11dc86224503814100a0c079a43d12221808788cd62fd840f62ff63bda0f1c85dc1f3d0d4f46ab21ab90d500d5706af037f8f7a41001153e0897073f83a580e9c0756075b03af8101e08f715f5aaef95dd431190b40a95e554c2818430021aa00de40abb0b4d1bfd15e22a0151bfc8dff438021aa00d540d570384836d80e1806e003748af50169eab6057a70596577305a9462322a7c169e85a642d002c790c64843602f90144818ec855c054ba2e5853b42a7c578086a81552a818854f81ac02214166856c00b4e552b2b739552aa45854f8a0151bfc8dff4380a1aa00d5406ad06a781af00d8c0da606e30371c1c0e0709038681b200d9a06ec036c01bd0505c0a9e15af22598207a8e7f074b010010b528c46444b8227c08a2074e03ab03ad81d7c08f715baa149813ee09fb03a423a395706859a0319217e40b400c8642af2175430cc2a7c0b388ea7422a0305c0b5087fe02300877055d2a57a02b9214d00a6c95ee56e6088f56dd0c4642cd0ad800c6485a0169d0c46454f816711d4eaa030315017c8336a052e474721150182e237a159e2b4285870a0c83a843119569a063242d002d39207a8897073f83a580e9c0756054f83ad811ee074242ce22c39569c2cdc11fe8897073f83a580e9c0756075b03af80e84ab33566d097a028e2263909cc0499026c89bf833aa19d90c940c97065b819611ad416a10bb00bb60b692165445f906d82002728c519a0877020023ffc546e8897044f8114008a20e7f074b01d380eac0eb6075f0203c081408f7072b2aae1175c0c465402a37f91bfe87004380a1aa00d540d57035681b181b3c0da6037b01c241afe06c8037601c301b0e0e0e036c0ab440e84aaf702d3216800c64851202f90223c18ec897a030681830d6dc3119153e2ada44ff027e81d1c874842300ab7055d2063242ce21680161e2d3a0c448c6602cd03a9d08a8046c4657a19280cf00d3f0314a1854145c275a094c088f0e8b0c46454f8aaec0b388c6f0310a2c580ea0a7c151f70500156403119169e85a642d0018c90a24088f55450c46454f8aaec5406059c4297218a818de062044478147113be044a09730c464df6a1669432431191d0eaa3b1530a140038bc2a6803a829f0455548b0f0df6a2d3d0b40a9621d4eaa9602d325f45153e0dff435501ac4221416a50a5c851c554da18780c18145e09e505a9463b218810be00c2e0b8105a842d4a3119153e2a455501837f91bfe8700429721aa00d540d57028a036980db80dc606e381bd80d9a06ec070702a780b38862a0637866d4110c088f0310a18811d1c8745428e2168808a804d1061708d800b80854202e0815790b688be702e80997854f82c58169c8abb02212180153f41ac6188c874242ee01d41162c0b4e45a7a168054a2859a031921c250d500df706ff02aece2bc31191d4eaa04151f0a9151bfc870043540355c0e120e0e0de78632862322a7c503086014354018e01bae167213f421394230074885e3817900ea085dc0e850fff14cb81ca80e5807320733839bc0e74073c14e283979541a072e45d703ffc544a073553e0aa0f82d4a3119153e0b1605a722d3d0b4008ff4843a2cdc1aae0632437001c250d500df706ff0715d0c028ab705f3217242a543ffc51f61cd61ffe050002f20708838bc1ca407372a81051b4a7e60a1a8ebe188c8a9f0292818e83858859c435401bb1503086aa1bff05a8462323ffc11fea8a4424002438143e0a2602d321cc1167405a0022a018c946c007094354037dc1bfc07050e2ba180517ce0bf60dbda71001cbe85c10310213440b68861105cf817405394099754e6a32bd0c940649034681019117e2bfa355e046c445f9bf2828f028bc08dc90644b960caf8200216a5188c8fff054f8a6880e6a8bae1402a37f91bfe87004380a1aa00d540d5703568353c0d640dc606e381bd80df4070903860361c0db00a9e13e08a3ec0e5c8500047fa1444517014ba188c8b1605e382d39169ea80542d0037f911fe86a8059b904c8f718a31011dc85a9447fa120051a4286102d321658121c0b37059b0121051f4293c08fe0a18c51821087540c218050c008d57035402f9c17ec0bef0367037dc0b809c4002e50221851ba295914b3a1130089a044e03a0a3a190e8c846c424d028580cb09a62137705a854ad2249c0928077e077d21dc51dce877447732269808a8236009952948526d08ee43112281c0a080505028301f090f18879a43d4a1e892134849a022a019b91376864a0ceb08ee4311216440b2407de43d721fa139388534022a019281a2c2b7e0dec90ce4354017e41bee0dfe38af05a842d4aa18c219c28c10843aa0610c02860046ab81aa017ce0bf605f781b380dac0df702e0271000b8205ca04430a3745218078943c523cb80f280791478b2a36809a20454050b016d146c005d004cba14500a3c051511ca052e82d42a3680bb80fc603f003ce90f488fbb43d6216d1134c0454146a8174046c0052e428a09979305a82d82d42311914be053103a603de81f4c07d145d70a38815be8ade422a0303c1eac89fe0e2f014b9505087005460a355c18fe0e0e0c410d1650ee2192808bc0cb7208709fe09cb05a942e50946847721a5142ca864d022f174884fd084e508c01eda162c0bc705a722d3d44cc725e0d788d7b435f21aa01aae0d5e06ff037bc1c2e722e5184950e23f91b80500b0c4646ff21c050d5006ad038481bd00c648b370b4d28a8031922cdc0be40b4f463b218780c1805c045f78a2a8103e9a69024f04ba8258815042eb410010bf205a0051ba896820022a7c0a5ca89442fc81680146e060046ff21aa00d640dc606e382a780abc88470891040042d4aa1d4503086004300a1aa017ec0bef06bf01b080d980df70382871000c40a85942768277c0972896f420901728103e84a4420c0271908a404064324a8de0326410010b528dfe438021aa01aae0da6037b0361c50ca16a2025ca12e929c8081f4dc1851c8d35840082d0063282fc86e003004168050b6a8500a58a1aa01bfc5f4638441c6e207b051c430d21b511aae1c120c929c084325032bcd57c1aa06ff447f1187e0def4caf8b4f83ff03ff81ffe0fef44d7873983ff03ffc1c3c89af0e4d1c1e078ba27d878b423b90c448fff14170a0c90b220b260737a9fe90bb807924e9ba8338a1d857e93fda83194181cf48f7ca6d88ed0222fd0b2c21dc200416a10bb20bb70b6906f24e9a8de782d4a3119153e060154028a0610c7006a803660375c1bee059c45f322438090805ca09cb06f60384971983c4a1e2909a21da04693a1a5942ca8c97032803378193e040653f5820ec083827e4451d099782d4a31190c02860042f9017c40bf20bef031926fcc2e04543895441f91157e1cf30203214f0175c05dc0ed021e491a4e9d37064b818010d080be70ab10d26434a219280c9a0caf065d07b90f1e49d484f40842613db89f4110ae1a614e9b81aa51aac86ae430021aa81aae0d5e06b3038580df017190d44844983a081e500f240e274f8904180893065c465d2325c0c9a06790673013604e7c13e80b0c1da0469321a510d2c864a032681940195e0cba064f87b90a63c13d04f6807924f2b08ee44fd870791ebe07ae03a3038b80b0c1da050b2a34990d288696445d819280c9a06500657832e8193e702611dca6d713c589e4109e8279544fd870791ebe074607172708847721d040f280e2713850f1693b408dd00e82079413c50f1684bda74c83c4a8efc10fe087e0443018012f4c0be703c5213e80b0c1da046932349d0d28869643250325c0c9a06500657833781974066a064f87b9012ec14b90236a10190830083b0df5a145026649b6046e4274c021e03a181e7c0715027d016183b408d26434a21a590c94064d0328032bc19740c9f0f72052e4298c767e0b528c4645eb81e550f6089fb3a7f08ee539e210e008740e274391038b913f61d3f45ed01768175e1da04dbc0349921b013061ffc2727137ca1d051d5e874644fd89b600ea284fa02c30768108780abf0ed4a34990a8c05440325047380d0478960b50862242f4017a40bd40bd605ab01e511ebe89fb136c01f9909f40586021e02218157e27110f0ba15104568907e0ab3053c02aca341d0c940cc7066b89180260c27d81e2e9da042c3034990d2886964325019340ca00caf065d0327c3dc814b90236a6ef0f72c23b94a4004fa02ed076810b0c0d26434a21a590c94064d0328032bc198e0cd7065d019a8193e26e1049d06bbd10f408f64d328406820022f680c028dfe43540353c0d781cf4420c103b8a871e478477218890b200b2603f701e490f5c89fb0e9fa768117b40d26421e019280d040aa742a28aa6831127681182e0d26434a219280c9a069c06a381a844d660c3b4309018a5165c82820f1c9efb1d9d0e274f7d87108bfd06229357a11504d4e963611dc85a843112981d08740bd6131289a9908348f324c6e88a711e62106008320836132d21928198e0cd7067b834b848c02689432e232e91976865e464b81934193c0650066f01a5019ac0d4604bba13444c50984a11dc8c46447b299bd147604d104bba19a5192e0661048b22ce84ce808ff435e21aa00de40dfe02d3218050c70424e0800843e02430207d31a8169a0c44a66304bba3359193c06a2021e0130917bc0629464381464292416a10ffc0a2f02922321c36fc85ce05dd21709309c23b9196e06600334019b811ec897745178245909a20997459d02f9c0c008701484a01ab4e2c431190f2487de43d7227ec4856959f0e9fa74dc470c9bdf0ddd81801146c08ff431921218087c8f4e4c4a08d74657a19610c940c970334019b81a4c0d3f0332019b012ee84d11309a188917bc1ac34c23051e029107b91196e865c465d232ed0c940c97032683278198e0cd7066f01a5019ac09775308891800878130a0b5085c202da217380ba00886132f05a84311216c80c4a7ec211dc862252f2a16400b220592071f03e980fdc079252f481f7947e025f703d7227ed261c16a108a80c1712b9a15c10c94068c4346834980ca021a80677816d10b8813824a4a9c9c4e062192868b49671119c0465020d097384bba8e275292a5c892e9294940f1c045e0a5ca19250c98864a0326832f8197496aa479885a843ff03ffd279416a10ffc0fff12e30972049e48f32080823f01c7508ee429a02a384b688404021c021d81c4e87220230038bd3b4089f70693274fd0c940bda0341055292d2a1928197c0d1612d3810190c98864d065d0117811dc88f651c0a40182d4214c4e06416a10c9206710a5ca14c408c004d90e062616120b416a14a56845412c7295150a62071a0e06234591a2e864a064b832dc0cb095d24aa405a843ff095e8182e25734325032dc0ce21ee4046ba1961192e0676120b2138109b285c412b3a17405dd434b90d30864a064f032dc0cb41ee411af05a843ff032bc0cea0d2e034e0235d09c08a4702e2030ed173c2eea0b5087fe0657a19610cb48cb643250325c193c0650033c019d80d300d3e060b813810b880bba45cf02759147c30ee1ffe0401071d210a947c68c170653a1850193c065a034f0235d148e30ee4a6287220ed02305c1a4c8d27434aa1928192e0c9e0657819d40d38067906738235d137c8a47028f08fd026cc52e50c929c08432501230195e235e49f0250a529281e501c4e078e4a41251e44fd83d581ebe0e2e0ed0242dca5cc567c2fe01d3f4e9b82f680c00843c0443023fd17ce0485029721450133e233507a381c581e9c05da0f1694b983d623c7d13f6159f0bf8074fd3a6e0bda0300210f0110c08ff45f38287c0a5c851404cf88cd43d2416a10ffc0fff0543893c1100c05ac05afa3e79269093800f280e27078b293a113ec24dc1e2f24e152000901111ae88370657a19292234917c78bc930d13f61c1e4717090000c282404446ba20d8195e864a0338819e009b013aa11dc86224453811a04966a4c344fd870791ebe0e2e030a08f3108320836041ba4a691c32567c48509d37028d023fd09cc1bbb030021218087c23e302d328f3115760418362b08ee431121e501c4e0f1651e62106008320836041b892241e2e861412482325c0cb806720350023d909b005160275219e10cf48cf64325019340ca0069c033101a40122c857e459f015b0a97c19e40d1c0d3a04eb215f9147c056c187708ee44fb010f048d4864a065b823d948e40601430022f6817ce247303c526dc0456a984902fd0223c216a1c83083a05a68517a33586ff28e2d0d50051a06a781ac80d78103d08930cc7066b89180098284be45ed013440c02878a428d238b922385a882d428f3108320836041b891190c940caf06638335c11ae851e029107b910cb88c97066f013200f14851a11c58180517b4097e42e2093a865b81a341a4c0d3f0f720235d0cb08c97065f810f121dc1344265423b90b508622518ba90040b840bde047b216d10c528b9e059f0afe86578335c11ae8522097d09fb48510400520a8798862328e192b3e1d370300223fd133e0641021f014711b4c8da7435401aa81b7c11400354840f48ce4305c4df48efc10fc087f0300a1801103e898606a7a35590d5c86a806ab835781b1e06d1070b01be0d69c900011ae91fe195f0b2f09050a47028f07b91196e865c465d21928192e064d034e019e419cc0614061da13a5182e1362083423ec023008f8d1e6416a10ffc0fff02d6816c008548bba432a2194034cc23b9087004390713a38bd13ee23864e9b88dd13a7e8514028d0180117b4071645f3a33582f80169920520abb02d0a12e52d501bba23fc0fff0653042a82d42235d195e865843250325c476e867602e202e18270437f92116430a1774851e0f72217400cb8981813ad05a8468701a341a4c05b4456721a883c9227dc3dc421e91cb423b90c448438023c8389d13ee09fb0717a38b9182e0460030a0115008d88caf465b289ed0c94065005ef034fc1a7c062946438c3b82468229d1bfc3c5d13ec0f16460b8115046f4046e426ca273888f119c8380a1ab40db0052e4242906a821b0567c2fe0052e424288ff8477221e880dc2cbc08dc8482432c2325c65fc19c519cc864a0326832bc19748d6a1c4e87154acf90c28477218890c928c96432621928192e064d034e01a380d420c3b4643819100c52859102c9057c8337233790c940c970657819703dc811ba11dc86224623211e8140e05040282814180e300776062381f0909f42330445f811801ecea32a03c6210d813ee1bdf0e9b874fd2fe0060045ed02f9c456a043c044301e89466a079a42f901318e2cc13442134914109810c3b42bd05719158a109845be22f81194a2138176c8b660b50878c4e9b874fd2b3e060045ed02f9c087808861186043080f34a317464b88c4d0b540b9e459d05a8433608ad10b8813060b5287fe066f034bc177485c1084d21f9822a026f90cea8676467721928192e064d0337019600cda08d7429101300132c079a43d1221fc088c05f8357d22ed03c6227ec13ee07a947b3a11500c2809be4274a426433ac2138096804b5020321925192c864a064b819d40cf204de04e781ea513ec3d9e0b508b86116a28a9c0f18884e02032327d0ca0069602ec104b82d42305c186e22ce42ec0213885cc16a10ffc078c4e9b874fd2b3e060045ed02f9c087810c2044301e6945688c97066f019e41a5e04e905dd23d9d0ba01bdf026601e8936e06a260cc8066c049d04c182d42898d173c05ce02e8089a04514a2a65153a267832010b584fd907582ec01e313a6e1d3f4acf8180117b4043c0861022180f34a2904657a19280cdc06780266013a40f448f674db806f7cd44c11b508d8852202b60130122ea86a244e405d803c6274fd2b3e0bda021e043080f34a27b0236a291c0a440c3b49b904c0832c232d9192e06500336034f809808a4618771a63137d05d803c6227ec13ee07a947b3a115009d2846c4d760678821b017603c642c3842e28b3643ab05a85126011b5195e865843250325c1a4c066c0825a17080b880b8610fb81ea5176c078c421b027ec2b3e043c0861013043cd416a10ffc0a470291088300b688d264693a1a510d2c864a064b819340ca00caf06670335c0d040685069701a680d380652066f01a380d000c9f023622ee908a807a94203288804448856c02b6815b8186e20ef485e057e861da18501ece89f6443707fe05efa10f044328967097d221344b382218107c84c8029f01e89111e1f0612fc04b643cd22538143c07a2428d210f82d4216a50b8205c202e202e1843e8864a0337087dc0f528bb603c6227ec3a6e060045f382218132c07a24db818d3822a0137934c611b219ae0675034e025f809bc079a43d4a311918768bb6030a01e31383c0f67421b06bf53a7e9bdf051b017c83194859442ae875a1a1ca1630d110d16468ba1928192e0cb7032c215f90af21d28cab823fd34d0630211dc85a850d3811b5195e8658432ca32d90c940c970326819400c920cb7067f834380d1a0d3f068301a480d480686069f023d9159c21a802da22e1c0b8421af057d283850c448ffe10d50599831121678167c20ef4314a18d418ce862a431816a20b508a47029007b91196e865c465d232ed0cbc864a064b81934193c0650034101a140d22069c06a381a380c980688034083518159c218a02da22e78173e15fa0b508c4647ff02e1c0b840b8610b5a16580b328c6610b8a2c38176c0c3b430a01e451ede843604fb874dc37be1bbb0300218c90c80169a169e86f243540353c0dec1a683e3906225077a18d80c528b3b0cae0afa869321a510c94064d0657832e83dc811b61df48b0e0cab869a036c418c00f8e1c6f82d421ff8426ca13944930249c092a05ad02d8080c008da8caf432c219690c940c97064f019e00cec0ccf034c02ee9096c8a3b051f8273c0eea89f603ba211504ddc16a10c44a132401305a843112816d411c20d042d502e1c0b840b861087011b508d88a47029007b910ad40cb7432e232e91976865e43250325c0c9a0c9e032801a080d0a0d470347019300d020d461070883bd0c6c0629459d8184857f44084297423b90c448caf432c219650c940c97032681924196e0660067d033fc0d1a0d3f0353034180d4806860f72023d941b420eb50760101941de8887048b228e8147c051936ff07fe07ff03ffd06e47f683114188915fca0e14597018a50a320916441d029f9155e6d2a0ffc0ffe07ff810190a7c056002a70550831121ff81ffc0fff02cf02cf80ac0054e0314a2cb82a8423b90b50862243ff03ff81ffe20ad42b4815b015ac046c4657a19610cb2864a064b81934196e0cff0346834981a7e0d060343023d90b688b9e05cf82bf90b3c0b3e02b0015380c5286340aa105a8504f811b5148e1ee4465ba32e90c94064d034e01a500b688b9e18770bde0c6d08ee42d4232bd0c9406490328832dc0d1a0d26047b216d1173c05d005cf82bf90912083e080d08ee42d421ff81ffe09260493816b40b6020300236a32bd0cb0865a465b21928192e0c9e0328032dc0cc00cff069f819541a0c0d36066781a601a7c08f645dd212d9134c0a46051d821ec40ce0c3b42bc8221848b418890ffc0569030402b580c528bdf059f02a9d0aa889164557054e8477216a10c4487fe1004a2498124e04950201016b40b6020300236a32bd0cb48cb64325032780ca00cb7033c033e80d1a0d3f066781a601a7c08f645dd212d9148c0a3b04e781dd540648c370304015f915f68629459f8a7e90142184861dc1ff80a441ee4465ba1928199c0d2e025b0bba831121ff8195e8658432d21928192e0c9e069f8345c0d480ccf034c018a517748b2e025b215c1134c0a3f0269011501dcc86364773a1dd1143c0bda028d0180537a214ba11dc85a8431127f61173c1feb4657a19610c940c970324832dc0cc0068d0693034fc1a2e1ee4047b216d1170e0b86056f22cb8080c8629463d018f0122c883a15f505a84311211b53dc88cb7465d219790c94064d0328034580d280d4602da22e1c170c0ade459701848314c16a13f8c046d452387b91196e865c465d21928192e064d034e01a380d28057e45cf816d1170c30ee11dc85a84311232bd0cb0864a064b832dc0d1a0d26069f8345c11ec857e457da2e7c167c05b44314a2e1c170c0b2e15bd08ee42d4218890ffc0ffe07ff82d980c040c060603818100c0a06260627039380e500ebe078781f341f6e07f403fe02d5c16bc062407fd21fe10e7886480248826bc0acc1eff07e327c0509f41e550f95a2c381fae9f6d0fb807cd93ee4046d4657a32d90c940650065b819b819f4068d069b834f811ec857e4e86a167809140a460f870a7e8477222fcf9bc229c165e1f4708dd1f66420d011943e728b2f02b8247f868b423b90ffc1f4a0fa227d490c940d2e05dd22138080c8c9643262325c0c9a0cfb0347032e80afc88f642cf0a7e8477232dc19f4068d047b215f90b3c083714fd08a705978235d0ae08658464b8d1783ff07cd93e720afb4346a1a390c940c970697032583e042eea11dc841a022f101b847727cbc11ec8cb74325032bc3e0a11b6355e845e0657a47e857dc311932ae1a680db107c70169c8b4f484a018050c008638032006a190c6490b31b7d040042d4a1bc91bce86f44e4a01aa01aae06ad036e01b800e02184548d0060083ff022fc0afc853e041d010781f9e85f604cb9ca5865d219340c986ee6109c101a1dbe8b1734791efa076fa7bec0bb83cba08685f3e09f47b7634c28d5643572355c1abc0e16385b065c465d2325c0c9a0cde0326010191076041c132f08ee4f72011b908da88a6045d88f68e4508ee8280074dc38441c6e0d30869f047fc17701e5c9e550f4c01ec913f61d370e9fa180117b41e9e0f5ea32bd0cb08cb643250325c0ca006490334019900cd80d3e049d030ed0a421ec14f5e1a618acf810f021841aef0f411eb4298f0d5643572355c1abc0e16037c05c643c663f3e11dc864c4326832e83d389a6146ab21ab91aae0d5e070b01be02e321ea203d02785d3c709a6530170c464d7ea17c80c8218ca084c14b94acf810f021841e380f411e8a0f2ca151029728649464b21928192e06750f20a1a38142c09be4232857e8200223b9195e8658465b279480c940c97032803ddd0c920cb70337019d81a7c09f70203230ed3a6e0418051f01484148c060044df2137917ce08a6024c823d93cd01a61040fa5f8c81d4353d1aac86ae43540355c1abc06c2070b01be012de9a890b8c812941e9e9aa11f9f08ee423722298298c729a11dc848c02469e448657a32d90c9406500324819e01a7c0406461da22f8147c13a63a6e060042fc96b48523823d937fc7436198e0675034e012703aa830ee11dc9a6502372229847b419253c5a864a029081a70e86c10190a7814c6445f832bd23f415fa0c92864c432501934198e0cd70335024e8d77c74dc3a7e860045ed02f9c110c0554455b21658167405a643792568c6f3c5cc82d3416a10c4487fe07ff876a43be685e902f50313c0c5007fa439d21f991e7c89af055f878103b5405dc0f2908ee443d010190c928c96432621928192e064d065781a10197408f64246011b50910090f0ab508ee42d4218890ffc0ffe07ff873d10c040626062701ca01d7c0f0f03e683edc0fe807fc05ab82d781ff487f8439e21e810c90056604d782eb80bb81cf74ece221e8080c8649464b21931193e864a064b819340ca00caf066b81a701974066a034b0743511ec8a3e029082918148e046d422e022ec121e0f7744fb8754d3a6e0bda030022f9c3692097707a7a25f9095a05f8028d0126412de96a839d309663b3f08ee4226011340eb20ebb0236232bd0c940d2608e505a88ece01e801e7c73d20b5086224e95a17a017b405ee0eb3a12640b50862243ff03ff81ffe1d6c4603818140e500ebe078783edc1ff487f8439e219200acc0bae0300a74fd1bfc870044fb81aa01aae0f7746a78361c34c20406425c21925192c84a503250325c0d3806790e86a28f8274410190b508c9f432802ebcb02416a10c4484064324a327d0c940650033a81a700d2c1d484ea9a27ec175e05b44603018143a1a87b2429084de82d4274390ffc0ffe039403af81e1e0fb707fd21fe10c90751a1ffe073c39e705a843ff02eb8175e05b447fd215980c028dfe438021aa01aae0d4f06c386984a5f437f90e0086a806ab8353c0dec0d870d30950883ff03ffc1c3c85660e4d1d090d9f816a10c449d1d45eb06ce009828a3f12ff0ffe36690d7b4acfa355c1aac69860b5084064324a1931193e864a03268194019ae069c033501a5835de85210e8691ca85d785b482d421889180c0c0718771cfe42469d06853b8a8f8203219250c9405da06578331c08dc88a612751cfb47c703e5ce7a473b823fc08ee46579ca683a081e501e5c040642d42327d0ca00baf02ed160483f222afcda3416a50ba405d40c0105a9462321af00d8c06c906cb036780dec0709047fa12f009a084f042e0217e809b48632450f818380be071260d541b36167618a611dc887a0246811b9090208a7053705518200216a5188c8fff054f83ab80fe008fa062b81ce11f7c9b534379237991bce86f4435401aa81aae06ad06a781b700dec06b1037e01b800e021a6808200715d0c02844245f322038082a05b5054ba2ae854346abc80dc223c7a7c2c3ce38c1bc90de886a8035681bd80e12070139170649034681019117e0a7a15f505a0059b995e86a7903d8d9886f283ff03ffc1cdc9a531fad07fe07ff81fc934a61ce223f85c660918048d11ed0a9f0358035bc0de4156608850c464379237990de886f5435401aa80d5a0d5e035e01c240df80701036c823fd0c649c57450f92768de3071b821182d3e0d788d7b435f21aa01aae0d5e06ff01c141bde0e172c4f07fe07ff03ffc0f3c8e5e42b30f3f836b236bd37861b622aca11d20d50367a362e14ba0de8169a213005a9454f90c18623216850c649b161bbd0c4646ff21c050d5006ad037701b60a3dc14b90dac8dae435401aa80d78070c047fa2cdc63b416a5188c8a9f23911c33080107fe07ff8404d0c900e16473ba3b791aae0d562115042d0219081f827e0140409fc09ff327306f82e330c46454f81b581bae0dfe0297216710c72180634c2902325510d4f4354037f82130697a13ee09fb0f5107fe07ff8705c1cee85610e6d07fe02b3015887e741ff81ffe072e42b3079683ff03ffc0fe285661cdf0534022a0305c2b8c6ef047b423b90c92864c432501934195e0cba047b21234114c235e2d6e32de0de486f4435401ab40dec0709038097e68623218c92d68983a1c2d0fff020321115192c8c970cad0b0f0de30b4e820022a7c103e8d4f435401ac00dac1bb8088504ba425ca1280127e40a60e128e1643540355c0d840d5606f794e4829721aa036b417d0167631ee0dec06c429c91af30a5d06d84356870186378621883486c2864b21939192e0c9e034701a24d72c6ea423ac1bc91bce86f443540355c0d5a06f60384838380e02589e09ec6bae0de494e91bcf08bf080d0a1e0a5d0c97068b8572837b0542125501b0842e0893a86b7a1ae90d5006ad06a781bd80d885f5a20d235be1ade86ba435401ab40dec06c40954012e90972849e049f1b0e86b7a1ae50d500d57037b01c0025502ffa188c84ad025ca1b091b0e86a806ab836581b3c070906d7813c10c64852e428804da82d4a31190c7c0ba617ef04a104af05c0883506018d988dfe831b06298311228f80c886cde188c8a9f031c8be682d4216d112748d2643250cc78da80400847fa10f8d71410010dec8def437c21aa01aae0d5e036b035ec1c2c06ae080981118336440ee0dec8def43540355c0de40e1608099052866ba41d826544360261416a50ffc05c0495402efc3f143119164e05940b4d0846089307fe02b3015903f141001087c6c4e190e31ee0cca0cde025609978477218890b200b2603aa02a9923fc1a0a11dc86224503814180e92079a4260a47f866bc265d0c52994719bd06820348816642aa41aa0a58c1ff81ffc0fee09540fef82d085a6832686a18200216a5188c87fe02f6018c00c620ff642b302ffd1bfe86aa06bf810502184129208008a9f020a0261c221428d831941aa838546c482004231c47342118103e84494354a1aa86b3410010b528d4f037b0207d096217020b528a9f0361236191b0e86a803550355c0dec06fc03801af2850f024ec0a5c86d646d7a1aa01aae0d4f06c38698425d441dc6d7c2f980b808bee17fd04c24260a13444bbc1928657c123408da88be080d1ac142468229823742b382bf411d908b023fe088c207e1aae35ee0c5284064350a193432641aa037b4251c4c7422dc23b428dc31941001120c043e0cfe88e6823817a482d4a31192c2a06014c6e017c8c1bc404d11fe8e1746af06be82002353ca89c10010df08d5e03571513828c0629880e0400847721a51355a41b63096040042d4a1701208005f1043f0207d1a9e8d5643540355c1bfc0e1608098601824601178236c6aa90c9a048c2e910d26434a219280c9a0caf065d011b51174405e142c6a820888265e0934130a0b529a8b0c03040042d4a36f91b7e86e2435401aa81abc06b20384835fc0d8a1a890b8c821fc087c04494423012e10b941292188c984902fd0632888705a9820021bd90df086a806af036f80d5c054c421f187e8200217900a001a5e030021805087c081f4423012e50d8486c4435401ab40dec0709070792a48c9aa20fc200410402004100108580431103f08ba0246046d832c2325c33b4100110ae0430103f0d4f46ab21ab90d500d5706af01c141c2c06f82c4f087f17cd064d0d4b0c4645d7068f111fc0a0e050783a5c0f92047c0cfc06915086804350c68878d820025fdd12cc1a3e029721b59335e36be09f80501325b0c464d0b22c9c0b280595075701fc011f40c5705a7a67e00de48de646f3a1bd133c286a803550355c0d5a0a4f04ff814041a9e06c6037b01ac40d900db606e701c080dc0070107932177021140fbe4cd4180a86232682433f8908a46a7a35590d500d570379037f8169c8b4f484c194a82002227c08a00eb70ceaa26dc332899fe0473a10d40bb81d4232e8311a118c207e2f9e19480cec21404c6843119153e04fe0cf082d39169e85940ceca11f00c5819b2436b236b91b5e86a803550355c1a9e06ec035c842280b38845a08ed040043792379d0d500d5706a781ae4211466ae3290192e08450586c47fc1001188c889f02280114411f6047e075b83a3909fc047446b7a1ae10d7286a803550355c0ddc0709036681bf01b5e0de7038002d39169e99b50319219080b40052e450f17328623218e818de271a188c8a0e0507852e83540355c1a9e06b9023b211d5104e665a080099a24820042f90a98841530fd0400454f8665d104e081f4cb601109088c057544bd063703084638ccb4c108840fc10d0bfbc1001113e0450047d83adc081408f703a1227fc08681428023b235bd0d7086b9435d21aa00d540d57035681ac80dec07090369036bc0d8812a80b0a85c640a5c84b94266844986b7a1ae50d500d5703848379c0e001084169d05a9454f8446429d416a5153e0b4f46f321aa81b6c0dce0577215d9172c14ea1aae421e21281098216b053e080d094f080d040042170219840fc31191a9e8d56435721aa01aae0d5e0379037f80df00b4e45a7a4100210e86400c011942328d0c970d410486169f054c454b22e3853b41bc91bce86a806ab8353c0d72108a0ab202418473c64b53268044a2ceb0c970cb90410103f040047ff810d4085c0866073310ea8c250d568200216a1188c87fe07ff03ffc31a08eee03df01f190f900f9643e6818b81ccc878d43d521ed131a40bae02ee01760176c07c042da234991a4e864a064b8335c19bc1900444301118108e0f4642a621348094c051504cba1b8117ce0d57038006008200210f031ea081f46a7a1aa01b7c06f202a622d390ab8639608008415043f041801e6c8601450b0269809340bda09850dbe0379037f8152c8b4f42ba1140883986a9833c09d68200216a531b084150577a17200b8c18060b5285f10300a2e3c4c741001153e061009528aef8c0c8d4f82fc05c0858b817703e041ff8319a96011fed07fe07ff062ec1fde87964c62a2c5c0bb81f8a0ffc0bae02ee01f8911fe8400435e261850d500dbe225505a9462323ff81ffe188643030303816dc05ba062b018b40ff28e7a4c4e22c5c312e0400447fa44090d788d7a46bda1aa00d540d5706b7837781aac08e742d0a209ca4d423fd0d7886a806fb02f38c0b41001153e08df047fa1af11af686a806ab81b981bae06f206ab02d3d0844059c440fa1054577c3ff81ffe1844039ca1cb92e4c8b170834987c8423881f886c854c8379037f830e22d3a188c8d7b435f2355c1abc0def070b84100c31c311911fe8d7a46bda1af90d540d5706af037781bde0e170820018012e3240aa20e21806105c207e080086bc46bda1aa01aae0dbe06ab01535082a207e0d18865019df0622464b21931192e064d06a701a840c528a2e06438309863dc37bd1aae41ba0b5286004300a17e093c441002a643ff830340f2742ee03ff81f7e88ff4c1aa35ed20808d571bdf05f202f8818c917dc1702080085a9447fa1af11af48d7b435f21aa00d540d5706af01b681b7c0dcf06ff036e81bde0e17030025c64227e974708a0058a9152e880e05d38a8685d71817835406f2864b86798834831191bfc06004300a435d0c800abb047fa16851af486aa1bbd087a11ed0b1705a7237991bce86f443550355c0d5a0db6037001c04223c1536150c8ba70c010b2f2ff305dc0ee30c872a5d0c17022a8572862322838141e07ce03c6a27fc0a5c86d64ad18daf825489d6883b84b986bda1af91aae0d5e06f78385c25505c6613dc17de0e6306bc46bda1aa01aae06c22fb11068435401b0811fe8d7b46ab835581bde12a829c906d606eb81bc82c2214ba157618022f5a100213fe580e08008c46454f813f811fe95ab0a5681af11af486be435401aa81abc06b006b781b581bae06f206ef0385c11cc88270221228780a5c97b2431501908b00431190c6485a102f9047e4300c23fd0d7886a8035a035bc11cc8827116f0400422310ea823e012002e0084f4027e013f813fe0501052b05c142e56887f0b92822180878043e024303ff82f1a977707af22c5c0bb81eb211dc85a847ff03cb81c4e074103c601e480ee2078e03ca03c9d0f208b17078fa29dc2ef008f6465d219340d28472a0b3c4f42080088ee42d421770176c05d80ba28207d088c17130bb022c5c1c740e9f07cf01f781efe0fc603db23ce90fc017530f49064d2e9108ee42d423ff80fec07f8039003abc0f8a07d607ed01e790f4c87b942da22858134c049a028a812980c28069449bf2193408c20cba11ed0ffe02c4173387ff0353d0d5286ae435401aa81abc06da06df0373c0de40df706ff037780df0173202d3058a90b143efe0b528c46454f816850c5406402183064a196f0ffe07ff81ce50e5c8b1702ee07358200222382a1c043e040fa353d1aac86a806ab837f81c2c0bae02d4a31190c02860045f7817e493cc16a1124c0927024a01dc50ee88775477323b9d134c0a16028a812f9228213221ffc07f94797a2c5c0bb83f1e188c8fff0b24a1630162e06480b79218b41cf494ad0aa62592d0d5006ee0b43040042d4a3ffc153e169f4a5681cd52d74164f43540353c0d640d9606cf036980db80dc606e38381c0e12070d054f05b510bf2055e4423811210a848a3702ea8c868200231190c648a26059b816991bce86f546ab835780d7206d90473214b9115c08af040fa13682d8008470abd040045fb02fbc0a388618042304f282d005ad92c941bda0c941a722d4a16a742d4a311925500601430022fbc0b8085f002e5018c909748709435406c287ff967389b8867683802355c0d72506a255004b94a721499862325a382d048dfe438021c050d500d57035681bb80d7206d8037a02399090811744a3d05a6862321bd91bdc86a80355035bc0dac164f46ef023990b42864222e90c464b3925531120c04850354023990ddc06b942d0a355c0c840daf0a5d0fff039aa1770397431191ffe164b039aa17700e5c92a803002593d0d500d4f06d30597411cc86b946ab836bc1bce05a64843a243893b43119090805a646f3a1bd51aae0d5e06c381b64097294e408ba213380c8214721ade06f20473212102d3447950d5055321ffc0fff03fc81ce52c0615ab0a56855312a460f27421f024180d5008e6438481ae10d748d7646bba404c0d5406ad06af0357c1b6c06e10384037582c4e162a42c51620888f016352080467223f806014952060087ff0587c295a113f02ee0fbf8ab2224181a9e949b08ed0400435e21aa01ade0475421115b582d4a31190c0296090c010c46454f82d392c04169a132e8406466f2325c64b418e40c648a2745f7017c42e041a582da42598affc18e8867c41a884c416702d3410012b5615d50a91857792be086a8035a035bc2a9814790473211d5104e0588116f07fe035e01c242026152d457f82c5c2bc0078403ec81fc41fec07e24a568569514ee3f3a213014ad2a5507fe07ff03fb81fde959f047fa55310d50142b2a1105a943ff03ff82b7210130ade83fb81fde959f047fa55911a9e86ae4354035780d8406f80954012e9097286014300217280ba817020ffc15ad07fb02eb8a894385d2abe0d5e035f08ff820021af11af686a806ab835bc1aac14a208ed0648084c151d86ff250a10d500d4f035e0559047fc55692a3a566e0d500d57037b0361ca84435ed29888d5706f792a88200216a5188c87fe03fd055b10d788d7a46bda1af9298886a803550355c1abc0d6f036101b300da206d60379037d81adc0d56070b8559020260422040fa231d08280827043f025b908ec84ee04ef017480b18052e42f3217182a0a89c7059d0289d0c74169a11fe955f08098558d0d500d4f2ac9047642420b4f8aad84008379012180b4c8b3a2a0b0400470b2355c1aac04222a2707fe0a14052b4291815230a9503fe80e4a075c03e501fe80f628fce45d7154b86b7941a83ff0531028d208ff47bb2120009ea153f023aa54b51ade90b32027062243ff016201fac9505430a0305c1676059e0848232dd0cbc864a032801a701a8c0c3b43220629823aa1ae51aae4b2a0c9012a80a3484fdc0c0290d74354125c837b237bd0d500d5706b7835eca0dc1001084415124954237bd0df08d5706af035ec0d5c40ee087c207e29881469047fa10f8894c37bd0df08d5706af035ec0d5c40f6255004b9481804ba83ff03ff81ff40ffb039281c980eb80eba03c283e580fb407f207fb03fbd29b61e5a0b508c9643272327d192e0c9e032801a380d1206960567016d1184e15f20d500d5706a781bd81b0e040042d4a12e5097484b004af817010942207e08c052620b5087fe0a5c03b7909f405da05d7816d11a4c8694434b219280c9a06500657832e8193e14bc084821234080c884f045f846d835e235ed0d500d57036103558097290390975045e0246011b5109e101a13fe525e0c240c270314a16d10d42864d0d290d4f035e103d825ca1090463c1001111c14a1047fa1af11af686a806ab835bc1aac08e64413881f8200210f8120c081f44732353d0d5035be111c207e095c14720c28512e0ffc0bae02ed02ebc28d20f76430a050ec15fc9419023104068623251e50d500d4f035e01bb80e1208ff48098287c115e08e6435ca355c1b5e103d08f2a14b90c84168608008a9f0358035bc0d8408e644830209c11fe844246bda24ec1aae096e46ab0211840fc5190287a944a435401620878c1001118c145d43540353c0d7840ee0960170208008a9f035801b080dac04ba425ca10502052903944ef024f81aac844246ab812141c2c10130a5d143b15fd04004a1ea1aa00d680d6f036102399097484b944830209c116e84a0205306bc081d143289e485a883ff050d909ac09af0f2d07fe07ff839dd135c1cba08008d4f035e0207d11fe895f025ca1b110d5a06ba2835040043802355c0d7208e6444f821dc1bfc870043540355c0d7806b9047fa2418473416a10c448c96464fa325c0ca0068e034b015f10c0816d208008c464300a18010c8005a1483a01bb91bbc86f0431921aa00d5406ad031c835bc0dac0d7a06b3814b911fe899f0483046e8224c31190c02860043200168520e806ee4378a18c90d500d5e031c81b580daa052e44cf851c827a013f009fc09ff028081498266a1370458b84ef9157e0a7709eb817700ee2079427a105a8452f81e390f6a86140230814589e3c16a10bb80f2e078ba185008c20afe48e6068e85970629857f21a350d20864a0328019f819ec0a8f425a09d687cf03bd80fc00ef707e301ed90f588f1f4230814580c2805a9462322a7c087813744354037d81bee088609ab82bf914f61395047fa35e90d5406ca06ef016850c54064005ffa18010b8a0bce45f32174812f609860268133d82002311910fe043e079d22858093409a609bf21294094c07a442230207d0d528d5643550355c0d940dde06c70168509784d6e0b5089d6433c219e50c940c97066b8349c098485c20b690c464377133e83362325c69d410010b528c46498704d11125c092f040b02ddc0ee48a8602ee03bdd25a2935a435401ac80d9206ee0224a16850c8013420de41140498c104f82d421a350d1c8d1e434821928192e064d032801a701a4e0662067b0245913ac8a470254030ed182c16d2188c92d8047fa35e90d540dde083805a1877b01f800f6c8f1f43d22185008c2051625c50aff044304c38265a113f02c103bd80fc04c22080085a9440b02ddc150c058202c003bdd1df692d1498c023fd209e890603792379d0d500d57035b01ae4118e239e0d788d7a435401aa81ade06f206b702d3d118e057411cf06dc46dd21aa00d5406f206bd104f82d4a3119153e113f096c01ed91e3e88ff42c00185008c20516035e235e91af68fbb435401aa81aae06f206fb81b281bbc0def05a7a16850b34064005ffa18010b8a05c045f32174812f60986026801e9109a404a604eb219e50cf48c970326819a419be0976099109060243010f8169e912906f3a4764473c2c5c152c8dbe437021aa01aae06bc06f3904f862322a7c256c86bc46bd21aa00d5406b006b781b581bbc047642d0a24180c800642022122ffd098c14ba11fe92ac209f11b70954a29780ef207d807db847447cfc2d391bce8d57035c90f2895111d782d4a2ef80bc41702082a14ea0b5291c6188d040042d4a4a2109240496049701de81e0e0f0f077ba2afc14ee128a08e7047ed0d5006bc047fa17700ee4896e46c3a355c1bce476213fe05dc0ee50bae0300a180117b410d745f381aa00d7806e4037b01c2411fe8acf09068491c93ac18c90be017020c6486410a5d1269455f8177024e0925c0f29088608f2a2ad913fe077103c703cb88e7416a51f3c0ef603f003f181f768580092d817012444925c02ec0f1f83268cdf84ff91e58623217e017dc07a44319217c81e7484d108f2a10f009f804fe04ff81ed90f588f1f423081850142c049a22ef05a842d4a31190a600a77053d83bd80fc00fc607dda48880b8085f805f701e910c648a2f02f903ce909a211e5421e013d009f804fe04ff81ed90f588f1f423081850142c049a02530130913ac909919af05a84311231190b8205f002f8816d10c648f3a469321a5118ee064a03268351c0d4206294597018200c88050e0c6d05a94623243990b100b36022c01724169c85c046f322fb80d54063246e7031b8577419280c92101a237216a621ae41ee0c941a360b528c4648f2a1aa00dac06f2086b8169917fe84860849a18e80ba208ff4315014b91af4899f035501bf85fbc10011a9e06bc047fa2418087c0486040fa169908440de744732355c35cc12182d343ff80fec07f803c081f581f7e8abf053b841f50b508684464b8349c175e05da0b690c6e02e40be688e001701174c0bee0310231b8319416a5188c85c802f8018810c7c18ca0844239a0bc00bbb0b81040042d4a3ff82204078207d7044fd0b14117208c9a1aa01b7c119e047fa35e91af686aa06ab836e81bde1040030022a5d174e0847150d043e05d7010010b528600454ba2e9c108e081f454324310354c10011ffc0d4f035e01bd811fe90400300a180117b40be7021e010f810fe0906040fa1e79110c0422042381118152e87a64370a28bc09a206ad035d114d857f2130921b01a3608e209070a5d05a9462323ff80a920601430022f680b920be708a021aa01a9e06bc037b01c2411fe85c045f7017e00c6487a642f901110145e079e4268810011ffc043c020a84479120c081f46db21aa80d7004220473213f009fc09ff03dca3d791e4e8a16024d0129809848997483b0cd7836d111e82002445d0d500d6f036d036f822468415088f243c509f811290473a116011fe8d7b46ab835581bde081f48200211c2a641001084408c7440fa35b90d541aa60800854d454b241010bbc431e080085a9454f8105414ec85c905c7060182d4a353c0d7806f6047fa41000c0286004885015350a9885c905d385c0820021b850d5a06ba021f02418103e842211cf0400458b82d390de48de743540355c0d6c06bc035c823fd120c04764473a13f00844231e120c11da08008d6f023b211d508b008270211023fd103e8d7b46ab8d5682c402d390de48de6435401aa80d7806e406e7023fd159e0458059b057686ab86e083250cd7862322a7c1bae06f202d322d39090c063802c4059c837b237bd0d500d5703790421c2d3410a0203437b9108e0a8643550dba85f3221fc47fc2ffd0c0085c517cd104002c5054d82d4214f814f6040642da2327d0ca01a5a188c904d212706a80e13064d1a3d085608452353d0d528d56435401aa81aae06d606eb835980b4c8b4e42c4011c8210e8c46454f818a80b38890e0297228dc224c13444cb4192833c416a5188c8bd702f60bff8243106a854f8375c090c167211dc87fe03e501fc447b42cd847fc1aa035e4100110ac085f103f0c4646bd8385882442d3d0c028600431c019003194349d192e1a1220f441be0c8414ba17fe8be704430ab6825d2355c6c3c19283374305c3d4c1c290d540dde0b4306380c65064005d7060086bd88ff834b210190ca0327e1bfc86a8035e08ff847723a580eac23da11dc8fff0399039bc47b410011ffe0dfe438021aa01aae0d4f037001535086a042e0433039581c3c207e1bde8d5706bd82d3d090c23fe0d5007090c6505a847c703e5c2da418c9166e23fe11dc8765076b08f6847723de81f4c23da0b5285e102ef05c0820022238103e843e11ff102e0801040042d4a35f81bfc0601420a01728098a251a08008d4f08160105040fc211820042aec0c801686080085a944af812c0103e85c043572357837c410010dac86a806a78111810fc207e080c88f643262193465d423b91ffc07c507ed08f6862321ff81ffc100807f703fbd0ff207c607ed81914191c18ca188c87fe03230323c0c900ffb07cb01fc81fec18ca

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14961 19056 == neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14961 19056 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [3, 0, 6] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 10] (by decide)), ⟨(m.upC 2 0 [3, 0, 18] (by decide)), (m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 10, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), ⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 11, 35] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.upC 3 1 [11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨(m.upC 5 1 [7, 1, 13] (by decide)), ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 38] (by decide)), (m.upC 6 1 [7, 22, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 3] (by decide)), ⟨(m.upC 7 1 [6, 5, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), ⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 43] (by decide)), ⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [9, 15, 3] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 30, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.sepC 15 (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 0 [24, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)), ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.upC 18 0 [26, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), ⟨(m.upC 18 1 [19, 22, 50] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), ⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 54] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩, ⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.upC 25 0 [24, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [24, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 30, 58] (by decide))⟩, ⟨(m.upC 26 1 [24, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), ⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), ⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 15] (by decide)), ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 0 [37, 41, 49] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.upC 34 1 [35, 38, 50] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩, ⟨(m.upC 35 0 [33, 51, 3] (by decide)), ⟨(m.upC 35 0 [39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [33, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 34] (by decide)), ⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [34, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), ⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 9] (by decide)), ⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩, ⟨(m.upC 41 0 [33, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.upC 42 0 [40, 46, 58] (by decide))⟩, ⟨(m.upC 42 0 [40, 58, 10] (by decide)), ⟨(m.upC 42 0 [46, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 59] (by decide)), ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 0 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 43] (by decide)), ⟨(m.upC 47 1 [46, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩, ⟨(m.upC 48 0 [49, 50] (by decide)), ⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [49, 16] (by decide))⟩, ⟨(m.upC 48 0 [50, 52] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [50, 16] (by decide)), (m.upC 48 0 [52, 56] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩, ⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 52] (by decide))⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 56] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.upC 50 1 [48, 58, 34] (by decide))⟩, ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 36] (by decide)), ⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩, ⟨(m.sepC 56 (by decide)), ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 41] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [59, 41, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 42] (by decide)), ⟨(m.upC 58 0 [59, 62, 26] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.upC 58 1 [62, 50, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)), (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [58, 63, 51] (by decide)), ⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [58, 57, 43] (by decide)), ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), ⟨(m.upC 62 0 [60, 58, 30] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.bitC 0 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 4 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 2 0 1 (by decide)), ⟨(m.bitC 3 0 0 (by decide)), (m.bitC 3 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 0 4 (by decide)), (m.bitC 5 0 1 (by decide))⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 11 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩, ⟨(m.bitC 14 0 2 (by decide)), ⟨(m.bitC 14 0 3 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 1 (by decide))⟩, ⟨(m.bitC 18 0 3 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 1 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 0 3 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 1 (by decide)), ⟨(m.bitC 24 0 2 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 4 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 26 0 2 (by decide)), ⟨(m.bitC 26 0 4 (by decide)), (m.bitC 31 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 36 0 2 (by decide)), (m.bitC 36 0 3 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 40 0 4 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 42 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 51 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 0 3 (by decide)), (m.bitC 51 0 4 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 2 (by decide))⟩⟩, ⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 60 0 3 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), (m.bitC 61 0 2 (by decide))⟩, ⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.conC 11 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 6 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩, ⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 11 1 4 (by decide)), (m.bitC 11 1 5 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 18 1 0 (by decide)), (m.bitC 18 1 4 (by decide))⟩, ⟨(m.bitC 19 1 0 (by decide)), ⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 25 1 2 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 4 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 33 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩, ⟨(m.bitC 34 1 4 (by decide)), ⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩, ⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 43 1 1 (by decide)), (m.bitC 43 1 2 (by decide))⟩, ⟨(m.bitC 43 1 3 (by decide)), ⟨(m.bitC 43 1 5 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 1 (by decide)), (m.bitC 45 1 2 (by decide))⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 46 1 3 (by decide)), (m.bitC 46 1 4 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 1 (by decide))⟩, ⟨(m.bitC 50 1 0 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 53 1 1 (by decide)), ⟨(m.bitC 53 1 2 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 57 1 2 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 1 2 (by decide)), (m.bitC 59 1 0 (by decide))⟩, ⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 28 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)), (m.pairC 4 1 47 0 (by decide))⟩, ⟨(m.pairC 4 0 52 0 (by decide)), ⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩, ⟨(m.pairC 4 1 55 0 (by decide)), ⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 22 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩, ⟨(m.pairC 8 0 52 1 (by decide)), ⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩, ⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩, ⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 25 0 (by decide)), (m.pairC 21 0 26 0 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 22 0 25 0 (by decide))⟩, ⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 41 0 (by decide))⟩, ⟨(m.pairC 25 0 44 0 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 0 (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 44 0 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 32 0 (by decide)), ⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩, ⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩, ⟨(m.pairC 32 1 41 0 (by decide)), ⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), ⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩, ⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107)) (b1 : f 1 = true) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = true) (b60 : f 60 = true) (b70 : f 70 = true) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 65, 77, 87, 105, 121, 141, 143, 155, 158, 193, 214] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| neg 32 ||| neg 38 ||| neg 43 ||| neg 52 ||| neg 60 ||| neg 70 ||| neg 71 ||| neg 77 ||| pos 79 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 141/2=70 by decide, show 141%2=1 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b52 : assign p 52 = true := by
    rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b70 : assign p 70 = true := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (5, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 5 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b1 b2 b32 b38 b43 b52 b60 b70 b71 b77 b79 b96 b107

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (leaf 4496334851) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42334217707533) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 1187857))) (.fork (leaf 9346855575561) (.fork (leaf 44531361898505) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 114908697059469) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 99516071190661) (leaf 99516339626117))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 47832447049751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48929945346069))) (.fork (leaf 18143619768329) (.fork (leaf 48929945346057) (leaf 18143619751945)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 119309428007061))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579275))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))))) (.fork (.fork (.fork (.fork (leaf 18144022454287) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 56628003282983) (.fork (leaf 56628540153895) (leaf 56628540203047))))) (.fork (.fork (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 31338833158153) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 33538124898317))) (.fork (leaf 59927477723179) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 25841409253391))) (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 105015105872015))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 30239992635415)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633258007) (.fork (leaf 34638307581975) (leaf 65425170161703))) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 100617327796375) (.fork (leaf 105015642742935) (leaf 135802505322647))) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943860034904130) (leaf 97926090784102505085681668)))))) (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 56630687899719) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132727140421))) (.fork (leaf 59928551661581) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 130305886871749) (leaf 121509793849485))) (.fork (leaf 121509793800333) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))) (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 52232238784527) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085573325) (leaf 123709085573321))) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1761367)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 122609976533143)))))) (.fork (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385))) (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626072694811) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 1826911) (leaf 69825364418591))) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910))))) (.fork (.fork (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))) (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084186193))) (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061))) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440295513)))) (.fork (.fork (leaf 66528440295481) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 16846315755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292897))))) (.fork (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4358455) (leaf 4276537))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4342091) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227417))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))) (.fork (leaf 4473305) (.fork (leaf 4407775) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 116557896908816) (leaf 117657408552976)))) (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))) (.fork (leaf 14228414548) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 12550766636))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 116559775957036) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 11677687854))) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12550832180)))) (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 1531995) (.fork (leaf 15033917536) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 16309207126) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))))) (.fork (.fork (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188))) (.fork (leaf 38521847846) (.fork (leaf 38656098346) (leaf 38790381618))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))) (.fork (leaf 39730249820) (.fork (leaf 40133034092) (leaf 40267268206)))) (.fork (.fork (leaf 40535769206) (.fork (leaf 4964915) (leaf 41478251061))) (.fork (leaf 5145195) (.fork (leaf 5227125) (leaf 5309055))))) (.fork (.fork (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 44968337983))) (.fork (leaf 5554845) (.fork (leaf 45639508545) (leaf 45773742657)))) (.fork (.fork (leaf 5620291) (.fork (leaf 46310679107) (leaf 46444913219))) (.fork (leaf 5669547) (.fork (leaf 5702319) (leaf 5735091)))))) (.fork (.fork (.fork (.fork (leaf 5751477) (.fork (leaf 5784249) (leaf 5817021))) (.fork (leaf 5833407) (.fork (leaf 48189956681) (leaf 48458424905)))) (.fork (.fork (leaf 48592659017) (.fork (leaf 48995361355) (leaf 49263829579))) (.fork (leaf 5939787) (.fork (leaf 49800766029) (leaf 6095583))))) (.fork (.fork (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 51277341265))) (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303)))) (.fork (.fork (leaf 6505233) (.fork (leaf 6431319) (leaf 6587163))) (.fork (.fork (leaf 6513241) (leaf 6669093)) (.fork (leaf 6677085) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b0ab5874ac5b9308630bf6897263d3a154314e4c260c63931c030b714872612da0bb30fd9851cc2ba61fd30519858ac3cd609ab0b3585fb4130608630e018c3262a8616e29064c7f4c12553f498ab689c443c063bf093a4c26342ea93b498ab6827541042143d0bfa4f5262ada165d14244d5262842170092a4c57243c1a1d210bd8858d47c9308731724c50cc2a9536498bf78257c10ce1edf04fb851bc15be14d7058f8505c52120a4e9424c2574132530498ab682c54771215030bfa858f42a713b898ab68758c113a21890b098c424164a16550b4c8a6263f020bc1051c486263a0617f50ea985f04109a15d49d44c5fbc12be08670f6f827dc28de0adf0a6b8d824149d2889843085c0261131e690b3487c927e130a330b594bc2613fa16690bac49c262ada14990fee8746266131e0d0e908afc46be216349a84c5ce429721d669c84c7f4c38d529098f068d82262131d630b1685a4c38e92e098b1585fb26c132b6111708cb84541308b30b598574c1466162b0f35876ac682138098bf68a0262ba6162a9804c27943d4a16e29ff8c260c5fe335310e354dfc62f8617ec93f8c5f4c2e013bf18e1e8754a57e315c90e908783439213df192f887eca5be314330af94d7c6129625f18fe9872ca73e315d304354a7c62ba61f0a98f8c55b4387a083d04fa4bbc6147a1f189b78c57f4132526f18e2a8235412692af18a8d8af4417d6162d1678c77ec3cd934f198b8878b466a21e6d0af5827ec3bf609eb0b4d87bac17d6085b0a8d82e243ea21f8104c88270412e139718af582e6c3c1131719a38896842cda09710f7d877ec15d60beb0acd8546c3c121d4904c84d1c63ac62bb10f048566c3f360aeb0ff587bec3f0e27b18f36858b472612bb18fa485d2413220971048d8d6c62bd6169a92d8c55b417ba1ddd0ea94c6c63ac6159b0fcd82bac3fd614bb0f7d87e1c162a1e6d0b36858b469a134b1846489344162a162d0f5d879b43fd60bfa9798c28d46e6309ab0fe98252a76631ead0a644acc62fda177d0bc148cc61232178304f98d4c63fa609aa9298c8c843c1139318b568584a52631f610a074c4c63ac60b9b055d857ec170e33510f04859b4119209ad058a8b0c63d2616129a18c7d842a1d243185c88586c2a360aeb05f58566c3bf63b509be8c2aec162927d185be87c4a77a336d1058a4af463ac6161b0a8d82bac17d6159b0ac3877ec3c12161304d6859b27da31c990bec4bb462bd6091a9b68c21942c2526d18ab682a543d2a1e2d0f368d2443f692cd18f75859ea69a315530b09493463ac609ad04648584c162a15870575852ea6ea315eb0afd49d46135a16129da8c78243e92166c99a8c57ec170e3d519900879b25aa3156d040385a1c113a29518f3182f742ac521518ab68758c2cfa157d0a878213c159e092f0f7485ea43c4a1da5046c858e43db6305185758776a40a315eb0b1d4fe4612360b9b1ec0856424f23156d0e948731c122e0bb70ebb856e470421d190af587d6a53231d710f84822243e253e91850182ba43bb136918a5287e142a093a918eb887284154208909148ce2847dc217829648ce2842dc534919df0859ea49230bd30b058776251231f590f2e875624123092b1f88c7f4c2ad52f118ac38dc4615d61efa9388c5ab43c0617f49588c758c17fa1c030bfa85b8c6a2316ad0f098584a7223096d04e98d84445c1211184b6871cc56c236118ae9851f438fa38c09508c7ab42fe932118ab687e7414ba15629608c7a943bb134119c5088f82482314650a644e04668021d709408c7f4c2fa530119b508258a4023142d0e444ff8611b22fe18f758276a6fc31e010ed388f8277c31eeb04fd4af8615d61ceb0fc048f8612da39e10e3e8bb84694216e29cf0c25b42b060b830a3e8fb863ea616e29770c25b438fa3a609370c25b4125215290aec4cb865ec217009170c25b413a617d30e198574c3fa60a330b55855ac3a56216097b0c75c414422da11db0c8e842be12b6184b6871cc2ce609730ae987f4c146616ab049582dac42c338a10b7187d4c69420b831d30c200c2fd92a618f568782264c336a1058c48986295a166c9e30c59b43cda34618f56878b43c1138618be4820a43c1130618acd82e6c15d615eb0e438201c774336a10ab14ae862b361e0899d0caa843ae123a18b6482b8439212da184e487e84152125a18e4d85a6c15d615eb0ac3857ec5d4332010b364da862ada1dbd0f5e82272554314e30e71857c245431d71057885bc42dc534a18fa982df42f0538a18ba98700c170530a1851082e542c693f21851085c025e43091b126082e424e430bd30f554ec8639321dd89590c78242c36232185758566a7a4317ed1690c5c043a560a330e194e4862ba6086b0fd14c4862ada17e90fee87e04398214989310c7a243cd93a2184de8226254430aeb0af5873ac2d361f810a98825c2484315eb1c10c2e1c640237c09810c27ac2d361f810498825c26f83091b05cd857ec57830b910ec888f062cda1e6d0fa4856243c1125c18f1285ea4548215eb05cd82b6c2bb60abb05c387a6464021d59058a82d8459830ba50f044d30615d61cea9260c5d84570138c18b558560a51831c5d0e8c4c306148a14bd048c4fd06104a0b8504f24dd0613d6169b04b8855c4126223418a6887e027a830b5b046d82bac17d6159b0f4d878242c6209709f20c5ce42bb12e418f528d90638061fd89320c53f4384a0a589520c55b413d61f5b041d858ec100e1d190a4c87f74113a085d0afc85be429a21fb91dc0c77a43f012b81848d8ce06173623818ec88f60614221e0896c0c55b428d21c69044e85fec100e14070575857ac3fd6161b05cd85fac3b2222818f0487f843f012c8184b687f642bb208030e4c85fb43efa0a589f80c52942cca0bb904bc49c063e721f989d80c2734135e085f052f8c8027a031d6305cd8516c15760b87190082c543f4a08650f048584c16c208d1049682e22640330010eb1488063ae2094f0fa78d0062e0215f10be987f4c2ce530018e6985b4c2c25) (ReplayFast.packedGroup 6 0xb510ba1486d612da17ed1770827743bb126b58f3788752756b1ea50e018260c2d5615ab0ae9850cc38e6178b16d482792616b1df30bf98574c286616ab0eb58a722766b1d130e128ccd610c61c9904358574c3be535358ea185b8a4a6b0aeb0b0d4e4d61722161b0f0d82bac3dd6159b0b3d878243c5a1c74951acb3443c3532358e39825cc2ba60a330b55821ac16d6098304318700c3a2616e297eac77442be137d59f6a82bac2c360b910ec887584142214110f0487e04173629d58af5827aa63ab3201058a4875638ee23549f6ac566c38b61e09136ac7ab4142214c8956ac51642c4932d584b282b245b520a7305e987ccc2c161de11f204c3563ae216a50532857c42e121f1293aac75c417b21dd90f248778246ab1d7104b687ffc790a2d150b0082a842d421ec70e538769c10023f990401828a43ada305504358574c14160bd905b48a1562b723594982ac25b43f4608630f6e8570c17b20a0b0b058574c17a6378504b588aa26b2b086b0a35871ac2ba60bd30fe98282c3c161e6b0a7985c2c135617d904c187a9414ca14a50ebe85b8c177209130a7e876a4158e15790fb08571c17221e250bd48ff843c352d158eb8825b43ffe20651e328b8145cca28290fc88214438a208f10e8b891a410061db104b28eb9410d61c6b0ae987f4c2e661df305058772c38561e6b0475826ac5632098305c18778417aa1fd90bec87b7439321d8d0a7e85cb428a616e29d72c25b43ffe1fa3043185f0c3dba15c30b6e88d942ba6173305058752c39961c2b0fec85cd43e5a20690ef048d962d563785158c8244c2dc6096b05e987ccc2c161de10fec4b99613a617d30ae987f4c10d637850ab58eaa278cb096d042182d5c10c6282904358c1962ba609d29032c25b4694a33a517028210c16ae2ea504314ce963ae2096d0e768a6943f221d171cd2c91a4176129a584b688a9429ba1fa31752c21ac2cd615d30519871cc28e62ca49152ce6a47f522ca596d485ec2694b1d7104b682144778a2e051862875b4424a15d305d987e2c2c96086b0fd1853742dba39a90e1a8b6a43f620b41042a4849613a61c730f35823ac5b522a451fd487ec475521d710e3587f4c171638290af8829242c9209e50b898df162dc615c30a294ef1612da08430e768513c10c6086b0e35829ac2cd615d30fe9850cc146609d30e398512c1356154b0a398b6a456321fb11c148ce8417a2175514344c3163ae22e0511c28de142ba609d30e398b6a4548a09831fd4826ac2b561fb10fe9850cc38d6178b1c148218c2be21d131d22c292413c92a4584b68737429ba1fa30535859ac28660a330aa5851cc386a1fb105a085c026f0b096d0b55821ac130633858a6e87e8a470b096d1f428260c29ba17fd0fd18a6162dc6086b10c2c574c3cd53e858b55826ac2ba61fd30f35871ac2dc615c30fd14f2163ae2096d0a3e871f414fa16a70f2b87e3c130616ab04d58574c3fa609d30e398282c3f66282916d485ec43f6238290af8829247c0b1c490bec4b8167f321ec70e8b8cd644ef208630435871ac14d6166b0ae987f4c28660a3304e9871cc28961cab0f3582e2c1356154b0a398a0a45b5217b10fd88bbe471f216e30b018503469412ef98eb8825b413060b8304ce85034386a1755167cc5c0417a224f98aa8857c271f31d710a018214c13ca0b090b8082d0473b1277984b68550c3d3a1d9d05ce82d0c52f22829113c8bae42e01297984e985f4c2ba61fd30b55821ac2ad60983153cc7e8c3b2616e2913cccee42ba61c730f358b6a42dc617b10fd9851cc3fa60a3304d5859ac13061d930fd14cee6176616ab043585ec413061fa316d48764c12e616e3051982daa5d732639199c8a2e42ba6164b0b55821ac2c6a1c3504c187e8c281a33d8945cc75c438e6144b16d4857c414920bd104f28f7a4171533398f64855443f620bb30fd98574c3fa61e6b05c5826ac2dc609e504298260a4c731d710bb28e0e416121f090fd887d042f660bd30f194e0e679b209830bc18503473b215d30b25821ac386a1fa319ecc26343b2617550b718712c17a6096a9cecc75c438e6144b0e55857c42c060bd10ec985d543f461c351724829aa79b316ab0f55826ac2ba60bd30fe9877cc2816168b0fd982a642c4a1fb10f208516266b31d7104b685fb42c56092b0e958574c3fa60a3305d98562c1756086b0b39870cc10c62da9141485ec43f6238290af88292413ca1d130b3c85d0a7f33236912348c0a4733127998f528700c43312b99958c8260c3bc21f7d1f684b6666c820bc30574496664b92096c9cccc2c9c2f2e231898ccc2d0c2ea1219984b685f641416160b0ae982f4c2d56086b0f158260c593308631a4cc7a742fd924998f7a87ed271331f610b0d82e42613317610f04482663d4a1c0304c185f642d563b198ae98282a56330a030a0682e0a46331d7104b68b6a4505217b10fd88d7a42ba6144b0b15879ac2fda28190a35871ac14d60bd30fe9850cc3ed60b8b0aa58d9a25033096d0fd18218c3d3a1d9d0aa185b8c38061dc304c1826ac7bd31fd304a5889a26bd31d7105458562c2c9616ab05d5821ac7a52086305b885a9417a209e50b80859e43a260b410b1285d0c2c6a1c350fbe850342eaa09830e258700c17a6336984b585b8a46d3096d0e39859cc12e615d30fe9828cc2d56086b049582dac5b9136699794857c417a2170105a0889a62c6a1c350a0685d5268d30b990e4c491a6795208031fd44a1a62e020b410e1a481a6281a1d749fd4c2ecc3f6614730ae987f4c14661e6b04d5859ac4d512da98eb887b24159215f09cd4c71cc12e615d3051985aac10d60b6b1354c260c75531fa304318570c455309130b714f2a612da0bb31c04825b428e621c9051987a742cd608629794c75c41612170904f287a942dc6154313e84f4a612da0bb30b25821ac3f460863111487f4c1496092b0bf6876742c6a1c350a0689d2244531d710b39857c43d921fb11c14c55442e0128298f1085c026053096d04e985f4c386615d30fe9828cc2d56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a63979885e0a64c7149913848f18e177a089c9631c2fac3bf534638ab685d343eaa38210af5821ec100e09350e9a8517411393ba38f168abc257471de90e3487462474714ad0ba687d54565a382092d1c561c170e0aeb0af58586c13d60b911b51c75843f0126a39e41873242b9209650f6482b247d060b2714514928e5e2216129c51c26f4113928a384b68b6a438e60a730b39879cc12e615d305e987f4c28660a3305d985bcc2c9616cb0b55821ac3e661db305798582c1596092b0bf982dac3f46086304a18e08c16da25989c11c25b43ac61fff1cc1851f4122616e30ac98570c380638a105c982f0c3b8617ed0ffa82f3c2ade1f15044a852543c4e0997045782dbc11de0aef0af78280429ce1c350e18829bc1762174d04a88d10c425a0ae9048c822a43cf2220104a28c90c2c2615870fc382bac3fd61c3b0f7d87e6c2bf21c1504928e90e2cda0aad0f044c90e2c5a152519a8881442bf134438eb187ffc39321cfd048687dd439c215b90ec88586c2a360aeb05f58561c3bf632010b09858b43cd9398384c1879bc5dc131838b56859b243070aeb0ac34fa0e12da09290a9487d1c65aa2da905018924414e53c8384b68a20c380208ed0b768ce725107096d157e8b00c7c062cfd0e3e829f416da14ed04c1888742d5609ab0ae987f4c3f6617b10fd88554472b93e038eb882a842d4216a704008a7b4673a08031ff88c15258071d7104b687ffc28fa2cfd0e5082a842d421ca704008a7b4673a0803182a821ac38d615d30fe98282c396609ab05ec87c4417060b690f2387fd414522854957ec25b414021f6d05768fc7259fb24690bd887ec466fa1551187ec88745cca17009fbec77cc3cd61c9913bec53f42dc53b7d84d58adf63fa627f099becc4f4637a2c7d194e8ead42dc6265d0aa18a2743c821d4111ae877cc2c561c9917708c9f614b209831e3ec9c8428152c7d8eb8825b414ca3b35191a88e1452f230b50af88726438921dd105e885c042b320b4110b68b0b42fda09831016858aa637b332d165e85c4c173234690ef98574c1516086b0b128f2f62cf20862965ec75c412da329d151e8574c38e61df30505858ac11d615f10e4c85fb45dc216a50e248592429fa1fd90b7187b7428a5313d9cee8d0f4653a2a3d0ae98e57416fa27dc951ec562c10d609e5043187a944551343d84b685c4c4fba15d305d5821ac10c616790f4e85d0a4fbb1d7104b6871cc3cd6395d0af885b8c3ada1c4913cc4e7763ae2096d17ae8c8d42be21c490ee882f44413238dd0ae98274c72ba17010eb682d0451d938dd84358de143f4608630e898c1b25ebb329d1d5a85b8c4cba15431cae88d762ba6158b1bc2827942d4a2d2c9caec75c438e60a0b0b15857c45dc216a51f024997610c6086b0a35871ac2ba60bd30fe9871cc3ed60b8b186a8279260bb08630435851ac2ba60bd30f3587dac3e2616e299cec71dc7e39239d8e1d828ec15d61eeb0acd8561c3976386118ea48676653a16e30f528700c13ca1dd91d8c8562a653b1d710f3582dac2ba60a330ac5825cc67d9289d8e898750c403a17509f8ec75c412da321d048082a842d4216a70bb885fb448d227990b15824ac3f6215d30fe987acc10d6156b043185b8c3a861750990ec79bc443b096d0b808274c605215d30a3e871f4603b16ab04c1480763ae21eb304d98574c17a61c730ec58cfb62be216a504f24f7b617660bab0fd8875442e8539ed9c8885c0253db096d0eb682db42eda1f6d04768cf343e3e30291976c2c9c2e0122ed8e75827ac15d615eb0f7d82e1c5d4128ed8eb8825b4795217b10fd8855443a822d2d0b52871243ba20bd110b687a7416fa332d043189e645309216d9bd68550c475a1fa318368700c130616ab04d58574c3fa61cf30505827cc12322d989836c5b8c1446096b05e987eaa6f5b086314d6859ac3a820a33149648eb610d61c6b0ae987f4c3cd609ab12cc4a6b610c6179d0a3582f4c16552ead8519876aa6d5b1fff0bcf87434383d2aad8eb8873c42d4a09e116cc85b8a695b3f090ed5492b63ffe170d05868587a615b1fff0a9385234394d2f2d8efa8dcb63b22253504bd4ecb654c20a6c9596cb1d41499332d84b687a743efa33349696c75c446d215f09296c58d46e6217829496c51cc3f61312d8f6a82932425b15d90eec8280c3bc1362d8f59821ac633208629516c7ffc2ea21c2d041287c4a585b1c031770890b6412216e29c16c282c2c562ee10bec480b62ba616aa9fe6c21ac2cd615d30519871cc28e63ecc99e6c75c42a021f91042882bc42de21e5705ab8e692639b39a91fd48fb365b521fb09766c25b42b921e0d0e908e0343e2a2c8d11a687b1c396e1d8f0fc78513c291e1d1719ac8b9942e02274d85a0855043f623df1054848d363ae23a4d055085a843de209f10b538769c7522308d0e598200c721230549d26c25b4531a1fa304318510c6b1a1fb105d987ecc2ba61fd30b15879ac13560b830bc18e28438fa2ee10489826dc3cee16e29ac6c75c43f220b4118864a6363ae21c6b0b3587f4c14661cb30a3982a442f621fb10aa08214462192c8d84b687674133a388d84318bfc42f05308d8eb887804154216a10f78827c42d4e3a9113cc822cc2d6615d30519858ac3cd61dab1bf04c4366b6a1d7104e9871cc2e0209b70f3b8215410960bd30a5988e8415221d090af84e0363ae225491984858d438920aa10b258792c1296154b0ae982f4c3fa614330f4582ccc39660b8b04d5821cc14d60a9105c185e0c3f621fa30e848764c3c821e610bcc82794158a0a0504ec8569241eb16e70b5787c7c4d6937758fd18577410d615d30b954cdd6174a3db491baccd442bd609eb0fc0875841722161b0a8d82bac17d615870efd8f5424ceb16eb0f758226a54eb15eb17904c9d63b220b9105088c26258eb15eb0a7d4d1d63ef21584923ac5d843ac237d505d2878242b360b9b0575857ac2c3609eb19dac764428221f809edac77c4166237d49adac574c4b6b1f8b042a4e6d62c5629b58ae982eca636b) (ReplayFast.packedGroup 6 0x3d3b8b5c826e43bed353b84e985f4c2ba61fd305d9859cc59493e3b8edc878125c771e090e568dc4a4c7709d30be98574c3fa6158b0b55859cc2ad62da916e58fd6a507733510f36857ac3df609fb041d82bac3dd61fb90acd8216c76661e090e6882e224bb715d30e308ecaa53b72f2b04a54c76e129a171e90edc55b4299a1e6d0b368812c75b716bd0ade8227265b70acd0a68855c279b7156d0eb1874a416521f290b7c87a14118637ca9fadc279413061c2518e449d6e13a617009dadc71cc2ce615d30fe985bcc2fa61e1912adc25b416d217ed18adcb98c2e01215b8fbe85fb27cb7096d0e9e8c8aa6cb71d710b15824ac2ba61fd305d9859cc65352c5b85198d16e3a5617ec922dc28cc3a55385b8b15824ac2ba61fd30b55855ac7142277d11484ee6e2952170095cdc25b428fa1c7d0ec14f66e12da3f6b16e5858d4146a178304ce883aa43370b150a5d85aec15d60beb10398546c1721329b8af88b6a417a217b0964dc2ecc693728091fb54926e3ae215c91a8d8574c11661eb305d98592c57e20a910b1a8550470221c490ba8856c26a371d7104b68274c38e6162b0f35857c45b96201b0e5985acc63561fd305198252c3b561635051a82e0c5037099d0e6e85fb240371d7115f882a44389217010aa0879042c6a3e490ad84f7ae422239110ac18d2b465c139eb85a38705c63d7360910f5c8aac7ed53eeb854888e8410c238109375c75c4422215f111d0822cc2d6631ab0ae9828cc29fa1e6b0ed58b24241d70b550bf64fdae12da173d0a9e85fb24ed7162b0e958574c146608b30e198b5ae51120a909ab5c263c3ae2096d163587c54112a0a270b4b820d42c96094b0ae987f4c38e61cb31db04b1ae3ae2096d0bf6858ac12561d2b0ae987f4c146608b305d9859cc38663a91197087e4410a215b09ad5c5e5c164e098f1b0485b9a635708b30b598574c14661e6b0ed58f0aa7557156d0e9482ca43a3122ab8b15824ac3a5615d30fe9828cc116616730e198cb827e5714ad0b984bcae4be20a909b95ca0442ad5272b8ae98ecae11660a909595c80b438e5332b8ab68758c12461d230b0982274170e292b8af58201a62571e3b19e582c8c3d092e2b8575870ec2df1262b854685132745714ad0e364a8ae430617ba9915c7cf42fd9222b8af58c0aa78572dcb0bc14b0ae2bd60b869a15c561c2c25242b8b56829b270570b870b098c0ae2bf631829015c526c2a76173104c24df2e1246161293e5c282c3cd62e410b714cf2e3e361e3b0b9885a125b9717531f704d72e15d6097b0afa4e72e3dd20a3894e5c586c16b61d9105c88226429321ce10bd0855a411522b8a9165c798c3e0a1ef89665c2b2417a2154905b985dcc2ba60bd305d98774c505217b093a5c782476971c110ec84ad2e16b61c0711a5c7ef411313d4b8bd4875625a9717610fda4d52e7042254b849a8e52e2bd6087a94a5cf84c3b21314b8b108c3f2429714bb0b5d87aec15d60beb0ff58566c2a360bfb15e04f12e4d46168e9625c9ec42cd9344b8eb18549429f2161304918798a40971d630ab18258c2926278b85298584a77171c890af84ae2e5c8226410b7148e2e3fa61c6b0fd14b62e2ae235b11c104962e113e398b93d989a2a53171feb0a034c62e126214110ec8884cc3d9e29d29345c74bc3b9e092f0b2785d142b7233f30a08876442c361e1b048d8546c15d61eeb0af582fac2836159b0fed825ec2b0e085b051d82c1c2d361f5b0efd87ee464023a0b05188c26470153a0b8538823443c123ed50f568579476922d8115204e02e178208710518874643c121c6904928de4c3df2092d05614cfce3ac63b730ef8828443d5a30e30ec887e042c36091b0a68851a415d615eb15208256c1776097b0ac38291c2d361f5b0e0a857942a4a0a710e8c89c242c2621890a0c4edce6ce60b910b0d8246c15d615eb0e7587c6c2b36169b0fc0822c43c121f5105384d9ce40e60aeb0e4d8e1cc14e208b1044d87bac2dd61d9b17d94e1ce118208d11839cc38c3f0120738e758566c5f671f8104b0878224f67156d0eb1875144e660a430b218790c28261ecf0adc8a2cc502615eb048d82e6c17221d9105088782412c20a89049287e043df21ceb0575870ea516709310a08877a43b22158514718586a4e671eaf16994ecce2dd60a3b0fc08530411820af89699ce34c126222330a088a74c132221338b0d8246c15d615eb0acd85a6c14e208d11019488ce282215b911e9890ca68670bdd0ac2490ce3b22161b05758566c40672cc11f6a4ff4e103209d504104df4e398616fd04c94ef4e1736165b1d988782247a70a89053885a6c2bd6091b0adc8764253a715b90ef4876442c360aeb0a0d87f6c3c761f07041085ee42d0a158504ea85e943e4538d3958982d3a51a7161b048d82bac2bd61ceb0acd85a6c3f020961046089c4a46a70b910b0d8786c2a360aeb0f7582fac39d6159b0e2d8561c10b616bb0efd87e04640224530f0482e942c6226d49229c758c3ea237930ec4824b47f270b150bd28584a6f271d6305c4829b42e4a393099c9c79a4472716550f604f64e3ac60b910b0d8786c1236151b057587bac2bd60beb0e758566c2b0e085b0b4d85aec3f0232010a68829c42c621e09049282c54171217a51b89c24b42c2527138538858c43c112b138adc8a04c2bd6091b05cd82aec170e1d9105c882a7c64023a129f09c70443b4a1e09049282c5274273c131509c5494162a0ba5184c4f04e3ac616130bd282c54124a3d809409c55b42e0609eb0b4d87d6c2c760a070fc0851a429a2149913848746414e21fbd04428a78e10ba09f898f1c758c3b9a0bcd0fb7828bc119e146d0ea28dd446e8122e38575825ea79c71ccd040f4b38e3ae209c90b64857c271c71f4513c84a38e15d61e3a9871c73ac13d60aeb0af58586c670127639ea0825c43a321c9b0a348af827ac70ba50b188fb526ac7162d0b094958e4b4209709cb1c25b428fa1c7d04c14858e3eea080d0b9a4b98e2d5209189b31c7c7c4d4526638b35828cc28e5))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c7304b98574c146616ab043582dac54f20b8294a7c5c4c3a26388c90a7c5e4c10a61fa317f882e0a4c9f1d711ef685ec4149215f09127cc6c43c121fa51a588ad9a489f2da90f58871cc77ae09789027c566c1736179b0575857ac17d60b5b0f6d8201c2db61e991cc74d63e14161e6b18eb4e63e62ee156c94c7c79ac2dc5318f8ec882e44102236a29747c80b41705368f8ab68566c3fb617fb0f0482e9442ce1fb90af587d6c2c7627090a4c85be410ba089c9787c55b43ac61e250bd48d03c3f4a08650ed2878242b360b9b0fcd82bac2bd61feb05ad870ec107608070fc389c243f721613044e8730c2df1340f8ab682c54473a14bb055d82bac2bd61fdb0bfd87d6c3a3227090a4c87ba4113a1fb91afbc21742df125f78eb8821ac7f9a15d30ea88baea7def16e30f35825ac4def15d305e98562c131615a504f24f3de2ada159b0ecd82e6c15d61eeb0af582d6c17b6093b041d8201c3a3217b90434859643d0a089d041e858e24aef156d0fad8201c64c531778bd48b59a42ef14111b514f9de3b223b271b3bc20443f0126778fd287044162a39670ec8489de3aa616129e3bc566c3f360aeb0ff587bec3f0e307796258758a40ef15eb1e804fede164a161297dbc5aac10d6178304898218a576f16ab0bc14cede170e23b79b898cd427b6f1d710452857944dae25570af84a6de3f521f8098dbc73ac13d60aeb0af5852ec66a23ab78ec482c52556f1783043187e8c3b2622a8965bc216c171134b78f85879ac120a28b785e185b8a616f1f510fc0482de3ac608cd1f6387e043ea2157115938726c4b42092d0575872b4685525378fd487462726f09d50ff48244410412137848d82e6c4e952e378a928584a6c6f1d4315eb8f0dc10c52a378b568754a646f086305bc8f0de28d60bd30b854d0de178209c10a9c4e0de3b220b910408870445f653fd78ec882e44138208c10fc04ef5e2ba60b0a95ebc71143a8608250abc4f75e14e6097305e9828cc2c160b6b18ebc5b8c43af1c0316084fb5e3c4a17a915204db5e3ec20b90936bc2b842d9215d905058582c2ba60bd30e99822cc2d56096b0a4885e0c714216e30a7e823f43cc13b578a8d8b18c3cd933578b86876441722141104b087e024aaf1c7304b98574c146616ab05b585e0c71421d7d0b71853f4116e08e10fac4f15e39c21490962bc25c42ae20a3111a04e15e178a1e2512cb822da40af1d710a7e85b8c3cd60b6b0ae9828cc101609730af887184284a1f9892cbc75c42d561eab0ae982f4c38e6140b0af8871844e013a978a6e85fb2552f086b194bc574c4eb522978b71882442fd92c978ed485de2692f096d04e9870cc2ba60a330b2585aac3a561fd50bc1826742fd92b178ed78a91c109d23178ab68758c2e061e7d0abe820742c3a092f0f74858e43bb60aeb15a54985e297216e69d0bc207c542f16e70f0682d3c388a1f1f0b5785c7c6fce21e70fd1820bc1386163104c24df9e10d61c6b05358574c3fa6143304e9858ac3cd609ab0aa58fc847b3531e7845e8207a43cf0845041187e8a5dcf1d91049c89b9e60a2161a9d73c758428ea2a3505c848b9e3dd61e1a9e73c76442c360aeb0e758716c3f020a310a644839e626215eb0b4d825c42e920b4915b3c59b4162a0bfb0ff587aea5acf27090a4c8fe9c16b139678b5d82fac2a35316785a482c5242cf1d63056d8576c157615fb05c387a6416b20b1504648519414da0a930b094e19e10461d8c9433c55b4166a2ba71fd3c7e7411392fa78e4d87bec2ce23ba78ba4859b2574f156d049a85f7416693da797328c0a25b4f1d710435871ac2ba61fd30e39877cc14161e6b05c58b38c2be21c991fa082b84794f16e30e0185f62694f1ceb04f582bac2bd61c9b0f7d82e6c2ae228bb0f3649c9e28321d189d93c558417212b278ab88d6c466a123278f5c8703a7a4f1d630acd8766c15d61eeb0a5d87bec11760b150b368554c38c9262785f48d0cc11312a278fc0873ac2dd629c7057587bac10f2161b0e8d8ff1c5b7609d09fe3c2a6c39760a710a4282c52778f1eeb0bad4af1e39d609eb0575857ac2c360b9b05c882d843c1129c7955d87334438f08cd1cc54fb1e3ac609eb1176857ac395a0b9b05c38cd446e261e089663c24842e0134c784698208c718f1fa304358574c3c161f0b0edc824126e8f2abb0fc085344507615710e4d82a6c15d61eeb0acd87f6c14760b070f0487ee43df2092d057c879a415852a47845e8d822648f1d710e62851bc11a609e49a23c5f44104617b1133187e8a608f1c210b804811e48b63e5a9fc3c726c2d36099b0575857ac3fd617fb0ac3857ec130e21da9ac3cfdac6c11258784b68f96c123231ab05c1878645d0f159d056e85fb24d0f17bb043d851ec15d615eb05f585fec2b0e15fb0f438876a510f1dd10e5287812410f1e0d05374fc1e38e616730ae987f4c2de6092b1f2d82462460f17011c088976c13a535078e758566c3f021e090420896ea420f2da10b804f81e500e08b30a5985acc2ba60bd3051989d6c28161dab04308ae6c3eca1c589403c2a4438c23eea9003c55ac5b953ffb8a3b85ef477f537fb8ff58501c6d413bfb8ab6874a4165214770f8c853346bf70b5b0fad8236c53f70aeb0af582fac2b0e15fb19a887a1c41753afb84b68237439d132fb845982acc2ba614330f3585e2c5b9609e4947dc774c61f70bd30579483ee12121e089fbdc25b413a617d30e198574c3fa60a330b7985aac2ad61d2b048c8b72c2fda159d0bc1485ee13a617d30e198574c3fa60a330b55855ac3a562dcb15984b1ee12da08b318d58574c2efa2e08983dc5c041232094105484beee5be209189bddc55b42fd63f3b0ff5856f42d7a1407044e4b6ee15120b909addce4c414d925bb84848e042737717010f908c6ee13a615d304994faee284a15f0975dc71cc2be136bb84b68510c38860904955dc73ac13d60aeb0af58726c173633510ab88a2ee3d121e08985dc79b44177204b0b364fcee39d609eb117682bac2bd61c8705c38812c66a1) (ReplayFast.packedGroup 6 0x1742b330c75c412da1d4305a19b884f4824aa132d09568415ba1edd1f428e6a4470a3fa905c187e8c10d6146b0e35829acfc8215d305e987f4c28661e6b0475852ac171615330b7187a9413ca14530fe285f142cf20afd0fd8876c42c1a0a0d0428859243e4208010af8556868342096cb2d0c25b412ca1765355093a842ba6086b0fd187b74834317ed0f1582f4c15e60ae8a750c75c438e61cf316d482a842d42382d04745aa86a6421d70a550c75c412da7d810b7182a9417861fa30435851ac38d615d305e987f4c38e61f0b04e58772c3856162b04758502c29560b8b04d585fb415ba09dd11c28514c1706692104f282b24864253218fc88514412f143218eb887ffc391a2da90e5085a843f320afd040685cb42fa21d8cb490c7ffc38f217c50a8282bf43ba217d12f10c20342e596e218b538795c72c615450b55826ac2b561e2f0ae987f4c28661c730fd9871ac2f162da90fd1870142c0a542184f2859e43b6144218b9c822e415ca1e6505b290904393e5fc0b010c21ac2ba61cf30e7457f063ae25ec10ea18550c2a2643812760927043f46086b0a35859ac2ba60bd305198274c38e61e0b0f85875cc28e61db90a82877442e0232bf0af85270612da1edd0bf6878ac83830bd30579873a2bd835f412b6093b062a8a0b450b2755b0612da7cc10b71879ac12d615d305e9821ac15e61fa30f6e873a2f983096d05e187e8c10d6146b0ae982f4c39e617ab0e74875b42e8548c18eb885c043e420aa10f508503416e95f41bd209f5042dc6434105e187e8c2cd60a330a3994d043ff20a790ed854d0612f20b513ca050d06d282096cbea0c25b412d67d8105e99f90415e61fa30f6e853a2f283096d27209a506fc821fa31fcf87b743c5630fb0a745f90610d615d30e79823a29c830bc30fd1821ac2ba609d319765e9061616170b0ae982f4c2c561e6b0a359a60284831d710fc88214428a21db105a285ecc162e0bd30b85825e2b0831d7131c08740428a21e5725c094e042a8a1f17184f9f604454177818b79857cc2ba614330b15879ac14d66980a5c0cd8dca7017381991b94e06168a0b16b1c0c2c9ccd01438185a28571afb03096d0f35855ac2ba61fd30435824ac10c62aaf0fd1566062a8a0bc6b4c0cfe7c2dc549818b368dc442b3551818ec98570c69320982bf40c25b4122615431d4b8260aed030bcf04a28253acd03096d0e0c85514168a2ebf0e4f942042c9e094f0edc8782c2a161d0b0ae987f4c2866086b0ab5854ac10c61fa30fe182f0c7e7d50818eb88defc5b5263010e3c851e43f8a08630af8821ac2cd615d305198782c28e60bb90ee8876c2c6031d7119ff8564cc0020bc31c3f82a943f4615d30a358274c3e16162b047582f4c160a1d730b85857443ba217d10af8897dc3aa2177905a1879bc12da1701141485fb428820b5d0bfe8722428a637750fe6854b412aa171f1e3f871b43df60aeb0fbd87c1c11460a4cb000c2f3c17721e0b0e858574c2866086b0a958fe7a67ff21ff05dc8782c2a1615d30fe9821ac2ad635350431487fe3ae2096d1c3f8574c13a61e6b0b718750c10c6146b0e35829ac2cd60bd30fe9850cc146609b30b85850ac3ed60b8b0a998552c28e617790ea882d442be21ca50ee88fd042f6214b90b8087c54112a1f210fea8283415062a2c9e3fc5d34103d2c7f8eb18561c148e22769c3fc2ecc10d608630fd1829e4100a1db09bdfc71cc2ce609730ae987f4c1466086b0a8582dac10c61fa305dc8750c516d21bf9be08a7547ced2ebf9f6f82d94393e2e3f179f82d3a657f15510e44851043f612cbf84b6859cc12e61fd30519824ac16d63f3f986485fb25e7f1d711b1b85b8c3cd6096b05b58574c17a60a3305858222c12e609790ea8857c4510e082e971fc2d8c613e0bcf0b278f77c2b86203f1fcf858ac3a5615d3051982c2c386621de901fc25b410d6146b0ae982f4c2c56170b0bf682d0c2af13ddf8fd1821ac28d615d305e98274c2e1621df902f825e27dbf1d71178f8e47c16c6309f05e78593c573e15d304e9871cc2c5608eb16d48fe7c28d61c6b0b3582f4c3fa60a330b8582e2c28e6345f18af825e413ca1d5104d2857c262bf1d7104b6829943f8a15f1102f8c8dc3b620b430b2485fb42ffa14529a2fc25b42b8617ed05a18c17e646e205f85a885c027f3f096d043187e8c168615c30bf64ae7e12da0bb30ac585aac10d608630fd182d0c13861d930ee185e4c2b860b830a1785fb43fea092b0e9587f4c146616730e198b6a4445e09e4984fc2a94178639211a5b4bc7e72c61e2f0e6785aac3d5615d305e989f3c2e161fc50ea8825e2723f096d10778574c13a61c730f85858ac3cd62da90b718d8dc2c9e16b70aa78253c4f9e0a251f7785fb416ba1fc30fd1874142cd617d1051985d3c2e0214730aa887ec46a92282905b38753c291a34629f77c75c42a860b7d04318a6b460ba146b1646872d42e120bd31fe68212c505216410fca483be17660b0b0ac585aac10d608630fd18270c5ade363705a74b5be3ae216e304b5855ac3ad60b6b05e987f4c28660a330f998582c111617d30a85824ac2fe6097316d48babc4e5e15f115d78593c5e5e1fc50ea88fc0413c92baf8eb88fabc13ca31cf058485094129e1fb10e4c8d524425a22ae9f57c5294455d2eaf84b687edc2d6e1eb71557c2d0c3f8617ec9157c75c44e5e15f117978fcbc13ca0a050ed887544169d3f2f98e782d3a5e5f3ef70fe28593a4e5f096d144385f3c179e164f05a185fb416ba14dd0be182e0c285e1ff51117827944c9e3549141485d9c68c61fce9117c59e43b621fb10ae88d5245052176711d187f3a405f092d04c94ff3e17861fa297e7cf75c5b52219c93e7c75c438e61f0b1443857c2479f1d63055d82e1c7f6e0b1492e7c20ec2a7617b90f424c73e3ae20a650fe28d2dc2be215d30ee882ecc10d63cbd0ed84f33e3f8a15f09667c25e43aa215f09267c584c28ca0b149467c52ec3d760aeb0ff58566c17f63a4293a7c94c429753b4f850682bf2569f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162b1bf894a228d931efb0efd82bac17d6151b0ec882e4414222072a164c70dc103e28291b315b3263d123b5705c85d326aa124309190085934159a1ccd04668871c10f24f0924c48784cf6921e3d0e4f85a7cce92574984698267ace931e6f0e3b93522f6931499044c877a446a628d33ec4853043b2230e3050882624544d4d49b32485abc3e3e594904cf5152681120931123a5652612da1c4520a485c7c2f861dc3114b505261686086304358574c3cd616e30ee185c7acc9362490a37871143f461c6b0fe987dcc17164008b124c7c7c2e3e4d8922248f38ca51215d3043597c24133d444984b6875b479c61d7104cf87e8c10d61c6b0ae987f4c2e661cf30ef98282c3cd608eb04d585b8c38061ea50a29874b415d22b99055089f2afb131499044c8530477014d898e228267aeb130b9111a98586c1262141105758506c7fa549898eb18584c2f4a16ad3744877a481122352b744c55b43a3208990e2e92a242e4625b112e7857ac2c8d4a898ab685c0c9111528984b6855b42e06162b0b9585fb45dc20b5d05aa857742ad21d19044c871749113089d0fde85fec15d61c06a044c75842ec23072af84c71143f456f099cf8858aa9e130b5b238482bac3be23d62a384c2d6c3eb60aeb0af5873ac2b36091b19ab8782286132d8b1c10857ac60421f01046088d4aaa13158705c387e1c15d615eb0ff58586c13d61f9b3084c764466ae3d80bf04c58443ac64c090ec8852b42c36151b057582fac12f615870523877ec2fea32010b09859b42f1a08650ea9530263ac616110ec88586c15d61f070ac38291c394632010b0982194546d40098eb887ffc158a1f710e7887724648d57f18eb885b14177147f1aef8820c2f7e31df712e08275ad7e31da50b0887ba42a721ddb21f8c2bac2c361d90aef8c75c43f123a44a6f8c25b428e63fa90519853742cd61fa2acf8c25b417661fb30a398574c3fa60a330b15826ac2cd651810fd15dbc612da58412d588289c2d2e1cef050087db415da737104b285d9415ca15c90f6482b245b521c730539859cc12e615d305e987f4c1466086b05798542c16d608630fd19edc4178616e30ea182d14129d7b71bb4085ba41772244f14515cdc6c6e2154505e758dc6a36242710431821ac28d61c6b05358574c17a61fd30a19873cc3cd614ab05c5826ac2a661c190e7482d14294a3f1d04a7827947e821fc50be285b8c5b4e1c031c5087c84769e0982a138c7064c8e17c7198c78786c55e21eeb0f1685d84596d647185a28253c3a8645b10a529f6c43f46086b0a35871ac2ba60bd30fe987c2c38561e6b0475852ac171609ab0b7182794380638a10a299a48413057db185e1858142dc61e6b0ae982ecc2b165420a2d8c73a4c0420af30fd182f4c17863368a8d8c5ce411721ce9301082bcc168a08630fd182f4c129e0bc304b58d4d2b563096d35288218c10d6146b0e35829ac2cd615d305e987f4c28660a3304e985ccc38e61cf30ef98782c3a961ccb0e15858ac3cd608eb0eb985c2c28560b2b0a5582e2c3d9609ab0a99851cc866214ed2fa88e58a86637e313c98954c417725981182f93b02aa631d710fc8821443b6179318bb2944c4d5421f1704a282c5aa2630bb916d4855e49b217e3184b691944c1a21d6d056e85da43dba09dd0fb49b74413060b83311882c9c5b5162318eb887ffc806217013968871043b6214050ee885f4413ca15f10b89850942dc60afd2f108514a80631d710fff8200429e243813ee885b8c154a145304f285f1415fa160d0506820343e4234470b965f7467e820bf91b1b5b74629720ae50f3282d94164e1d710fff85c04e5a21c411414876c43ba217d10af885784657e6ad10b7187cb41626082d0f418858c12196ad185b19f34428a572d18eb88ff342f62155117ea5f3463ae21fff0e20876c43ba217d10af8857842e5a32bf0a16820343d0614b505ba5834612da17ed27a897d462e7208b9301053d463832695116d498084443a14a5167e85904284209e50e2085e743b620b7d1a34858143ba216e313cc8700c71421de10b3a8514ad2a31d71055085a8487021ce913cc852944d4616e31fa0820943d621778b328c7df428b146518eb887e4428a27380b528d1084b9c21797262854946176614730ae9828ccedc2166b1fe753146852246e132285514613e60918b228d56449b22739120288b6a42ce63f070fe9858844fe14051a3c88574c2de630c10b108c52c2e0228fb0b7451e4613a61cf30b8085ba42c422882b9c8c25b43dba2e650fd185c0414d6162117dd53646178e09450ae3556463a860b433bc08c3042c42719117328cbb2e3231d7104b685fb43c56092b0e9582f4c3fa60a330579855ac386616e90b7185c04585a1ea5055085a84433142918eb485da48dc264910ea182d0cf4824aa0b248c75c4d42209650bb2857243d920ac92d888574c2de630c10b108e044394216a104638589c3d8e6d110f2356c463c161f0b3b70876e417861fa30a82829ac15622fbab688c758c2de6080b04358c3043f3221e70b9082b1c3e4e1527185685d34437e161b0a8d82bac17d6159b0ac3877ec2cda1e6d05568b8ead4231d7104b690f84394216a1040085dc4c0221fa30b0282f0c380a76e10ae982ecc2b161db104f28d8b43a262296b008c25b410d6146b0e358574c17a61fd30b159db842816168b05c585fb416c60aa504f287a7455a943e1a2f087e8c10d60a6b0ae9850cc13a615f32170517862c0a0bc30e029db842ba60bb30ac585ec413ca16210e8985c046e5616e2bb70c25b42c561e6b1f9f51b862d4e39630b55826ac2ba61fd304e9827cc85c317010b108c302b9c3666121c093b04a70244e105a28733a89c3096d3fb08b6a438e615d3043587e8c3dba40e185e18b2fafec3096d31b087b742c0a0bc335b0891a45106221d0e20876c2d6c349c10aa185b8c8382096ab1b0c25b43f46086b0a35871ac2ba60bd30fe9879ac2f560b8b04d597984154a14a50b719808412260add04c15798613ca1d130b719f3044b32) (ReplayFast.packedGroup 6 0x58059310855c2d00b0a890ac4855c43cda37510b4d5001615821fb4bffcc57ac2d0d5ff98ab687474163a16df0e9b87b4c159a37c10af5827ac2d3609710ab88ff5cd3f2161b0a8d82bac17d6159b0efd8ee9c3c1145f99feb825c2f3f30acd0e1b567e6159a2790b4fcc2a24d99149f98ec882e44764e0b611140507e62ada15fd0e3a9d7a43aba08d8bb7cc758c837236d13abc51be63ac6161b0a8d82bac17d6159b0ac385aec499e1e08be7cc2bac2c363fd6b67ccd58c14d94cf9847e85e0ae9f32d8b04b885a247fae78f98eb18546c57a20beb0f498b3c2a1f309fd044e583e639d6159b11405fde62ada161b048d82bac2bd61ceb0bfd87d6c11321499043487ea4113a17e90fc058de613d61f5b044c8526413d229b6a6bcd6ba417057579933b82c54433616bb040882fac839169798f7d8d304b6b171798f7585baaa2f31d630b0982194162a6a7904fd877ec3dd60beb059d8546c3e4a098905c85a9e63cda166d0ec4826b4d0f162798b16879b43df61dfb057582fac2b36151b0ec882e4438223098ac3cc7b0c3cc56879a5dc8782290f35b591f3b879b4c0f3161b119099c62ff7315870fc382bac3fd6161b0f7d87e6c578147b98a668267af77317d1058256ee63af21d410ed452ee62b361f250575874eac773096d26dc8218c3f460b431bf8536e69372096cbadcc2f0c3ba217a30ed8829e42a0959b984b68fe7c93730b3d049e85fb2a37355310e0b586e678fe171ea0dcc561c170e1f870575857ac3fd6161b04f587e6c706d7ab98eb88758c3ffe0a75381c853642c2252d90ec887b8c3c2616d30b0d8786c1236151b0b7182bac3dd615eb05f58566c3fb60b7b0f838511c3eb6087b0b5d877ecce323aab053685ee42a5a14ad0f568782412121725058a822943b4a14a3244c824fc2f4614530bff8250c29061bff398c825bc145a143f0eff82c9c2d1a0a3f04ff87cd4e3b21eff0be2871e42dfe1fdf0e7f826fc11fe17bf0a3f9e0e4107e167f0abf85dfc387e1c510e465e0e639ea15fd0ada854d4381d7039bdec8263aa0731d7104f29df642dc60aa504d282ee4599d77d98ea18af5c2f4617f905dc5ef66c7b208250ea19ef24164e4f690e1b58f663ae216e3161687a94edb271d90be2872643bb217d9057487784178609490a295c7663ae209e50e1b8b6a43f2208510a0087c84176176d98eb882a842d4217d8a36cc2bac16b63aaaad6cde3a4fab21e1304c794b662ada1d630b08876442c36151b057582fac3bb6097b0ac38291c2d761dfb190095962e1b31d632ff495424939232011add57d6629fa1c59042c87aa453221660b3acc7f4c2ce62da8bdacc817c7f995b598f7d877ec15d60beb0acd8546c706d43599c4c877dafab3098f0ab68758c2c221d910b0d8786c2a360aeb0f7582fac2b361ddb04bd8561c148e14470b5d877ec64027a592b2cc584cc0b21e95358c5e966ce327399053685804168e152d0f56852b43c121f270b9282c543b4a0bc70be88879c1046086b0ae98272c3b961c8d0ac6581663ac616130b56821943a060a6d163f82c542a723f492ff49f824150a1d891bea5ce663ae267190536854b43d5a14ad0f04824242e4a0b15045287694bd3208510a2887c5c10ae21e70411821ac53e21504af4cc25b4386e50990eb682d0c10c6086b0e35859ac2ba61fd305198274c38e61e6b047582e2c28e62da90b719226428a6611914148ff3471f217b0a44cc770c1786142ea84cd6ba4a63215d30b55821ac130608630ebe8250ce63167198eb1824b43d2626770f045ac662d5a1d0305fa5cc662e4a202ea98cc75c412da1d630e39858ac3cd608eb0af885fb42dc609a50ac98570c28a616130a96824b414d961198eb8855b417fa5ae90a4e82d0c10c6086b0e358574c3fa61c730f3582e2c3d9609ab16d485b8c2b261403042982794178a17c50fe2857c42f1260190b4a87a542d1e16111796580663ffe7be9045a82432bfd3156d059485ca4156e16110ec889b9c3c717be98ab685e0c3afa75e90e9485ca4156e14b705ac8584413b622e70ec85d7a63ac6550919008584ce3d259e98ec882e4493d3141120445c7a62c361e1b057587bac2b360b070a2387824125a16c304c959ba6123621373d74c5d8417215ae984b6933a42dc61e6b0ab58574c3fa6086b04958ea5c3f454ce984b685ff43b2617ed378487e8af1d33da70e0c943a2d1d31e0b0b8582e2c9ed150e9859395aa2c1d30a0b0f3585b8c38061ea50bec53da63ae22da904f2852942d4a0bb90af8875443af14b69843482272e6d30ae905e18514ac6d3096d1b31919a43ada0b4339e488da410c60a0316d4821ac38d615d30fe9879ac171609ab0b718260c3d4a332d04f2886643f8a09e11696519a63ffe2c2d2ed487e8cba5215d30499855cc2b1616cb0415822ac2d560b8304c19d2a412da1fff040682bf4285a17c529d485b8c12d6156b05b582f4c3fa60a330565824ac12e617ed16d485b74653a32bf246054ea63d4a15c304f288da45b515da98435851ac38d64d290ae982f4c3fa61c730f35852ac171609ab16d485b8c170609830f528203413ca17c5057e55aa63ffe0a7525e487754a45273c91616934a43f465d290ae985b2c2d560b8304c19d2a6121a1cfd04b699ca42dc6096b0ab5875ac17a61fd30a1987ccc2c16092b0bf985fb439321edd13aa59ca63d4a3f9f0ae182f0c3c56092b05e987f4c2c160bf32ad08ec82ba53162b0f359a6029a531d7104b687ffc10d61c6b0ae987f4c2e661df30b15879ac11d61ecb04d585fb42dc60b8304c187a942b86090d0e7e8514c3932382d04a487782a4531fff05b1820943a8608630435851ac38d615d305e987f4c2c561e6b0b8587dac3d9609ab11f08243411fa09830f898bb84396a29ad04d485c04f7931d710fc8851443af14bc98bcb90b22e7931fff05a18218c10d61c6b0ae987f4c3cd61ecb04d585b8c71421c03048685df4130549c98efd91b2417d6141120e4c546c3b217ec98fad91c242bd60a11048d87642ad93)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d3141492f54a5b21f0f3df88223aa66b5015344a82e0c3d5609ab05e987f4c2f561c6b27729989412d979358eaa87ff4a02a1fd50b209f092a26b096d27ea94054d12a0b83166385aac135615d30fe9873cc3be60a0b0a25858ac38d617ed04ce82df43d3a1f7d0fea85b8c3b4608630e4c82f0c2f261c452d128fa44153e1e9f053b8283c105e0b4f36128263a9fab0bfd36ea5df5693921e6cabeac259c102e17e705b38759c5e1e1566a5eacd0c442a173d58e27874bc161e1ecf0ed287894eaf16dd5854f87a7c14ee5ad504b682df43d3a16e30ec98214c38061da304c78543410d615d304e9871cc7e427ce50b7382114d7e2082ead6ac25b42fda162b0e958574c14660bab0435870ccc42a28291f90853f49f2a2fb70e1b85b9c141e1e8d10f3871142e1a1f61041782d3c63163d92a7aac25b4f42a4855054f87a7c14ee5a550bf6858ac3c5615d305e987e2c2c9616ab05d5821ac15560a350b1a82e0cc42a0b63047e93e545f6e08550aaa8879c29ca164505228580c105e64250e1b85434e99216e6ad2ac25b4b8aa501505c1828d43d5609ab0b6e91052b8ab096d0e6e853742ffa0a350b718552c1226143305358768a90ab1e6b0ab58574c3fa6164b0b55824acdf2b4c2505c153e5616c62fb7042290c92cf2b4a950bc185aac3d5609ab0ae982f4c3fa61c730b158502c12966595304a8b38cc04a3b7cb2cadf25450521c37054f87a7c14ee16e73bf287594108a1c45041782d3c2e021441052082964141e7a959f6b8789440ee25c0a54ac274c2fa615d30fe985aaca9297c959f90828842fa63b7d0fe995256400e1782b24ac584c2d8636f0bc4ac5c349392166cb44ac274c982a17d2b84ac2bac2ec22ba0b04ac25b411a617831531894b42d561eab04d58574c17a61fd304e985ccc2b661c7305b9877cc14161c2b0b15875cc281617ab0e35964542fda791585ca85c02b22b096d0b6e85c043f465f090aa082d042e8214e50b32875942c8a0845052c8726481497a1584b682df4133a1e9d0b1a94494a02962158b7196ba43b261c450ba18768a982b15d30fe985aac2ad64fe4a20ac2f4c3fa617ab0e358768cbe127a24a80ac592c129615d30fe9879ac13564fe596e582e0aefcb096d046999b943ada2e652b729279439ba14dd0fd1851ac38d60a6b05e987f4c2866084b04d58552c2f061fd5047e8590410a949e584b682e0c13561fd304a5871ac3f4616dd2772c7f542c821700ab72cfa149af166e584b69d294954a0b6310a78ad3cf9ca52e58bf696ba45d1e162abe72c25b4591a76650f4e87df42b3a08630435851ac38d60a6b23228574c17a61fd30a198274c2b661cf30f058512c13961dcb0b8585a2c171609ab0aa58a0a4598e1c8d05c18e2843faa1f930ec985c042eaa1ce90e2085634e2ca47f10bbc8e31ae2cb1d713f328e31c3fa23ccebf32c75c41772083105bc9a692eccb096d0bc18a5e42d561eab04d5856ac598e15d305e987f4c286617330e79877cc1416144b0ea58732c2c56140b0b458232c2856094b0e3585e2cb3721fd50fd18218c3b260b930ee182f0c173a17010baa82ba4288261a524d2826d42e6a177532d28d63c555a2d2d0a1287262cb4b1d71054c85784cca269a585b885892934b1d710fff85224145961a58eb887ffc13ca327d0e4c8fa44b54a17750b9a826d42a120a2cad52c75c4109215e0a552c25b42dc62fb70ae9858acedc217ed04318bfc4694174a584b6879ac2ad615d30fe985aac10d6092b164c85e0aa14b37c11ad8825c2814b1d7104b687ffc3ada1d5505aa85b74436a14310ed182f842e86151305b187224165a5c24a192c25b4b24a17ed0f15824ac17a61fd30fd5855ac14465624ac92c25b416fa1e9d18368768aa24b164b0aa58574c28661e6b053585b8c3b261da2ab12c8aa43b4566258b6e918963b467a25848985d0ab44b096d0eb682df43d3a17550b718770c3b457c259dbe82e0ab84b15490af85b0963b4a7024a612c25b42c6a281b051a590962c6a60250aa089cac2c5568258bf685ff42dc570258f1285ea4681d602584b6858d4146a30a10aa085fb415221cdd0b598bab417057bc5be6287cdcd78b514505109f7142ba61c7316719d712fb8b164b0b558bedc61424d78bae2c25b42c564ec50b1a8252c2a961fd30a19826ac14d60b830fd18218c3b2614dd3b7053b1612da2c8d0aa085fb415221cb30b5987f4c1466094b0ed5828d439ba0b82be62c57243a4273451dbe85e0c652e1d71045982ecc818a1c91054887ec43c921d091c08503163ae21d33045982ecc2b16164b054887ec413ca16350bcc87424156a1e60b9a2c9d342c6a164b04a58574c3fa6351b0e598b682ea8b09d70ae4874842c8a5145176689d3428c229db0b1a5451612da2a971dbe8218c2f060b83048987a74b5d156458b22821143bad46458435871ac2ba61fd30b15879ac13566245a02282e0a848b156d0eb1879f42afa1e38a622cd924156e08d3181087e04111e15310ac7921166fce21e6b822c7ab438d950458bf685ff41705404584b68500c3ffa16e31a5085fb2ef0b17690bf655e163c7a1499044c87ea417821f80b5c2cd72c3df54b858af587d6c755553858be0877d2c70b156d36c28758afb0b1c873ac2894c2db0b0a430b218798aeb0b168704c3857ac3fd615fb04cd859b42e920970b8c2cc4c42bd6171b0b4d87d6c100e157104e887304b50956858f318258c10ba1ec2bd42d33e42dc55a859b5085262d50b156d0eb187474163a167d0abe85b7c2a1e14c50f6982b34d80a4d050f1292c1415d61ceb0acd878243d5a166d04fd857ec3dd615eb04ed85a6c12e21571051887e0411821cc10bac52c163a361c9b0f6d855c4da0a17590e6082742da0b08c104e853416b40a1f5905ac85304a20a0aeb0e8d8726c920b15710bd482742a20b1ceb0acd87e043c120a3104b885a6c2bd60abb0afd82c541192166cad02c7b6c13b60aeb0f758566c15361cbb0f048c59c12e16c058e929a0143eb209db0f7582a6c13f6) (ReplayFast.packedGroup 6 0x69f9058a87e043df609fb0af58505cf75a0aeb0f75821ec100e17070f06825c439b61ddb0f9d825ec2b0e1447058f827042f82691dbc36824d43a6a16990f4c8517410ca6494af0ed2874297214173b0ec5c34d3f1561d848d8576c15761e910eac850e416294a1d8ab68758c979a1d0d35568d29c3cda3351058a87e043df609fb0af59eeb429aa0aeb0f75821ec100e170704b8824d43a6a1cdb0eed87cec12f615870a238270428ba786d044e85b0c2d3227111b788584afbdb43cd0b09577b6e2da31310af5827ac2e36169b0fad820ec2a76087b0403855c412e23aab36c696bb49dda20e7245653bb6f95a64ed25e68782458ae55cd04e856bb62d4665cd3fb685794e9f264ed0f049c0b458ae1fb904e8873044aee3a16b276c758c2b361f9b057587fac3df61f870b36879b42d5a2c30bfb6c758c41ce1e090acd8766c3f360aeb0f7587fac29761efb05ed822ec2af61f87058a859b42d5a16130f099deb4ff5a496d1ba08dd1c2f8209c13c36525b6db9a09d0b8b6c77c4b15a6aad1a5382c54f75a157104b887d443d121e6d19a887bec2bd60aeb0fad821ec100e1ddb0f9d825ec75561f813ed685f04138265cd040f9e1b62ada09350e9a85174113a27110eee95eb280db0bbd1c515feb6108a1c4529e68dd043a9d77adab7290a32af5b093105e0878e438c97bad8eb18726c2d3625a10575857ac2aa6158711db5f6b62ada1d630ab8825c43ea208d10f4487e043cda3351049887bec2bd60aeb0a4d85c1c2d0e7f8d0acd8776c3e7609632e9687774825a1ee30e325aab615761ebb0af587fac2d360bfb2c025f2b6b15a31310af585c6c2d3670ad0ab8970b43e0209d0ac56c5a243b122b26a456cc6c43c1170ad8ab68758c13d6169b0b8385a1cff1a1f810ab88798c3fda1c9323665ecb62be22ce30b7085242965b0abb0afd82c5411921c6ca196c73f414c2327cae96c55b4aa5a1e630ff687b0aaa5b7f8d2666857ac2ae21e8934e65a4b660421f810e3282f0413824244a096c55c412e248cd3d66958b413821e38ab16c2f041161662d8f56874342cda1efb0afd82bac2bd6097b0b4d82fd43a920970ae16c55c429f21e630e4382bacc85b1ceb0acd8b15c3c11582d8b8385a1cb0f1482dad0282d62e05b15713fe6825c2c05b2c57046887822ff9b68cd181057f362f521e250b7c53f363ffe149ebbe6c57c4394a3f40b3e6c584c8db21586bde6c57ac15760b871fc952f3612be65cd058f54f363f9e1c2f2e4650f36125a1d0d19a85773614d21f80b6e6c73043ea2397112bb5573639822576b2e6c7754b91945cd8af5827ac7fad59cd9b5082262d39b1d63055d857ec170e0b151a68871b2fd9b161b3fbc82bac2ff636a0bb66c55c4919a0970b366c7af412c546cd8a6887b0af59b1e09045887d44113671790fc054b3613820a310498878242ece0a890f48533362ada1c9b04cd82bac3fd617fb04c393e32d19b16312726523362a625e4cb866c266cbe9a1feb0b5e8261c12c55f4d8ab68726c13360aeb0ff585fec130e089d0ade8258ad69b156d0e7585fac15d61feb0e438501c75b60962b6a6c523470414d4d8b439fe342d7a0962b2a6c561c170e1f870575857ac3fd61c9b04f587e6c2ae209712f26c7e043c624e4d8fa887822ec9b1c870f438261c15d60beb0ff5873ac2ff608db04cd87e04b50a1cc10ab857136608e1e18b626c5f14989b08610fcc5d13614420a350b1a855d42a820890ac26c231429ad684d8422871143e2e3741058b581362a621f80a026c5ef43a697f8d8ab68201c2d0e4f8d844e8258c10ba1e62b3c6c55b43eaa14ad049a874d42cda145d0f7d82274871b0aeb0bfd5f63629aa1f80aec6c572429216d8d8a56946329b1b156d0fad8201c2d0e768d1b50822743a460962a4c6c5c142cca1d04a8c6d2604295a25630a98878c4416e1e08a746c708c3b19768d8ab696a146d42155d0ab15ea36295a7894ad46c74842b9215b0a546dfee493923076a946c599412ca51b8a146dbdd416c6410cae46c25b43ac675f50f62827142b8a1dc5041382edc295e0baf0bd7821bc38de0b150469852ec39760abb057587bac2bd61e3b0bfd8276c3eb67e0d3186875b4e419630db7ba82d8c821a750d254a9cfd4f9e9750d84b6875f4f42a1e9d0fbe8218c3fee46450fac97bd43ec208e6a086d4b9412d97e0d8ab685914108a1c4529fa85f5c3b9e1e4f044e8a04c17d209310b425c8362ada0b5d044e94fd45cca56e517db8574c38e677f50ebe8244c29fa08630ffb829ac3eb214330fb08552c11ce2ce31f9099094a28977f584b685e0c13561fd30e3587e8c2dba2a6339facfc84efc953f58b2282114388a17d70ee78793c57462812bafac2c9c12de7774b2fac25b413a61dd30be9870cc692e15d305e987f4c1466086b397a57bd612da3f2105108774c2fa61c331a4b8aa5c17a61fd305199cbd63896156b0e95968942fd97cf598d585e0c4a5a16ab304a8574c38e65774a27ad2154b4a978f584b68274c2fa668950ae987f4c29ba17fd0435855acac496f75ba5292a929eeb156b0b715ddd6393e7b74abbacb38c76fa154105485edd612da099f046999e549eaa42750f35855ac2ba61fd30b5582eac10d617d3049582e0c50523f2105fe929d42fda74a50fbe82114388a0a9f0f4f829dc386e16e70507820bc169e170d35f88970294eb096d0eb69d1d429ba4624a13ac25b4a26a1d6d3c9a91ed488e974758e229f6d45cca3f20a23ac25b4af6a1cdd0a6e85ff42dc609130ed1821ac14d615d30a198274c2a964ee4abdada2547e4216e6a3dac7444fb6a75b52eda82adc2c22170d0ec892e1412357db58e229df92bb6b75b52c5a82114efc975b59c888200ca02a0b830b5587aac135615d305e987f4c3be60a0b0e15823ac2f561c6b365a853f42dc615c30f528514c9dca1d7104b687ffc13ba0b5513e5825242e596cb58e4c9e89412da1da3043187b742cca1dd8ac5ac25b4a66a0bfd0a6e85ff42dc61e130489853f42e1a1da339ea821ac2ba6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c1043d8201c3a6a09350a2a8e28acd471dd53dba87ffc9b861e8d05a652a8e2ada1f9d0f2e85262c547150d265150a8e3ac61d890b9289e2c38d94ca3ac569d7f2e9471d630fff87fd4d84608df37118587cba4608d10492855c439360a9b0b4d8266ce19a0aeb0f75857ac3fd61fdb0ac3828ec15760987058a8594c8e7a7d2384618584aba4754bd0fa887a242d1261fd058a993f42ff61407057587fac393617bb0bf5825c43f0217c120265b88ed786161b048d8546c15d615eb05f585fec2d3616bb0ab887d4411a21e890b44993f416296c23ac569aab4ebfa0b153dd6855c4d3f266c30a0b87834163d70238eb198f0c2d121d890b92855c43936169b0575857ac2b0e15fb0b0992f0c9f996bc38ffa9c4f2978716ad0e365cf0e53e20b04a9e1d5a142ad963c3a5019c80c9c864fcd32e19370e2e3e75c384cf87934103d65c3a0e187a242ae21c9b0b4d82bac2bd61587055d9bd0a83871d0d3556879b4162a1efb05758561cee8566c38ffa9aab455760b153dd6855c412e21f51046887a243f0233510f3685f04138215eb0f7d827ec10f608070b8382bac3dd61cdb0eed87cec12f6158728a15bd0eee860b14a7a1c74343cd97743b721855c412e21f51046887a24c2867ffd0be0827043e1a33510f36857ac3df609fb043d8201c2e0e0aeb0f758736c3bb61f3b04bd9450e288e4c9cb0a1c758c604217a50af59f7b2dc871d0d3dd65390edf066643292182c52cc870abb2741857ac3ea2169b0ab85290e39fa0a6122215490e3ac678430f7197a0c3ea215710b4d857ac9f9a1e2d34e65110e63561490bc21c758c3ffe161323c187d442ae2169b0af5857ecdb055f838b4c878e2df07158732a682bac2a6267838e4d825c28f071d6326c1825c43936169b0575857ac2b0e15fb0b0987ffcdb0750030a4f5360e3ffe15310fc0873ac15d61c9b0f7d855c43d123a2b0a4f5460e2bd23a20b0c1c25b41086144305d157a0e3ac616532b4153a0e29762a21055d55a0e3ac66c8304b88726c2d360aeb0af5873ac3ef60abb0fc082c542aa6312cb641c7ffc2a621f810e7582bacc1061c9b0f7d87e342ae21e890e368527ac1071d63318182bac393614bb04b882c542a6215530fc085bac3bd61eeb05f5823ec2ef6262ab181c73ac16f61f7b0fc082a342a621c4cba81c5fec100e14070575857ac3fd61c9b05cd85faced9951038b4f85abc393e16e705938a424131d4e0390bd825b2ec071f813b2693bf2cc070a732301c2f4c3e657a03982385c0415520918a501d6cf4e407740327e65480ecffa162333665080e2ada1c650f1c828f460214c038fee85612e807150d3afe5500e3a1a151eb201ca5442ad944038e7585fac15d61feb05ad8721cf5f9500384968e8aac0071613046187be2fffb1f81133a822c2dffb1deb046d87e042fd20898b3fec758c3dc6552d0b298294c162a0abb0f5d857ac3fd6169b05fd855c43d121c6cbafedaab4162a7bad0ab887a2466a269fd8af5927f63eb608073e7e547f6162a61fd8a5d82aec15d615eb0bfd90bf29dfb1ceb0bf582bac3fd60b5b3d7ec501c81795afd8eb18554c12a617f4b97ec75c4396616733d9650bf63eb67cfd8b43902f2b9fb17d3344a87f4c28064f74aa7ec27043d2164fd8ab68758c3ffe1ff52d3e9ddf42c3e713d2c3e8246c2ca615eb2c1687fb4ff19777d8ab68758ca6fa16bd3f3e8594c387a16131515874d2a6fb156d0eb1822742b7a7e7d0b298584c2b0e1d8705c382bac3dd615eb0e4d8221c13d6302104b89813415457e7db8668258cd69a09710f4387e042f820beb0a3d874d2b4fb156d0eb187ffc3dc6587d0b0f9b6f4108e1447057587bac39d60a870fc095cf49d7a089cac3ec7ffc3c1a713d0ef38586c12360aeb0af5873ac3e76097b0b7d87c1c2d3630210fc0825c438ca14110a9885f042b5a17f50a8182a8cff196dbd8ab6946f4113a16bd275e87e0439d66b4d0575870f42f761d34a8dec56f4ae7a3d490f4382cd4dd7b0beb0a3d53af62ada16d50b5e874d42f76147b057582fac12f616fb0f4d87a1c12e209630a9882704107a15ad0bfa552f62ae264bd8e4d87a6c13360aeb05f587fac2ff608db04c3902f62ada36a13b468258c11320a3d044e55cf63e8615bd0ab151cf63df222cb0fdc56cf6827a15710b4d857ac15764d3d058a50cf628160a58be9ec73f42f063c7d0e2c534f69f9a150d3dd6554f6df2a1782b29ec25b42c561e6b04758df142fd9493d8e2a87e02e27b1fff0f069eba43bcd413d8fff87d4411a21e8905448527ca93a1c770e4f85a7c3cde4add3b0e85434c479523dae468207ac47b156d0eb19aab4694e1e6d19a89b634162a1f810f7d827ec2bd67bad057587bac2936087b040385c1c290e302104b88736c3bb61f3b04bd8561c13b6167b0a23958b4138217c1264e9c7743e3e7edd0a4e822742d8627110e328584c2a061e391b7885a62e3bb08e504229a1342b9e53ccbf6ec5abc2ada26173b4e85e5cb91a1fed38ce8549c394616992ef652b763ae2096d0ffa9aab4694e1e6d19a89a7e4162a1f810f7d827ec3bf615eb04529eeb415d61eeb05f5821ec100e17071810825c42b361cdb0eed87cec12f615870a238546c2ba2153104e085f04ecba4c9d34ce9e674108a082310f3821ac2ba61f0b0ee5858ac2a0a0b050bf685b1428a209dd2746857344c2e785cbb2ec25b42ada1d6d0a4e82274993a699d3cce82114104621e704358574c39e61f0b058289c4438ca14d90e0c873a2f0bb4c9d382e8549c3c1a1e46b82ec75c412da699d04229e674104621e70435871ac2ba61fd30e398782c3e161dcb0b15879ac171615f10a8282c142fda1db904ee82e3428921d2d1fa085b8af33b141f0f0687b9ad33b1fcf0f0694b32e33b156d14488758c3d3208650b098f5243dfa1c74bb4ec25b42ada1d63044e85b0c16ba27110bf68584c2c561e13398c8574cb5d21d7d180e532762ada691d0eb1552762ada1d630a6b851bc3dbe09f70bf7978743fea6aad1a53879b466a2) (ReplayFast.packedGroup 6 0x17fd27ba5782e12da164b04a5940542ba61fd30b15879ac135617830bbe823f4d049520ba2319aa4ac4171d551e905082e3aaa17ecbe05d402c10ca0b150e928782438221ead0a6487a44f666095914c45202e3ec27ef2b805d118c87c5500b8eb18584c479e0b250fd29eacc3c114ff3bf668db5aefe7151519008561c170e7bf38575857ac2f7625770e8694fce2ada61d305de8757416695df38af58c4c49b666cb2baf9c23f4c86616e2b2f9c22cc396616b318d58574c3fa60a330b158252c3b566f94bf79c58442b215ef384b69ebcca02a0b83051a826ac2dba238abd79c25b4b8aa1cdd153152bce2fa217b0b979c25b42c8a6cf30bf6853742ffa6d72b679c25b43ada1e9d0b018764c174544f3a23199d8af1e74c331900563ce2ba61e6b16e5523ce11661cb30b598574c3fa60a330b15827cc3b562586bbb9c55843f0157738f3699dce91a6166ca3b9c25b415ba17fd0a6e878642de615f30ae9850cc3cd60a6b36b9c5b8c12260ba2bab9c584414715573bd3985e0c170614fd0eb8825b42fda17fd056e878642de609f30ae987f4c3cd60b8b0b7187314158a09e4bd39c5aac135615d30fe98274c13e63b9b048c509ce3efa1ca91198571ce2f060b830fbe8bb82e8e7150d3ca9921cac8e7170d2239c59b42d5a1ead3439db2cc3c1148738a56859b43df615fb0575857ac2b0e168727d9c258cf7661562abd9c57ac2bf60b87183b5eece2ada1d630f118548c88a573b38536878b43c123f910508876d417e96db39210927f29b67268711159954aab671ce70a46859ba8b671d6330fe82c542e4a16130ac3988cc170d61b38e918561283671cc10fc05faced3260898af59c2b945b522b2b05c15dace3a56365b3359c28cc8d671c3314145eace16c2561d0f4887ea46ced72b38a0187e4c17c21548a159c27a42bd25192ae59c821c29cd6cb399db8758a996714790edc5d2ced3f22d8aaa59c5c0c3eb60a0711a55e2ce173617db0f0487e9438220938a859da4b412e160b38e438261c15d61feb0e758566c133676ccab99dbe0c640167338bf58a62c11397b33bf66855843d216b33841d858ec3f7216f8a999c786462b67784a199c71ccbfa615d30bbe8aeda9a671d6305cd87e6c2bd61feb16a887e1cfa4569338e30852429267602d0ab85c4ce3d721566a899c2704a70961338f56828444ac625a10518855c42e1a166d1176877ec3f020beb04608546c132172338acd82e6cc4670aeb0af582d6c390e5432b619cf49c3c114c338b8695422e8671f5b2a19c201c817964338b598b1ec146617fd0ed582e0a9067096d0494854a46b1d6033b25e9e74c12e17fd38a868f1dabfa7096d0e39859cc2ba61fd30b55824aca0897bd38bf085242b7a71d0d33c65af4e3ae2096504d2857c439420aa10a485f74e2b9209b0aee9c76942d096dd38eb182e6c2bf60b870f048dc4c38d979d38b188e5c49b1969d3844e85154166971d38e869bd4aa3a70bc1044c5874e2ada09eb0fad821ec100e089d15d3826f43a6a16d50b1e87e042d821f18a569c705c85a65cd33169c7394daa542d38ad88539417615cd385d987ecc10e615d30fe9850cc2c5609ab0aa5954f2d1a7164520695234edca61d62b869c56e4a1a7446325715834e2daa1f80a069cb234f42a252cafa9d714c2ac56f539fc389a1ccaa6157104b8857ac173615fb19a8859b43d1217490f0458d4e39aa0ad5044e829543f016d538f728b72c3cd629b528dc5954e100e16872d295e54e3ac617fb040382bac2bd61efb05cd82e1c66a2166d3729c78b42c5a27510f045594e5256089cb329c53f438b14653844e82954fb195a538ab69714c9a9a15630e9a82cd4387a095d044e5714e75b6156cb629c58842e014c538ab68758c3a4609232229c22743e861612ac29c24f4167a564525c9879bc12da1c770e4f85fb42c561e2b0e958574c17a60a3305d98222c38665392a5c9c70dc2a9a171ea9c9c75c4164e75930428851443e2e528d0f025d64e386e082f0b8f85f44f32715c91aa485ec2d327156d05f4877a4a3275dcd044e5864e2ada14690e349bff411396e939898857ac13d6169b344996a4c58ae7184ad49d93b43c116a93b3b190f8c3fea31310af5827ac2d36083b0a9d855c412e24e1304699784cea2670933449c2c5441ce274eb849dd3e4db1a4dc33d89821dc3c3e0a6f0a8f8765c2a4e64ed3d7187822f6271e0d05f387f9c29ce1e470e338799cc9da1e0938168b15c3f722a16ba89c5ce43e7214b92f719784c922674f90b735244e162a20e710a58a33c3ace66130ab35784e2bca0b4924565384e163e1e0d25718505acc271e090acd82bac393614bb0ab8825c4162a6a6329315084e3ae216ab0f558574c17a61c730eb98ee2ac827096d0f8a822542e5e1d6f0e77829bc3faa50150b258252c2a9615d30fe9850cc3cd609ab05358aadaf7c71e2f10f38567ad7c714b919708aa5c1706744d0b0150f8e2f2e169f0e3b9db8c2e721f390a5c85b9c141e098f0b868c38c90f252d8b8f1c218c3f4663b90ea18770c48595ee3843c990b4f9f257d4bb71c5abc99c64dc30f379f38af5c7702d162b87ee4742d4ae384468c4c4a14a2d8b157891732f9c76ce30f8f9d7d2d9c71c1f291e5338e2a1a6d8cba71c5234da9a2d8b2852857ac13d6169b1feb9d3e42c3620e712985038eb7721578bfb1c55b43eb6080712bb9460c96d1576398238c1eacec71d0d1898857ac13d6169b043d8201c290e157136b1825c2fac70b831016994f2dac76d8d1e3b87824e05a174905a4828c441ce166d0fc087bec13f608c1056089bc415d61eeb1433824d43946167b043a8c42415ea2c7eb531c58c43dd23cf70f045498e3c12159b0ecd82bac3dd61d1b044d827443e0208b0b231c2984fa7944638ef882424e04617530fa98234c2dca74a327e698a8c29ae146f0f6f82b7c13ee08670bf78257c2dc61e6b0ae987f2ccd460b1f32d185a6c2bd60abb0e86962b4f75a0b14b2d1c55b42ae209710fa887a243a1a2abb19a887e042bd6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b30b598574c17a60a3304e9877cc2c56140b0ed585ef49736150f0a7e8709451120a5918d58760c38b2169d177082a628fb7156d0eb19bfac163a167d0f3e825f42afa0a13040e8578c2fc61d370f8685314287e0b7f26cd85ef42bbe153f25cd8543c98b608b30b598574c146609d30e39873cc3be61e0b0ea5858ac3cd61dab0b9a8b72c2dc6083f04bf829fc10fe0bbf2435821e43b72535b2dad91d6cf2b628890eef874fc9eb640eb0e01983a4deb734690ec153d6e167e173f0f9f9056c117d475b94449f96cbab55b5b84b682e0c2f0617fd10ad54d6e38aa32db059a9baf43d355d5ba0ad822fc3e7e173f059f874fc3bbe795bb4028538438360a1b057587bac1536642ca0add396c297d7e5b8eb882b847d7640eaa72dc213c15323afb0bef87afc2d7e1cbf0edf82f7c3fbe1ee904f487ee43f02143b05f5877aa98b70a910e4885e8439c2705b0e2a9de6c166a394b38355c16ec6d61789302dcd29c3f0214d50e9a877d445c617babbcdccb6c38aa0a9b1668821d2f737156b0fe985f4c51114b9b8f5c9b014fb0a156334c59c1ac3d8615eb0b835366e3ae26c1b3e0d8543c15221c91227585e8439c2084f3d0d872e45b9616e3208d82b3cce3615d304e9871cc2c563e5b3d0187bcc13e60bd30fe982ccc171609ab05c18214c13ca0bc50f8487d643cc215f10f6d8276c2bb608410bc482bac3dd615eb0e758776c3e760a9b2859824e2ce371d710e9985bcc2b1616ab2e75874ac14661c333d0187cf4d6561d83042982794178a1f090fac879843db609410575858643bb615690f1c5046e3c4a1f590f6d8276c15d61eeb0e758566c15367fcabd0dc79ac2ad615d30fe985bcc2fa6092b1f2d95d8af83708b32c79923cad837681b16e5879ac2ad615d30fe9822cc2fa62d6ab40dd23cc1522401b1f2d909ccaae5401b8e95828cc38662888b7f5c25b43ac646eb0f6282714176e17d70f8685314a9d6662b058a983ac2bd61eb90e47857ec3fee280713b5859b4116616b30a968574c14661e6b0475876ac5b9616e31a0887a94380614530ec187d7442b546eba57587434b5d779532e29968aa95d716d70f86853147ff562eb8f869e54cb8a67c6aae75cf96cf4060b830bfe8fdeaa9d70abb3275c57accc5544eb8eb888e84ced63e5b1dad8e7b45b4215f0b075c2ae4a3f940eb9403822cc156615d30a19879ac2f163008b3b5c75c412561d2b0fe9828cc2ce61c331083857c2c6d70861118350dae2ada1d630f478703c155e091f0e8f851dc286e1cb90a6285434e8e6224f3e65878b42bd61e6d0edd8521c2d0e1efb04fd8258c15d61eeb05518561c2cf61fed0b09879542bfa1c74be35c5f5c3a6e16d72d15531ae2c561d2b0ae9828cc17661c332f45561ae1522086113ad521ae9c56706b85cd857ec3cda166d0f1687824fb0a17490ab1825c43d860a9b0f7582c1ab757156d0b4d8756c3eb608070b439d0ccff1a0971044e8558c1572155d0f8c82f04150a1418acd5c7ffc8d5616290adb82ddc3eee0af7056b827dc117a08770f86873343e8a7f2aa355c7ffcbe5674ab26dc8fdac2bee16df0e378237c13be1f37058f87d14815574ab8fff87edc115e08ef0577857bc2fde1fd7045e87d1414de40ab8f869fcaee2565a2aaf95c7ffcee56592b04775dcae3ffe4db91fb58237c3e6e5b2b8e6682c7ad657162b04958574c3fa608b30ac5822ac2ce6156b054882bf42dc61c610be29af4c13c9592b8bf787f5c117a5acab895c54546402158705c39f8ae15d615eb0bdd99b2a9c5715eb0b8385a1c8455662b843d9954a8c571cad05569a1cab4571f0d3ca99572cd05615eb3115c21ec9f95422b8f618558af8571d6305698534c2c254c2b8e3a910ac14f621831900510ae3cda34910e3a560ae2f8a09e4b415c27ac45da15eb05cd82e1c91a63350bfe5c5d1492655fcb8ab6901b49f97156d059a874d428aa1c553de5d834c11395bcb84f588bb42bd61ead05cd9cb2c879a1e08bee5c71cc569e15d317db5372e2c8a1d4d1c065572e173615fb05c399dcc66a159cb97889314ad397170d3bea5272e2fde08bd20e55472e291a74b33a715072e89e6700abf65c5914117a6412b765c7434a59676cb8af595b2e10f666cba9f9895da8d971cfd053085ad2b5971ccd05375ab2e2f521e253c655cb2e70561d62a965c57ec63067ccaa165c74943c117ccbb6598c4c2b9971c2937a95b32e1736538aa665db14c12321fb10ea085c02899770450f045e32e3dd21da5058a852ec15760aeb0af585fec3eb63260afa5c75c428d63fcd05e982c242d161624a3a5c55b42f5227090a4c87464113a1ee9042e9acca869730650b555f52e39d609eb0575857ac3df60b9b32395952e12da164b04a58552c2ba61fd30a19858ac13560a6b0bf68ce1417056e4b9de3828ea9c972c2b19005d92e29721d2125695992e9496089d0af4878e43bba0898a525c21a495461758a925c2bac2bd60beb0e7585a6c2a3645f90ab85d12e3f521561046c5912e6e5a15f4a225d0acc2ad9784b85ee87a12b097170d0b08876442c361e1b057587bac39d61ddb04ed828e4cf1609e90fc059e2e3f5215610eac5ee2e3dd2562cadc5c860c2c356b8b8fad8281c3f7a0b18a9c5c57ecc8e5638b8eb187b14138a0b14aec5c758c3b9a0bcd0ebb87dbc38be1e5f0e369a7f42bf5698b8bd4878949059718b9b3b87a42a31715db3c598749416c21f58af45c817c3f616e8b8f488bb4493f9768b8f749774aad1764bd0f3859a2e3c461cad0a265ea2e59f21d70ad45c93e42e016a8b851485b9a951714b934858fc84d9165e0b0b1a876542e016c8b8f728b72c3cd6548b8ae9822cc89170a910a3085c02b1174b0b1671871cc2ce615d30fe98592c2d56092b2a9e5bc2e3dca2dcb0f35855ac2ba61fd3045985f4c7e421c90a585d97cc3921730ba18594c2eb9fa0b7d254a50c2e5052790abe85c592c129650150ae987f4c2c561e6b04d590112f21779150b1a5642e159a64bcb485d2a5411fa17d327019a2543fa6) (ReplayFast.packedGroup 6 0x1eeb0a96827ec28d95a97852885944101214090eab8235c142e16710f8687d142d3625a11593857ac2c5a0bad39655625e3e6e155f0a338735c2bee16df0e378277cc24d5f17b4159b89ade2f30470e198811c7221571784699b19c3c2a15150b698734cea2e7d17328b852f445c23046be8bc22cc541215d30b15936e2ea2f1673281388442ca2f1d0d0eb8825b42e064ce73d7391b9c29221ce10570857c4d08e1425042082904388257e71c2d971cc2d561eab12cb9084c2ba60bd30e6c82b643db21fcd0b958502c64fa26410fbe8fdf42fda7d6305ae8570c2bba152d04aa851b43df60aeb04bd8541cea4d57e78f1e82cf49b72162b0f15824ac2ba60bd30fe9855cc1016158b0a75855ac391226410fcc87f34585a16e3056c82794134614530a96851b43df615fb0575857ac39d6087b0fc0853543a6946e785889cb9af5cf1d6305db875dc3dee67ccb973d0b9ca5cf22e1202358b9e3bfa1c74a173d36e43a560a330e199011a99cf156d0eb182c743cfa097d0e9b9769c3ae214910e7082b842be268470a1282104148279671c2d971cc2d561eab0ad58965c2ba60bd30a1982b643db2140b0bc58279464fa2641042287df4125e6267329e5e59e167a4db90b15878ac125615d305e987f4c1016158b0a75855ac4c824c4d161685b8c15b209e504228268c125e14533133cc0842a5a15eb0ebd82fd2d8cf156d0eb194a9c3c7a14bd26dc858ac12561d2b0ae987f4c146608b30ab9859cc386672a70e8687a7cf8d67da7058e879f412fa0a13144487d142922500704209a11afb4f6da73e355769e10c26846b6d3c55b4934e1d29059482edcab961f450af587d6c3e3149a78eb88a22429220ae10af89a11c284a1c410e4487f343cda1efb0afd82bac2bd61ceb0bfd988aae54f54a70eb154a9e70b622e110888a824608e5c730b558574cde4d54a78ee682f343aee1c5f0f2f871b43e1a1efb0afd82bac2bd61ceb0bfd9989ade4f1e6b1a0887aac17a61d730a05850ac51121d710fff8524415c215f134238509414821c41132088042ea4f0b030bfa5549e10fa09a70aab823dc175e16ef0a2f8537c2a6e61278e1487c34d0561f453713dc4ac9c4f55cb3ca9857accc4f087b2fe55189ed84e0adf04698ae6c2d561dab0ae9828cc38e616b31671961aad84f78270f9b87fbc28ce1cd70e1497f1af04f602704e48b38c4dd616732813c83249b716027940389dac9b722a08afe3d1f1c500e276b1504936e43c7a43c6a3e3c272459c626eb0b39878f43fa6092b26dc90f1e2abe46aabee3c5a8c3da65a7b0f579d71ed38e1fa7046b85cdc3e1a1c2935dd5a71e3a1a096d0ab68758c287e677b0e8e82c7410fa167d0f3e825f42afa1ea70ad38755c3b5e0aef042f8737c103a15e30e9b870a4298a4d073ca3822cc29661cb30b598574c17a61fd305198274c2c561e6b0a0587cac3b56304716e585ef4a476486b29ad8543cff0e28892abd8213cd08e50070520899042dc627cb0e01823743b061f7d055e5e51e12da4b870bde948ec90d6535b0a879fe1c109e500738239a11c10c20a410a48825942eca2ce30e39829cc2ce61e730ae982f4c3fa6143304058582c125617f3052c8b2043efa08dd0bf65a11e2e0231bb04505c11e422222e116719011e51121490bfc3c2ae4e80e1f8104f48226416b608db057582fac2b361e9b3fe552e1e608e1c2104e98774c2fa61c330ae982f4c3fa60a33040582a2c2b1616ab0f99859cc17e6156b0e958b38c5b963e5b1cf692a54d12a084f054c90114cc5a34a72143905ec2a1e1cb93602894c496094287843c9821c292217a13bcd87e04122214d50efa825ec2af60aeb0f758726c3b367fcab043c75c4162217e105b887924f60e09e50b8985b8cb6b61624bd83c75942f0a0a19049787e646e821da50a87857ac39721e251be85341efff65506ba83cd1842cd95507a28385ef490d54507a5039841c15221c910bd09de6c2f7a5006b083c7b9459c61c730b39825cc2ba61fd30519948ec2d56092b05b5995ec2a1d4a078f1e94d6ca476150f262d8b38c2ce61fd30be99c01ae80f1ceb1a5382baceb0a2fa705ad8558c39f21498b803d001ca00f1ce133169816a800f288904485ffee11661cb30b598574c3fa60a3304e9871cc3c161d4b0b15879ac39161dab167185cd45b965dbb041f95dec3c7a3e5b291d8577c2a1e153f2435821e4a6b6795b0f22876e451121ddf0efc874fc167e173f0f9f822fc297e0abf387d87ee43fbe15bf0fdf871fc3cfe1d7f0fbf853fc15fe16ff0f7f827fc2bfe13ff0b1f87c0c3c7d70fb8fed820ec28760aeb0af582fac39360b9b0ef5924caaef7557b391d59dee2ada457b054a85a54124e1597041b870a44a9655caa1bdc25ec2af60aeb0f7587bec3b0e3076aabdd6d6cacf5657ba0bd85e0a8af7517b0e148285c2dae17472a3d8e182a2f7707b25759b9ea82f75b5b13be5f9ee3c720be50e9c5b9eeb5d647bb0ba35d9ee808a6894ab3dc22cc635615d30a7e8a63ab4f71d630ee682f343aee1f6f0e2f8797c3c6e1f0d0a62821b4c9d615faaa3dc566c17360aeb0af585eec13d6487b840397f2ae0f70b810bc0829442ca208090eab8235c142e1f0d0a628fe1c3ce147bb8a6295ecccc555bbb8bde878d2d77714c525ddd8e142d0e15eb0afd879b43c5a7d84aeddc25b43ac647db0f0987d4c89761ec504e282edc2f5e17d70f8685314a9d6638b0f5c87fdc29fa1c253075998ac391e15eb140389dac2bf614b30b598c6ac3cda0bd3051987f343ed61dab0f898760c153a2ee0a25dda2ec3a6e16d731755a2ee298a1d0d269d5c2ee12da7c1b054887244f43616e133b58f96ca6761ffd202285fb47ef609ab0b8087f4c13e62e62a99dc2e0cd12a09ab0b8087f4c12825450a69ddc4ec29ee4aeaaa9dc776c17b60aeb0f7587bec3b361d872bb95c4ee2ada1d6337a9859f43cfa097d0abe820748c7617bd29ad921aa8c77423b05488724439c2623b391dc543ca47717bd25cd588ee2f7a705aa11dc25b41166)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15eb0afa8526c3d5a3f2aa437c29dc3d3e4caf0b0897eba80df1e6d1e3b9d41abf5f1d632cf492724986666e90b0d8786c60ee15eb057587bac13d6171b0edd82bec100e159b0e6d8776c12f60a47042d8511c3f02722f3757878b42c5a1e090b09851943a0634371f6a5babe2ada1d63053687ab42d5a1e090b0985d846f2617250f688230c6fa636f1044e879542d32522ea657dfb24b3d249c926198586c123630770575857ac39d617fb0b4387e04131e552f0ab687d342e3e08c51b5096a141132156934c985fa4105e089d0be8852942aba17b10b3182ecc138673c2aa97cf20c133d652f8f3688dd43df61dfb057582fac2b36151b3097c764417221fe1184c578be118a5bceb717c7bec3bf60aeb05f58566c2a3615910bb0878243f4a3ed4b917d733c3d99522f8ff4950bac45f1d630f698734c2da615f704ef954242c25542f8bb0878b42b22161b0f0d8546c15d61eeb05f58776c2cf61dfb0f1c8b52c2dea0a6cbbe7c5d843c5a2d4b0ac887bd414d95bcfa7f9877dccdd215eb29e7c27ac3eb643cf840396a146d42444b044c5373e3ac616110ac88586c1236151b0575857ac17d6159b05dd825ec2b0e0a47057d877ec60ee1ecd0a56829b48d9f1e2d0b16878242c261fa51fa4886247da962cf8ac3906e415d64358ae67c758c2c2214ad0536878b42c5a1e090b0987e9466ea1d031fa49f822a19f08c527f95833e38b20941042c5fd3e3e9a2260afa7d58742bd61f5b3ba7c201c8e95574f8b81823146d425a85044c9112c2fd21fc13225877d42d5a0b02bea7c758c39d616eb04f59a0ac15d61eeb0af5873ec3df6157b05cd82e1c6402578eb0a7c218c3f461dc30be18b2fc66b22da9167e89de2cc9f538f26358218c7f3e1d430b71974a4a49f156b0ae987f4c176617d32f455b13e12da15ed0ef68769c16ae618329c782cdab09f08c70f0b87edc2dae538f04318750c16865ae919ac8b99440be31ccabc7c7b34295a73b30536858b42c261d0313518263aa71f086b0ae98274cf6b17d8f8b4c828e2bb1f1d710ea18209411fa1f1304169df328b1f4c8f0ab65e63e7b4e246931b48750c104a08630435851ac38d615d305e987f4c38e668e8ab47c75c412da1c99057e983a46b1e1d6d15cc82524e6d1628f8f62827143b8a1c8f2c2587fda991f0b291c715d23eb11e51caaa47c7e6c78ee1feb0fc38c802b11f1e1519008b62c12e27cf90ac35823e3ac60b9b0afd8e1843b9a0bcd04365dc3e2c222ee6ab87dcc3cb6b2318f2afb9e3e2b61f156d059a98d4c3a69730f98c79f1c4d3f22af0a187c51cc99957d0fa307824542a2a0a15055c87ae42b7272a72f8b8213c2a1e17e70f538255c3eee0aef1c888a82442222ce314038d524fb8e7976a307c2a7c901d7a0f9c888a8244222640ea507d083c2bd60b9b0afd8f182841f09eb0fad821ec11321d35059a87f049279640f9aa4982da881f1d910ee087e02b01f15d304e98d522901f1d6333fb87734179a4ff73953851b43c2a7d36a7fbc74542c2a7d37043659fde926e16152cab8e182b7ef1c290fa2825c297ef084f3f7b5cfde176e1d770a7b87bdc2dae0ab7209b87d1415724b84aafbc78b43cd965f785cd85f6c919a09391a1b858e43a921ee93d66587de2c561e6b20225fbde3ac61f452f8b87734179a0b8f0a3682ae4fa6d7af7846982914f8366777167182a44e17664f70b55826ac2ba61fd304e9827cceeed64f784b682e0c2f0647731fbd9dddc2de615f30ae9850cc2c561cab05359b3cc2fd977779860825042e0167778e39859cc12e615d30fe9828cc2de616ab0be9824ac16d62dcb05c1955dc2f0575778af5904daaaef096d1f838ba1cb89979778a6c9f35cecee087d04d38555c11ee0baf0b778517c29be4e778f86924daecef66772b3bc7fbcb12d6677ba8b9f45c59c660b7378b87434df6e09810ac08760438120a090ad387e9c11020bf10ba385b1c3e8a1eb9203b921de2bd670778afd82e1c64023076a03bc5c6c2d36490512bb5bede2ada1d63245b9eedc2e3a1fe33b9b5eede2ada43b7054a85a54295e1f6f0f779fd5a876f1d710ab68758cee6e0b1d0f3e825f438260a13040e8578c3a6e150f0fa2906dc2bd65cb6a0dbc5c6c2d36083b0b1d85c1c2ae20ac33d5b91aded16e1490bd5bc75c415c215f13423824241082302104e887ee4bf995cb785cd875ecd16e14910e7082b8417ea15f10f56883ead16f14413423522de2f021d570f869dcdac16f1d7111d0857c4ced62da126dc8e7b2ee6f1f970f4f8758cba6e1dcd05e6875dc3c6e160f0a3687d143d727d37bb65857eaba6f793705db85b5c296e41370fa287ae497097937bdeb88b84fc6e4937b4159c4de826e15eb043d921ea826f0b8733ab5f8de3ac615c50bf88778c2fae1ff70fa287ae42ada17010420960dcfdae09bd05de822742ff60aeb0e8d8726c38761d070ab88274415865fccac1bc55b42f76147b0e3d82bac17d61feb0e7585fec3d3614db0fc0825c41782406d044c5ef5e3c7a4db90e95828cc386646d70beb87fdc3e8a1eb90b8082104fdae17bb0a3d871ec15d60beb0ff5873ac3d3614db0fc09474c12e17ed78ab6874d4166a14d5046a85154ce661f80a36bd68acd05632010ac382e1c15d615eb0bdd8201c9f957cd78ab69189caa4e6f1723ab82a542d2a09270acb852bc3ede1eef05f7820dc3e1a1c293fabc24d42f76087b0575857ac2b0e675799009572a8eaf589704699d45cfa2e2ce324ab85854122a1c29050b878dc2fae1d370b9b85b5c2e8e38610f869655e2b367e2b05cd5255eb52e57170ac08268417421c0905048569c3f4e1f0d3fcb8e16cb8e61eab05e98502ca5ce1d7104b6855b415c20b110af89a11c284a0a410e208296484261d7d0fbe87f342fda4c2b19a882d7428aa5652bfcbc75c49b72162b0f15824ac3a5615d305e987f4c1466157304058562c29d6156b0e199011c15c20b110af89a11c284a0a410e209313414b226410e4482b643db21d7d0b7187f3413ca147504d1859ec28a6) (ReplayFast.packedGroup 6 0x60f8f740c7c7c153ea6814b40a1a043f6e08af4d4065a063c2e1c974d4069a062bee1c6f4d4061a0611a6b30114148f69d86019a81e580878857e02e4810b8a8265c16de15ef0bf78234c2b727ecb050692724986659e90b0d8246c15d615eb0acd825ec148e0afb3917883d3c903170104e985f4c386615d30fe9828cc10d6156b0e958b72d41021fef0e6b8277c2abee0818adcb34034103096d1ed38b9948bde0862df80c74042f221e970a2b85d5c29ae62d30adc822d55602085724e4930ccb3d2161b05758566c12f60a472e6788d5356031e8d468072c062f2e1e6f04cfacc0611a626a361809d4fc2d72519ee180c274c5cca15d319ac821ac10c6ed0184b6875b44ef1cd01ca80a34063d9a0afb0af58246cb3d19501d30087794168ac5018ab68758c93924c332cf4852b42c361e1b053682bac3dd6162d0f16873ac2b36097b0bfd8291c7daa081b058d8584c3c1216d10e98875247e9240890fc08227414d22392d300c55b43ac649c93f64930ccb3d214ad0b0d8246c14da0aeb0af5858b43c5a1ceb0acd8716c12b6097b0bfd8291c15f616130f049c8bc1422146519ba853247e921d31044e87e0428320a690e8c7e0063e9a17970f8f879bcba7e15b92fff7200612da0bd10b52876c413ca263b26599b7fc3efa1e050fb485fb2bfff73ff054b82edc295e17af043782314c71614bb055d95cfc2d7573ff8fcb825bca3fd63ff84f285094144a1c991e535b7fe3ae2096d044185c4c68d217d90b718875c129214530f6e82ba2a3ff48bf377f8247c3a3e14773a7f5bbfe505209d30ee985f4c386615d305e987f4c146616ab0f99855ac3a5661bf3abf8767c2cee0b9f3a7fd2724986659e904629fb242c361e1b048d8546cf6be0aeb0f75857ac17d61ceb0f8d8566c3fb61e3b0f9d825ec2ff615070f838291c10b60b3b0b4385aeccfbe1f810a089a6faeaff08c50ab6965fc29020a1d3a1f565fe2ada1d632a3f859f43cfa097d040e85874b3d2161b0f0d82bac3dd61ceb05dd825ec2b76167b2e3f87c0428221e5505fa876b42f695c7f8fc08575475ce1dad04fa551fefd9249c92619967a42c361e1b048d8546c15d61eeb0af582fac39d61f1b0acd8736c3bb61fdb0f1d87cec1776097b0bfd8541c3e0e0a47042d82cec2cf616870b5d9e6fc81121e9f20df516fe3dd262bebcdfc50443d3e69bfa15f95d3c2ec21db51d96586fe281a767aa0dfc7e04dd7e161133ef5bafecfbe14d927ef82f84114a15e50fd29dbe46a0e162d1665854b414d962bf8ed287a12857f156d345f8da84b50a17e90ef482f043f82089d2a6f96bf4b87d68bf846296732917f1d630ee682f343aee1c5f0f2f829b43df615fb0efd95cfe15d615eb05f58231439d617fb0fad8546cb39a1d9105c8857046d455d3f8f578227c153e653eba9fc5c041082601eb29fd8d7c2b724e3ebc9fc56442c361e1b057587bac12f6167b0afa876b43f695e3f8e6d8776cfb1d4e3f84b787e5c3d3e4c3eb31fc227417d261b2bd1fc2fa411395a3f8e348530c13f14a3f8b568740c2fe9523f8e6d8776cbf05423f9ea485bf438e95c3f8551855742cc54c3f853b9137ae87f3aab05ad85d6c3eb60aeb0f75857ac2b3615bb0b3d8246c2bf61e550ec89df3c7b014fdfaa6f85cc43d5a3048b3efc55b43ac61f010eb09ab7cf3be0b152a6f9637c2e620a110f56829b42c5a16131fa48227461125a84bcefc55b43ac60ba50bd2878242e6216130f168de4c39a20ac10bdc8e4d4112616fd044e8748c98061662b56fc7cc4a9be15e5366f878248df21ead0b16829b2d9bf1df10f16890ac38c954df858a9637c7da944df8b8f8231491bd58df8f1685a246f2548dfacf49fb242c360aeb0e7585fec6d425a85044c9a64c105e17d11a9d85c02f6bf66e93f64857ac13d643ceb9afcb72c56fa156ab1afc2104cd3e081ebeafc56e4118a6db2b6afc5ef4118a0962baafc545464025b8b0ac85157e295a6b853fa75657e2ff6089cb4afc79542cba1474b8afc2314a3f9515f84628ffeac2bf176113685057e2ada1d6337cf9a5e4cdd216130af5858b413d61f5b0403829b43f02318f0408827a42c361e1b057587bac39b61ddb0b3d9c17c2d320a390ef282264a3063c62b82fc7d84fec615fd0ef2851d42dea1538b7cfc21942ada66e90af5827ac100e1f8118c78204413d2161b0f0d82bac3dd61cdb0eed8276c147215390b4c8240cfec61f61044e87f9413fa0869046c5467e133e569f04c75067e2c56092b0ae987f4c176616731f6655a7e11a626a2b34fc75c412da1dd5230f82d4c11a615650fb287b945b961e6b04b5855ac3ad60b6b0ae982f4c3fa61433051982ecc1016164b0b058712c2fa6092b0bf9825cc3f6217b105a8875042aa21e4105a09ea2c2be216350e1a871243ba2140d0e4185d549d820a590fcb827742b722c8104cf87a7c12de511eb88fc584498dd511fbb0f856042b4e16c704e38771cd59617c6bb0fc2a7c14ee50cf05075187e2b72601f0e6985b4c3d5e1d6304b79907c134215a105048569c3f4e15912dc58584ac83f0a9f044f9607af03f141105fa5607e3f2e0a770f4f8758c98661612b00fc2a7c2e4e456f04b282b243d922da90e39829cc2ce609730ae982f4c3fa60a330b55821ac3e66160b049582dacaade1de10f5787e5cf3dd45ef93bc85fb2f3df096f0ab69e3bcf5de0b290ebb828742a3a15f72c278a28c2d6e098f05a299ba42bd654b2bd77c227c133e1e9f30a78a28cfa9e171f04c787e04295a1ed50b089a5e49b9e644b0eda829b2f1df089f0f4f829dc118a6f6f0a08828446a0e7f6f85758586cb3d16f6fabb787e0487e21ceaabb7c7644fd924c330b0d82bac39d6097b0bfd8da84b50a08992225855a43f82098f158887f62aadf140d202297aca8adf1f970eb1959bc3b9a0bcd0ebb87dbc14da1efb0efd82bac17d61ceb0a8d8ced2acdf1eaf04b7921ba8cdf1f610efe5e9be2b22161b0f0d82bac3dd6159b04bd8561c2cf615f5246987ed298df406f209b90decdc5e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f9b30976cf8779c28ce11d80aab8575c2b9c11414b6b85eec2dde18ab68758cfd9259e90b0d8786c12360aeb0f75857ac39d6097b0a83859ec3c0e169b0503b47842cfa1e7d04be855f4103a161d75b0747862ada17031900850743c3a1fbd2a59852655dc215717050825c35dc317030fd685eb54dc21f810a08827a43f827526d370c5c0c3ac21fa90b6098b9b75c316df311776b863ac617370e9b8584b55c309570bab8c80315c31d6352b0a7d843c2e1c970f4b8255c2eae16133fb78561b79c315870fc382bac3fd6161b0fcd8c9d319c3156d0eb182a542d2a1e950a5787bbc17de1c1d0b098561c3b0e1f87057587bac3fd60a7b0b03855ec3f36ff610f1682eb43c120a110afa7fd862e061fb5233785ed33ec31eaf67b07bd8638d235f70a4c73d8612deb7617bb0c53dcf5cdb7618ab68758deac2167d0f3e825f42afa081d0b0e85b7d5ac2eb61acf49dc3c2c36091b0575857ac39d6159b04ad82eec12f6169b2a59b55842f5a08cd3c0f971fb5ac31d3713519dc3c109df561a61987a7c6401d56184b89c0b5cac30bc10a0c695862aee09af0bb7930cc7601b961e8b0855dc135e176f042f8297dc542ab816230858dba2c31d635630bb1854cc21ec504e28725c176e14af0bd7821bc2b72fba10e378234d738228290beb87d154d41a6618ab6ae1842adaea61058eb8a83b4c30a330ffe8d16bd4c3156d7150874a416521ef7050e85474826e15eb0fad8281c2e0615b91d5585c64118a1fbcf630eae05a441ac61fcd0abe85c0c28461056687fbc13be15f70b6fb11862b72d720c230c55b550c2b8618b4a87a543dde0bef66d06a187c54214f7505062186c70a09def830d523c69e21761309987823c0c31d630f6282714176e14af0bd7821bc38de0acd7dd06be863ac6bba10f6282714176e14af0bd7821bc2fae1c6f55c0bee862b72715eddd0e0e853d42ab810e9b85cdc2dae1f370fa6ab08367430a353c859082b27431d250eac78e8617223ba3329770e871b42096cc1d0c55b42d2a1e950f7782fbc106eab8166d0d857d2b418da18a069f42ce616620b051a65686a91e437b0f04828443d5a15f4fcd0c55b42d4608d35b5087abdfd429ea10b4a87a543d2e1eef05f787a04106e3c4b0b5c9c47bfd43ab810e9b856e581419ea1853bb8a83dd431efb0efd82bac17d6151b7f406da862962baa105db852bd7b81a6a1b1c5852ec1576524b0b5d6ea862ada1d63515087474163a167d0f3e825f4103a161d4410b8a862b72eca0d150c56e58142d4a105f79857c55e23c7711c07b286d39659e93c4a878b42c361ead1298752874142156d0b818df042bd609eb0b4d87d6c140e4a8d0a0e878743f7a1f452dfb82264293215717050c2f048365a0a18f7b9163b8143156d479082ca4143a151d0b6b82b355781af218ab69a57c3f698f218f4f870dc12ded7218ab68758cb3d249c926198586c3c36151b057587bac17d61ceb0a0d8566c39b61f3b05dd825ec2ff60a47040d8216c13b60b3b0b3d8511c2d76a3817890829b5eb8216ad0f56822742c261e090b9285d85ac4208710e3887d44eb120b150fc08e4dc38c9f1218ab68758c3b5a162d0f16a4e042c261e090f4c851947daa3f491e73851c410e2089d0eb0bc8841629d6218f169637c1711e62185a382b3410cdc6218575857ac2c3609bb053d87bec7f221e553be77288629ae0acd0e0b7c8865e1233930f9274886164ecc21056687d343a6e08370b9b878dc2dae0a170bebab0862b7274fee610c5abcae92156d0eb185e5d2f821d1d058e859f43cfa097d0e098284c3aae081d0b0e874dd104308cd0adc87d14b3d2161b0f0d8246c15d61eeb0af5873ac1776097b0add952ccb8fe1f010a0887f043caab3c0cbe0c55b517820b29048b82edc3aee0a1d0a8e85b5c2b72abc18fa2b2f0654ea54b2c5e0c7a7c12dec3c0d9e0c7644c896793f0b0d87ab4e129c3c1e6e082a5c2faebdc18adc87d153b83638b0a5db47042d75cdc18fcbbe704133df5c18eb1829b42d5a1ead0b09878242ec258df211f7e7063e3ed9c0dce0e7d057d81d9c1ff60a67063ac61dcd05e6829b42b721efb0efdb470615d60beb0e758546d83831d9110bb82e43fd8315b977606fb0612da1c3317328b16bdd830a7524e49fb24986683410466bf904293a9f411663855b4116a59e90b0d8786c1236151b057587bac2bd60beb0e758566c3bb60bbb04bd85fec148e085b04ed859ec2d76a381044ebed04efca171f0bea87d150e8287810454b9e0410d6146b0e3588eb42ba60bd30fe98a6b42e661cf30ef98282c3cd608eb0a55826ac16fa08830fbe95a3c2dc59f4184b68274c386615d3051985aac10d61d2b0fd18218cfd021e9d14bc61d063e8a2708fda0c263d270215030af487d1414da70d90e8c878e4a47e16ad0f56879642cb23ed720fc60d07230259e90b0d8786c15d61eeb0e758566c12b6097b05238216c2cf6a38142a09c8bc13ad85418eb1853643d9a14ad0536858b43c5a16135cc0878243e02146519bab14047e920b4516c089c9bfc8308cd2cf48586c3c360aeb0f75873ac2b361c5b05dd825ec148e085b0b3da8e051f02e2410ae982eac10d608630eb18263c2e3e938138f1829b46a221742f120c25b413a61cf30ee5870ac2c56172b0f358b31c2fda84413bd696ba42dc6bf8105ea8570c154a08e90aee611063ac61fff05b18784c2c2616ad0536878b527021e090ac785e2428ca14c90be182d54115a15d105c66fe063ac65ae90b71994f42a5a1593367c63e062e3e1f4563c08574c10d6e78190f39c78c7315c781ab64825b30f0308a50a52820bc8a92235304989537b570314b10b57a2e0638eef3818e4fb4e036703434b0ac174e06164e8d80c9c0c758c3b5a46ced1c0c2844282249e90f0487e043c5a58df05c482b0449320a6cc6c0c5a7df002ee8105578287c123e1d1f0a3b82e5c2cdee080dcc0c758c39d6159b0e2d8561cc1f21f810f048584c3a622410c8c0c73ec15f60aeb0af58246dfd031d9105c8875842ec2) (ReplayFast.packedGroup 6 0xa950b4ab9ec6ab66166f0adc8d52b0f63eeb1050a8207c291aabb0cdd8c7d15d76308c50f9b6aec6da9a15eb04f5821eda761b3b1a999825b3a763e3a14358994bbc7631d6334e59e254f51a1ead0b568563c2c2216130ec8824b456418db1859a874d5cb6216c10eae9ef2bcb63b9b10b8c87f043f0185b1d8d8855b3f3630a411cdd6e6c62adaf1b1059a874d42e320a5544d8c58f41139f1b1a036855b3636308d52329746c62e72798ec8d8c5c355d61e1b18be98fc45e821c1b19787878942f520b612fa777ac63d1e16b966587bac7d562081ed758c53652d61ceb184f5857acf996313104328c6db2d631611296c9a72cc0f21d90c358c78b4176a1d6115789103c1269eab18a46b2ac35563170d3eaf72ac62b7276cb1c107cac63baa169f7f9874ac639d609eb0bf582bac2bd61feb0e4382e1c280e36a10ab19314c12c5ccb184469a0acae1df4b18435851ac2ba60bd30e7987c2c29e6170b207185b3c168a17a90f12a42c46402340f0ed2854bc39d236bac858c561c170e0aeb0af582d6cee9dff318e4fbbcc37e6369796b0877cc610b260cf05d47bcc75a624fccd798d4e3d0a62086316d4bb4043a8633592d748e6a34e635ef33e7a9e8548519fb318af585f6b7663158b05c58574c3fa609d30fd997a2b166315eb7998c27ad66631f5b0403a0cc326637c2b058a78cc610221c39129b87e03066308992225852637a6309eb15e3857ac3be22136d698c28a42e1af930c698c27ac3eb608072ce69a64cb509e531848d82e6cc211c5318ed28e72b0a63282933277e4c62ada9c910ec2adf44170217810528859443ca208090a048755c11ae15b965188735c2c8a1c4504228285c2e2e08974f888726c15361e9b057587bac17d61e3b0bfd828ec11b69a311313822733463156d0e348a78c2931ca318f69a88c4142e1f850a228225d84621716d118c2b34ad15c231f7e8857ac15760b874418bd0c43b7a1c692d1f9b92c2931f4318ab6822742ff61ffb057587bac3876093b741882614162a152519957a0c63ac615e50bd29800b10631d6305f48748c3d7a15850f1d82bac16b61c87058c8598c118608f91fc97bf462ada163b0a9d8201cb47e663edbe8c758d33a216090f62827142b8a1c2705db852bc2f5e086f5ce8871bc2c8a1c45042285f5c3c9e1dcf0adcaf744438ec1c117688dd037ba3156d0e7585bac2fd60aeb0f7587fac16b61c3b049d8501df3a2089d05f49e12c1131f9d1f7b0855b373a31ed30adca770333a3156d0eb1af3443a3a0b1d0b3e879f412fa157d0e098569c103a161d596885a8c3da615b9775097fe43f0a092f2cf49fd3dd942161b0f0d82bac3dd61ceb05dd825ec2b76167b2e3f87c04a2661e55123a821d365a316df0b2287114108a1d370adcad5442fcaeb60de68c55b43ac695510b8e87c74148616430f218204c3f4e141d0f0e8278c17c6bd510f69bf5442e6e1f850a22874bc3d9e15b90b81b0d443e9a59e90b0d8786c12360aeb0f75857ac39d6159b0f1d82eec12f61507051d856ec3c0e45bf058197f343bfa8b510f80851a42baa16f90af2880ac14222a10c5a8c7e043caa1de90f4282e943c1217611c9a70d46c70a7ff91be07f546159a4bbadea8c277c2c8a1c45042285cdc2b72dbe16aa8ad546438eeca0eaa8c5f95bbc19551d0a887b4c12dee9514048826842b42755eeca8c5b5c2c8a15f6f4a8c529c3aee155f0b2287114108a1e3718f1823344b15a151df288529c3aee1f6f4ce06f947e0a214b15e2887604134215a105d082204150215b90ac88586c3c36151b057587bac17d60bbb04bd8561c2b76167b0efd8c1dc3ac608cd5790858b43b5a1613798885754c895bc518ab6a91442d461c450422825bdc8a20b29050e854742b72cbc0f228c871ce1a5a451ec28be1443fdebc90fc28c2b35df22a850ec28c55b4165259f90afb6a146a1a60815783062146eaee3740f828c70dc2c8a1f850a22856e54f228f912a47901bc3bf60beb0a8d8c9d3df23156d0b4a87a559b418f918ac087604134215a10a33abc442b21a79184b7855b52d22a2910e9482ca43e5214810b40828742d6e15f70f5b87d35eb22de916cc88561c3b0e0aeb0f7582d6c11360b190b988718c174a1e84fac8c78ed6d220aeb0bb08746c16b61c3b056882c6414c609f8ecc8c758dbd22d1910f428248c2c26152511ce8f36ba3231d630af285e94174a16130b988230c5c561f1aef48c56142d0a14630e318579416326e4b0b7c6da463c76c6210a9d65a463ac609a10ad082e8411020a810a33856443e9a161b0f0d82bac3dd60bbb04bd8561c2b76167b6d8868a47f922cd00e148c56e4db66fc918fa69d3fb792315b96b90bb28339231d715f88852843de2154704638209c2c4e08a70f5382e9db1220b390b9c87ce5ec21d891c84882d1d61228091765082054142af060d848c56e50122c0a0c848c52c58122809145c070247c54280918a8aaf3846401bf118b9387e5dc6219f118fa2829c3de2314c50f386bc462c36091b0a8d82bac2bd60beb0bfd8561c2d0e1dfb1b508c2ebf6231e71243b85a6bb623af210b16876b42c2615f50aeabcc462d5a1e0305fa74c462c5a15fd0a3a78c462adacfe1059c85ce43e72e511054a85a543d2a14af0fb787bbc17de168f149885844f4dde511853b855b43ac6f8115708859f43cfa097d0abe8284c103a084f1a188543ca31615eb0edd82e443c361eeb04ed859ec2eb208750fd4879535c238e110f4fbd8431c23628f0eb17d847dd425e2f6b08e4604c59e59e91900901bc2c361e1b6b9082bac3dd6159b0e6d825ec148e09db0eb19c8bc3d9a1df70f4c852b414da162d0f168584d73021e0933c5851943c4ac500fa08c274c386615d30519821ac3a5608632cdc8d4d3f0231d630ee682f342f9a1c5f0f2f82e3c2c1e1f610ab6858442b22161b0f0d82bac3dd6097b0bfd859ec17ea14750a81943e39fc3089f0b57ae58416a617e50f0a854543da61cd30b69a2b843d5eb3e0edf0c561c3f0e25a3057587fac2c36)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb450f6f85b3c11a6086336279603c10d5f3c9eae4822e429720ae50b7287d9c38ce166704f382f9c118a0b450a0b82d9dc36276f14298be6c4cc9dd5c9d86487fd529e215eb04f5821ec100e89c90b3385b5c106e1e0d2fe5850db13931d717464a7b243f220851057885bc43c2e1e970e33a1a24bf961d96cf64e2b243ece1ce704b38279d8692dac9046282d14282e0b675ce089a8d5e625fcb057376b26118a14175ce08a0a4926e0ae6c564c57243c1aecc91aa4bc5c42fa61fd30ab5a73254c9281490abba532339931db77a647b3276992e4c90edb87cbde9935fcb0e576d3262aee176f4a64d7f2c383de4c9e2648234d0991c4c9cc64a1326118a1fef0afb9203c163d98c9dce0ba523d19308f70b7782f9c3c1a5fcb0f0f6c32612daaf490a3e871f43cae0be70a9b8560da49215c90b558c195b711af49e3a48525c3ece0bd70ae4b9d24118ab588f3a4c562cb01e8388e3a4fe925fa921ce704b38599c13cec34904628505d73827dcb16d482d1416ce8531273b82b9b869308d304628505bfa93f5490b6b858dc106ecd490469baec39a93ebb10a86a3823ea9315c94724a45250a9215770bb7b99250c918549e3b88574c13a67cc564a4ba526cc9edc49276072526118a1fef0afb82c7c2a1a480ec8a4cd5243a429e490a86a0527738208c50ff7857dd2fe19e498abb85dbc383e36ad249b6392611a696491aa48dcad4c919649c324b2123cc93150d7cc46992611a62dcb4324c231412bdfa498eb887e4410a216f10e338705cc5a615c97d44961336493150d4ac47492612da147d0e3e82f9c2a6e14b959c08d5237893b3a104b6771263ae2f8490fd885ec43ba217010aa8857c438e615d3043587e8c10c61fc320707e12628e60a330b3587e8d0fe20862d424c5114bd15c84996e5886158ee1f04984e9870cc2ba60a330b2585aac3a56553cc024c7c3428edff89b4859522c3cd69770cfc4c743428edef898e199a254a616da60c7c4cb38c38e6167304b98574c3fa60a330b55824ac16d66244ddc4c53243c11db8984d5876ac3fa60a330fd985acdeb11f389b0fb82e0b67131c870f4382bac17d617fb046da0cc30713158b05c585e2c2ba61fd30a198274c3f660ab37ac4f86243f61b5898eb882b14648d9589853b85abc3e3ec188e2c4c201c2d0e5f52fcc4c22d4f2a6682b209b857ac10f65fcb0e0f9372c4e9a2c8d194b896d3c3130a910f2085c0383131d716d4487e4410a21e970f2b82d5c38ce1c173169852e42b92fa890a6ba1a243b2ec6899bdda1c230d131e0d3b257ea262c8adcf10ed876a27a21208e50e72a0a24386dca89bb65a2a26157615fb19a8859b43ac67ccb18988554c756d82898b2287e14288a97090b4f855b589120a950b4a85bbc39ce1fef4444859bdcce25bbae244e7c25b1120adf4444a5fc3b1131c9f4444bb5c43a9ecf090fe7622263ae21e0d2c458a424cbe6249b05b88b685874217010bf09180c3ba59f098a0b85d9c16cecf09bca9904dc6d4215eb0b43b24232e13f5090e738505d46121766c384d98ac4d0e17bd059a874d42bd615fb05c38cd442cda204b0e4382bac2ff685b0d184de54c826e406f1b50857ac3df6168705758558c12c6158726297d4263a42a5090ff7859bdcce2f170d284e5fc529e215eb73f88201c2d0e1d4f0fe78da859213156304b18530c1186332ae884c5a7d3c1191098435829ac2cd615d30a19828cc13a615f3218767826393ec6090e1b6b8262a821700e704d28fc15458e098b51a5824286e1e0d3de265826f2a6f1b12d156982659c6448ae304f1fc42dce14b90ae4874842a42354904e98774c2fa608330e198574c17a61fd30a19828cc1766158b0b5582bcc2c16088b0a75859cc17e6156b0e85874ac5b96b9c17c04bc5c54fe2087afc04c75c52fe294f10af58201c2d0e662b24fe8da842ac60963055c88c9c3d1e657b0b88901bc90e61efb0a0f82bad900215870af89314cc7fe14a50fe765fc6926e0b1ef3f8d98ad4fe315eb4a7871fc64c2efbf0c3f8c7f0ca4a1fbf1ea78b5bc42dce15c949f88267b57e31d710af887e845b421f110e0685f8327e31d71046989a8db9e2664f0fd885ec43a821e410aa8b7bc42ba61c730ef9858ac2be20a990e2487c4429661cb3055985acc17a61fd30a19828cc2816168b0bd5871ac2f161dab043187e8cbbe27e810b12999446369def18eb8822cd8ee21f110e06871242fc266030af875bc78de21fef0469ae7042e01c6f18b7385724e6becaf10a6c89a8c6c925bcb271372bc765e21700c578c75c438e65a8ad978c274d738215d30527b1dc415721e0d67589c4dc163ddcf185d9851cc9be215d30519859ac10c659f13b70753c709e216e6ca78c2e6c2bf64472d278c201c2d0e3ba0c278c57242adabd714fb882a542d2ad0f10f06859bcb776394b2965743c78ee215d30f358b72c826e15eb043d96eecf98a166ecfb8e9dc59ee21e0d040f73dc78ee215d30f358b72cf98a081ecbb8d122cebe631aad3b8d77ccad95c7718eb8822cc17660a910e4887ec42f621d090f20871247021f3718a888782366e316ab0ed58574c146616b32c3570dc6381a1ee11504872437ae3c17150b88a4259ae1ed7193439d5dccaa5cd718ab68758cf2a641370af5821ec2d0ef17132a98753c6d4209630ab18530c1186089d20378588c4945f1718ab682a542d2a09350b37785c61572168ed0b8c2ae4131dc171cf388b72dbce20ab96138779c629b2ee70cf38d493c3cd5ee718ab6b09c45212fa71054a85a542cde09357338c5ef42f76087b14fd851ebf4e341370af5821ec100e168732a988c9c6d42ac7104b18558c294a1fcf2ce5901bb84e3168f5e38924dc3d1dbc718f069f313b8e317eb1bfd8fcebd8e31d030b1c6b1c77662582ae638c2ae58a618c718ab687445e562f7b1059485ca43c2e1db70abb823dc2dee14770a46a21c48b1e515f6ca8621c63832515f0afb856e411a66d4d0af587d6c75561de50fa282d142dae16b768d882adcaa767572fbd8c55b50f62) (ReplayFast.packedGroup 6 0xadf045e8f7abcb33169f1ac3696663da69998e2ccc7ffc3abe175f052b8c7ac2f1d99998bcba2664a205a999d54c9d40c6d4189998fff878f543321d5f0baf887ac2f1da199c74cb06662a1a70776e388d7edb13279530af585a6c3cb6f4a8c74cc758c3b9a0bcd0be6871b42a1a1efb0afd82bac2bd6097b0b4396eac63e20962d54cdbe0cea0660b327d97ca6665c23f2116718b5ac3bede2998fa2856e4a415c2998a6b8505df933e0991fb5858ac12561d2b0ae987f4c146608b30b39870cc7e42a608f24ceb4c42fcda499d6988239b8933096505529763c2dc5b8998ea6bfcc3b133168704c39f6142bd61feb0afd8266cb009b0998b08892b43b2190999e71870dbc133b5a934858fc8381331ed3528c9370bfe337a8d26e16fc6670b65c72ef8cc5c34986675c371d86bc662a1ae8a8e78cfb1c45c6d8f1984b682b7413ba6895280a850d42e821700e38cc5234118acab0fd8cc785464022c2b3fb166c663a1aad18f58cc5aac12560b6b32bd62c67063215eb05cd857ec170e32010b36918ac9725831984f5821ec100ef1b12d8792e4bda33354944146b4668c1e0a152f8b63466fd661498fa8cc7d6c100e257778d89facbca3315153c79694663c2a5732e28cc27ac9c96f528fc8cfada416a61e150a8a8c8043da61cd30b698561c3b0e0b870fc382bac3dd615eb0ff58726c16b617bb0aad855ec13d608070fcdae8643feac6190f06bc5c47556c828e30ce67a4f5ce4c330b736e86612daa01904218510c11c614e30e7182d5c2dee1def0bb6873b42ec61f630f6f8768c10d61c6b05358574c3fa6143304e9871cc39561cb304d58552d70321fe77958baac42a3db8198a5c8b38cd7c688290a8f8d524166ef1b10ab8a0cc4113231216ab0680662f2e8018e00cc5725f51180198f8fa5fa3ffd316450ae49372dbbd286a9164682e0c2f0615d332a5858ac984997e984b6a37a428fa1c7d0571823dc2dde0adf0f4185aac135615d30fe98274c38e61c6b76f4852e459c6dde90a9b9be0ce05a7be2eef4c59146a92db88f6f4c2f9de562eab10f0f637a7d3d217390a5ca67a5b3d2c5e97f9885b9b8bd31e8f0a3b82b9c111a41b8ecf4ceaadf5d199e9f8f4855b3d3d3156d5974b2ba5c3d2f1e9854a85a5439cef2b173d8787a6f5cec1e8d0f4c59156451c1e9cf7485b9de562081f0a469d23b3dd3aee926198599b5dd38ee926198505b1dd316455ce0b1ba4505268d3304a913d48519c6e9bbf9930cc15cdfae9b895852344aeef1b1044c9112c3acdcae98edb87cbc98661f66d974c5abd2ed2b8e8c974c59144d46b9c16e78b9d258ee279933327b6e243f6215d34578bce24170617830b15872ac3cd65df120bd9cbcc529e5f4adc74c55b561d20a950b4a87a5540d2166f0a86b51a361d33aab43b48207ccbe6f0495d548b38d0d52eca90ae98252ca02a162b0f3587f4c1356178340d48267b2ed3096f7db48207c755687698f8697f2bf6d33f213e4ab81a58352099ef5b4c55b518e2afc90a5885a7d0452fa69603482ca42e521e170edb855dc11ee09670a5cbf9a522d24a8b34858c11c3e8a9f890eb88ffec2bee08d368b482ae43d720ab70a5b8a82442221cfd05308b38dd3521782e8b4d2e1515119169e0b4851dd0092c668e0b4ca42502d3150d39fb7f9a76b52150d2a9da99a45212fea932f99622de0920ab70e70aeaa570d27e7ad334c51dd8cd37dc73cbb9cfdbf4d3156d054a85a543d2a1e970f9785dbc2dde1ce70a5c8543486f67fd3209b901bc2bd61efb04fd821ec15d61eeb0ac3859edd0d2d4695a34e81a42cddd469ff54997ccb116f0490e70aeaa43beab869967182ff4a02aeca8f434fc5c47e427c95344abc1a63afa0bfd0bda9234c13e9e069f7c4825b340d31f0d3fab701a62a1a8ea8c034fcea5ed528f8904b6b0dc4392216e133b5aaea42ba616ab05c1901143ffa096b05b585fb417a60a33298587ccc12e6f5a8d5d4c274c2e661c737ad47cea63ea61ee516e5973f586e21e6b04b582dac2ba60bd30519822cc3e6609730e4885b85eb53abf10b806d6a6d2166c8b7fc48b38c38e6097321998574c146616ab05b59ea13d35314910f5582b8417a668476c54857c3a35308f305858b25bc35375c72c4b686a639fa1458e0d4de3d4cbe981a9d354825b3fd531ee516e5879ac2ad615d30fe985f4d0d518ea9c914ab2a3ed5308b30b598574c14661dab79c469aa6b8aa7a150bf661aa61166164b76546eaa612da1c730539859cc12e615d305e987f4c1466164b0b558712c12560b6b051aaf1247b360b830e6e85d53d9539fc90b1a6b2a63e8af5290f8fad2a3e953df290ab86d2a62d5ef8a8ea54c562c2f1615d30a19858ac2b565c72fc54eeca4116abf28ec54c2904284a433cf454d118d51536e930af28893b115309d30be9870cc952a15d30fe9828cc2d56156b0e95905eb7e537d0f040f77ca66d42156304b1b90a4b75614c30b11934ccff95d7298f6c85c041482432cd394c753d10a21fcec394ffe24d2163046dd94c77554a5281290bcb855b5bc52520b61948505c108a1c450bb3a214416cdc32994849d5dc2d36157104b882ae4149e4c450e22853443e1df5298e758d29c45da0aeb0ba499e0b4a53096d0a3e871f43cae0be70ac185aac13561dab1dbe8574c3fa60a330510871cc129616b32bba858d3025317970ab6ae8a5bc537953209b8da842bd635fb2dd585a6c3cb616873201855c5c85209630e7c8bbc3f4530ab90efb6e8a6a416ca29551482ae47511aa2984699af139453141704699df9564536095242aa9cc324530b390fa2a2a242bd69c28c114c7fd529e215eb043dbb0a3385349fd29057b0a62dce1e0d5a14730a6152a16952ddd859bb68531f4578b8829dd9051e4298ab69d0cc3d7236a12dd58258c3fda0a3d0f8c8730412d1c829af8b8207b1053086b0a35871ac2ba60bd30fe98274c29561cb304d59122cb0d6efc8cfe4eb8241521efc9857e85e0b5f93096d592487614142af3c904218538c39c60b570ff382cdc118a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa005bdcd82a43800b156d043687bec13f615fb057587bac2bd6097b0bfd859ec2d0e36a10ab18258c63e2089d1908825742f69bbf984b7829ddd7f19bf9a7d98c76bd7f3156d0eb1bdde42c9ab5790f1e822f47ed6173d0a9e858ac12561d2b0ae987f4c146608b305d98592d8ee216730e19872441522a8490ec287e1439c217a11444b27e43cfa084f055c8854393f3ff79437c82e3de532088f0f878293c3d7217a90f12a34c43da614991027857ac6ad60b5b1c308516c157615fb05c38242415d6368f447c61be61572f3310af582e6c28b60abb0f3d875ec2bf60b870e23bf3e42abe0b2f1c308c8043b4a88f8fe7cc7b4c3ac6d4f90ee682f342f9a15f50fda825542b2a0834ea7cc758c70c288f90af2821943b4a1fa50b098593c2fee1e0904968230c6de188f98eb882c54b1be1e091de985e242ba215f10e8496a33fef31d630ee28723c38de1dcf055cbbe65f662c530fbbcf1de4118a8778ebbcc57c43cc21c490f209f74b8ef3bb7943bcc267c117ae578ddbcc7b4c153eeb78cdbcc2e6dd2f1eb79d0b8927f42bd615fb0f57acde63ac6608f51bca2a23c6f3608f209b68de63b9a1e6ce1bcfc5e49b72c978febcc55943eca1ce516e58cbec2ad61fd30be98d5245ad5b579ae69bc12550928888f2bcc753525d1a5798f698798c390e16870575857ac2b36e9798afd9823c78c1c979b4858d525ff11f1798b15874ac2ba60a330459870cd9cf1c1798ab287d9439ca2dcb197d855ac3fa617d3673ccd52489158e798e7e8298554f2e6790a5ea1ca3ccf3dc790ae9858ac3cd64db918d5b2ce5cab2a4d97a2c6a9e63aca0a456e3c8574c13a61df30b15879ac9b72977132319290dae520a98ee3cc22cd8872cb38f63cd39dc3d1e63790af585434826db4798ab682a542d2a1f6f0f77ad1a388f31d0d4544611e639d617eb057587fac16b614075d2c6a1e61332c0b926dca49642c561e2b0495854ac3a5615d305e987f4c28660a3304598202c3e660af3044582fcc3a161c33054ca22e42a1acbb90f478247c143e166f0e938747c90eef330e5dcc55b587720a950b4a8249c3ede1eef05f7a81a387731d6356dca36e43b9a0bcd0be68529d70b1adb984e38713c97ed8db98ab68758d697217e50b69bf2e56372167d0f3e855f4841e15eb05cd85f6c3cf615fb555c8f15c1271b1b98eb8855b42e06d5d90a0e9083c2bd60b9b056d85f6c3cf615fb048385a643bfaaab90a4882a44f7a61ce10f24871258a6217011d7d874bc14826c4d1f1d6aae63ae217a10e30857c42f121e090f16851b428ea16f50f7a824e3f973156d0ad387e9ce0ee15eb0fad821ec100e518334e96d2e7e17215a70fd387fc4e0ee15eb0a4d85a6c3eb6087b2dfb82264a3065bd33dc5622e65112b0b8f85cc7c34941db0b9b97e82a44284a6847052087e638173a9395f9c9f71cacedbf3984b6873f414c2cb390459852cc396616b30ae982f4c3fa60a330ef98502c3e561dab054c8760d4352175d0b4e82af39673149105489a11c148216417a9c8574c10161f4b0b55a86a48d961d83054c825d43fe61f35051985d2bea731df30ea582a654352140b0e0582f4c14661eab0a658760c8d9609750f9a6a4e63ac61e8f048f8287c2cde1d270e8f82c7de6621ed30af59c8ccb21661fd2201aaa6515120adb0bed857ec170e5bf70ab8ace242d3209630ab1b88e42c261c930a4982c54965a1c6d0e429eb3413d20911047a878e3c4731d6304328714ccbed82398a6c887addfb20999781ca20e53bb21ed3721c8574da7b21cfd0530b10e3c8731c730f35a6763887308b3040585aac500e14910ec187b64d08e0a4150d4620e7c0724db8f81cc2b34399a5f2b058fb80e62c56092b3a8b9f45c2ba61fd30ac5855ad2bb1efd9d5ec85a8d4bb23ce3333b8247c143e166f0e938747c2a1ac519209b857ac2d361f5b2bc296fdb57b38bd9056696cab17b308b571ec87b4da7b37dc7050fa8f63c7b37977058f68f6779b285d970d48247c3a4ec199058f67766163e16df04ef8519c3fde155f5aecc7435abb3712b65446576749b2e55904f269766381e1ccd3b3b617663ac6081304efbb3643a3d99d98ab68758dbdb2171d05218590c3fc608130fd38277c2cc60acd6c4caae643a1a1d1eef6ce5b642a1e140f0b0785c3c2d8e0acd55cc9c74c381d96d98eb8a93655eb2e55904f28562c3b16178b0ae982f4c286609d30b158502c2b56f29966acaf36559b20a090a33bb3643a4dbcd98fb787fbc2cdeecd985669d71b59b31d634fac87734179a17cd050f8557c2d9ab858d26cc75c414ca16a50f52857c42dc61c610a7ea436429220ad904ec8716478fa1d82c86cc52cc2d660bd305198502c3b5666530b6c8760b3eb31d7175acabd66116616b3197d8574c14661c250a12877cc14161dab0b71857c438060ae137ad85f63d6b3e55904f28562c3b16178b0ae982f4c286609d30b158502c2b56f29966ac966adaab20acd3ae38247b9ab31cfd05308760d58b22ee0eaacd66ac159ac198f2acc75c4384a14250b71857c438060ae10a48876642f3260e910168760be2b30bc90fe487823a2b32c2d0ec1645662f8a09e50f52852942dc657f10a7e8750c61aa1d78f72cc7ffc11321499468c855a4c326162f0a678529413ca3f410be28b0b47641ba598ab69460c96d21498f52cc562c2f1615d30a19858ac3cd615ab32bd6496638e6167304b98574c3fa60a330b55824ac16d64db932bd6b16612da1c9d0b4e82963e8b3d4a904f26d167df3259cd4a2ccc485cac1e4598eb1abe643b9a0bcd0be6ae1662a1a146d0f7d827ec2bf60aeb0f75857ac39d6097b0b3d85a6c12e215716fcc87e0411824004efccc27042f8215f4f7ccc2ae4a79daf99ebcc87b4d6f320ab9578c6de663c7ac198ebcceee643c7a0ab90a86b1464e0ee15eb59986ee67f232c099055c9482bd7330b213d7b6ae6727321f830bab857bc29be31eb0e2764e663cdec59952cc8263ddb321e5705ab8535c117a35aaf6ccc25b44556e5990f76851f438fa) (ReplayFast.packedGroup 6 0xeea56f52ab6942d3ef4a4eed2d860c10d63065768c6b69612da09ed0b538795c17ce2b9b0b558574c13a61c731671b06942a6e1ccd52c2adb143c7a1e250bd482c55ef0a14990ed28f5043d32ccc4e0d2c59146a92db890b26a1513bd4b1edf056fbd293dd4b17530fa98234c2aca1f650e7287b9429ae17ef043387b7c15be1417197d85b8c2ad61fd30be9a0a94149e1da5058a87894124a16990f04b7295044982a58a6c87a65ad8adca5febc8d5242e1eea05054873297128aefc57bc27d2963ac6882505e2857943c4a09250a9285a643c1216130bc48564dae4a88a544a285b9b114b1c774852854348f72b378c852c5e5c164eaf255b6287f5c3daeaec53a8ba39e521327976d792c59142b921e6f3d07a20e4141dd72584b6b4c943c5215290fa38585c396e08b7629887ba42c721c1105fe8799c40ae38570ec174c977c4ae1254692ab4953a4add250a0bad494149ddd258b22b54933a4b14e75a9282a3b5a4b1e475a9287b1b1a4b1c670e8bad496291a294aea92f14949b72092b33acb38138a4b89450eb38559c3dd21639492cba96417fa2da905c1827942d5615a50ae987a2bc24b82255b628599c13ae148d1da56f897984a82255b628705c3fae0b470eb8b68954b0a09d70f6bb14c524b2567b0e70857c459c66932ed12c75c51d0a4db904eb87b5c2c56c531492c8574c39c215f11671822ccd2658225852787cdd8a621ee90f08873342c622762e612c5725684aae8505276d0963ae216456702a60949b72e8250fc882145f512164d4d8c660975d0a0a8ef412d36e5208a150d59bc62096162af785045287694174a1e130f4c878241212092d77e285b9d9f8a098ef7e2c523454260b90e7e2c25b59b8a1e3d0593a1f14125215290b0b870047b6d87c58eb8b8f142b92d3c50a6b85fbc42222a091c88857c46a9223a0e9e2c79bda18a98c4f1e2c75c54b0a1f370e0b87f5cea2e7d171671857c5658a23a0e6e2f33156b8a1e6f6f626d7163ae2096d0494854a43e8e16170e00827dc906608b71eeb8574c59c615f10499822cc15c223a11370822842c16164517e782f4c12d6e558ef62e0b15cd8a0b275762f5b14ea2e2ce30e0badb171d0aa584eb62c7cdc399ab5d8f362f4b15f58a1f370e66a7763f58b75173e8bb2b14382e1ccd47429072b958b1d710af8982dd658b0ae1235b74b163ae21ca105508219cfa2e1490c162c75c42b92df450e5082a8410ce7d172ec6733163ac617a90eac82d64151208930afc870ec14760aeb0f75873ac2eb67d88cc62c5914ea2e7d1761bc9e83d1072db45305b743163ae21f9104288535c2c8abf450b2693d0b7e8ba745600c77d163ae21f0d2ae585935f68a87450fc88214429aec0190b22a9d169b7239b50ed861d17268a0a0efda2c5ea411c21d58eda2cd524284209d31c088574c15c21d33045987984bb199345d2a2afc65ca8a35490a108774c2fa61c331c0882f4c3fa60a3305708582c2ad61d2b5ca285b8bca8b602723dc695162d56580f59b8615163e1ab378fca2c7c357089b94584b68700c5c821d83046e872742fd98945925682e452c8a098918716451711523f216802858ac2ba608b316b56f91617360abb05c3bc5652661ae45c4548fc857552f584fb22c5b9db70ad6458ea6870db2c8b1d9105c88284428222fb2c322fb1153489fa458ff58501de361da45855ca0cc3348b154d4884b73c5738208630fd19332c3b8617c30b798574cedc1c2458ab6bc6c4166a1d35044c851551361ec4596d48553438e615d304358218c3f461dc30be18b2fb488b154d1aa49067c7052365adc22c7abd3089d8458b41bf5e3308ba845048a9203b508b88453953924db108b151524077c11628da1d1504367411615d60a7ac822c7335808a15c90e1b701162c9a1ccd5ce082c9d170a1c36cfc2c74351631ef85cbc2857243cde0b276bc27de163ac67bcd570275e1638eecb84cbc2c2c9c3cde1f970e3bbe465370aeb856dc2c783554519b85d5c2be463d70b3ce30a1b6ae16399a1c36e5c2ee705170b354949f885c03670b1c770f3782c9d4709e385f9588739b470be5850f06a4965115217977ac2776163d4e0957724cab6163c1a92594454bd61659c63f216b02b40132b0bf2b10e3379617e56216e6d2c2c7334a415c5858ab6827ac2d361f5b0a9d8201c5026e185468c824c43bd20bdd13848d1d414e1e1858ab6827ac3eb608071409a3464113a1de914607ba1679c6520ad742c76943dd2ca04c742c78f4117afa850e668c79b2d0bf3310af58246d6131c6858af5a1a162a1a8a88fd42faa143fea54030f37bf213d50b8a89628c857ac2d361d5b0fad8201de6625bf70ab8822651a329458fe42f8215590aec855aec82b9bd90bde05040f6b2162972908526dc858ac125615d30fe9824cc116616736f82b6214b4561caeec42ed764381e1d970f478b38d107208450e22854354e519085daec8787bc10b14d97998857ac15768a890e86bbc13be0b080104508ea43de0b1c0f0ecb8549c3c3e1caf0f9ca49642e1a0ae71671aa1e4108a1c450fe78753c3b4a1ee9058a82264124a3d40f982c5365d8f1b305845ebe4643a9ae3058b73a2414386dc305fdd0a5413060b1e6b04b5855ac2ba60bd30fe985bcc15e6092b0f0c8956c2dd1d5058a5c8afc32a0b0baf047398e2c29720ab918f58723b720b1d2b051991acc833de9058fc2820bb520b15b9205e72416137208d8c482f8a658132f918d882c5fec100e14070575857ac3fd6161b05cd85fac706dde058514baac33c0b17d11c337b8162bfa17b4d702c27adea31ce058b1589bdc3c55f6058462b0a436c0b08bd5c4c758162c561d2b0ae9828cc386686a8c302c234c117af049045abffa3340b169f51027a8162f421e251ea5728163ac60adb0bed82aec170e1699678c82c53440b1d7118f5aefe42aca1f650e728b72dfaf26f0b197d879ac12d6156b05b582a442ba60bd30fe9828cc3a660bb30f99824ac12e63f6b4034ac01416e217e0d802f5de43ae1d005d9b8995ecaaf6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf8358e7c825a3706b1d633fdc8852c77a1e8358a5cbf263506b150d48ea820dc38520acd4544bbe4480de548f21bd857ac39ce1efb04fd8521c2d0e14b9057587bac2b0e167b7ceab8f54281e8bd51f9085f4c38661fd30519855ac3a562dcb1fb5a451317ab8dd548a285d4c5b96567b500278f563ac6bdd50e818584c2c5aee04deeac77d413ea151124698782411c21fb4c6eac78f47ed609630b158574c11661c910e709157d9c11f9d58f728b38c38e616730ae987f4c2d56092b1fb582e0de0d21782c8eaf075439ce15c9576a707563a220a290b08bbe448abe164d622abcac35dab1ce70a5c874854409f6d58fffbd3543b0a16150f0a82314168a9bb10a6b8219c3dbe0adf046f8273d85aa14170a5c87835f9321d210ae4854354409c2d58e88af35519aab4d4de6acb6a42ce61fd304958fdade5628cd58b26b7c63e9abf8d504cf6d357e5623f6b0e9599acc98d5a4d58446afcc389ab3201459882e1bf1abd0d527e68e184173615eb77cc6a3563f0a14450b27623579092c7711a4dad5e3a1abf15527e687b4c164e1c9f0b4fbfd562f2eef54dfaac52c4b51a2c9b64b27bd564c2e16e70f06b6d552eaa164d722c870db2eab79f97c8c878f42a1aceb11afd9e54db489db558e908572546aa8b557f54ad5e316ab3f6b0b158574d8ee21ce50a86aefe346ab164d63428201c6d4208070b43a6fe42b0e0aeb0f7d8c76c2a1a7f4edaaac58ac12561d2b0ae987f4c14661d33045982ecc2ce61c336a8282a44420e401b58027c5563a22ef990af58246c1736165b056d85f6c2e760abb0afd82e1cf856a65527e673956c97aa9990ab8825c4f59a0a892a7e7995611827602d32afb654178a15e56d2a9e7e4d995da558eb1852c560aaac550f74b7155052ad2b10b099f02db8ca16990f92858e43b121e530e36771562c9af2b10f1ea2e5358ab17973665859343e9af2b10593820bc2d3e1c9f622acfdada52a162b0e9587b242ba60a3305d9870cc2e3e282925796c1563ac608e50fc2851153b2af2b10f1e85cf5172a0bc70f17854bc2c9e3f6b0f12854942c56092b0bfb8584c2ba61fd30ac9823cc10160bf30ab582a642dc614fd6f9862e563dd2089905ad82bac39d61fdb3e05b7194bc7e17b904088704462559d958b26a1a13db2b1d63058a822943b4a08650fd28584c3c121e1304849b32c2c9a0acd0fa6bcac5532ae905554a6a6563ae2da957310828dc3bae1537059b8fdac3c56092b05e987f4c3e66177305798222c29d616730ab5857c42dc62dcb0fe88508c3a5a14531d7d9cacc29ca0b04ed4ac705d9442170d3afe6aa562f2e0b2736658727c2d3ed2958b2687d35e5623f6b3b5985c7b052b1d630b9287a4c8995dc958ed282b35e92a09630491916ccc065f4958e4382bac39d6b388ca4ad80cc126230b6d24ac5a8c11a608bd0e3b87c7c2d3e1c9f444a93f34113e8b14c44ac52c42c8a1d4d478aa7c5429721e0d0ae487484164e5cd328dca18133e2b1c670f2387d9dee2af644c78ac74456c09f7158a5c82b956c0a2617040fb6c5592ca16e70f0682c9d5451db158fe38525d6b121f670f06b9d23162b081f6c8a874542c2a09150514870a4168e1c170b9b85d1c17ae1d370b6b8285c106e17d70b33852e43c1a290975ccbd914108a1c452b22a17942badd9158f57a8854167217390f9c852e4153e1e9f04b7a77943f2ece15570abb8553c2aad31604cb8a633c2b1e47470a7b856168e8e14d70ac52851c29ce158463a385614eef6158ab6b8c14134215a10ed085d1c128e09c70b6387d143d22161b0f0d8246c15d61eeb0af58776c2ff609db0fad9992b442b1c370b9387e5c2a1a1e9f059385abc2f2e096f5ef2b80542c9aade50e888c7adf02a35ab054f87d15c8b1f8158ab685c0c3a520b290a7b828742a3a0ab70fa2904dc157215eb35c5780576bca1f45053ba5f95d7ca16e756c2b6e14908a0a0f0e22820bc3d720b4f7ef2a15932fcb17e76ec28543c562edb850e5c82114125e1da5118b7af97f23208cd0f738c7adb70a158f0422871141572142f0ba79ddd5fbcb4e4b62c26f7963c1aade54ef2c59356bca16e6d6f2fd79429ee458f04b37d796153eb304daf2c74455a61d5e5852282114388a1fcf0ea7a1796113ee7a52ba482c9c133e92e50e648505470c20a290e148566c17360aeb0af582d6c100e081f045e871dc12daa6e50af68238c16ae176d0bb187f9c166e16456ed269b970dcac2650feb61b97b5caa5290ea6854dbb5cbd64569728705c2cce39eb57229d5148e961ed6e972c591532c992e5dd328727c38eee5650ecb8547c15ce0a6f67b28593549caf4e53805850dbe9cb150d3d0787a3c3dd21da56732693963ae24db9059e8568c2c56092b0e958574c3fa60a330e99822cc176616ab0b39870cd96ca2ce361bc8d52415221c911444ac01416e2676ae7b2f55949b720b3d0b15824ac3a5615d30fe9828cc2d5616730e198b38d96ca16451aa4b1dc396cb14374742878942f52e3650af5b1613c6cb1d63056d8576c15760b87058a876942f4a1e990f478584c16b21e130ebeb4563aacbef850b22a3193cacb08bd0b4f879bd0acbd1650a58859143a9a9965e4b2b6e14efcaa1e8e4b2c75c43f22085143448719ba2cb179760b29ddd42c9a520ae0b2c599c2a1a360904eb87ba43b4ace650b269ddd39ccb3c77203787bec17f60aeb0ff587aec162a1e250492bcdc4bc7dba658e888727c38eeea65c132822f42d3ebc65613287f5ca4167a950b26ace14101dc2658ea69fb2b04cb151f0537af19768ca081eee32c2e6c15b617db055d8f84cfb1d8c65f742850dbe8cbe06572326d196117aad310b26acc13c8cb1e250bd4a7e94162a0ba50a4c8813c16b6175b0f0482bac3dd60b610e6d8276c3d3293a0f032c52ec15760aeb0af5873ac2ff61f5b468c67e963b4a340ef7d2c55b4fd9229cb0a4c8226415d61c6905f49657bcf4b1dd55702857ac12360b9b056d8576c2fb60abb0afd82e1c70c2cca561d285ddc39ee09f70469bd293874b) (ReplayFast.packedGroup 6 0x159b057585eed809a0a950b4a859bc2a1a5bbad826e41342a1aa60cc826c2315cb1a1ce76026c54357319804dddc6877551f1a1f1f4dd8a3dd41572e58d288163e363e3e1615048a870a5bbea08370f068a4254b1a823504eb6ee36118ad58d048a870a5eb1a3860e5c6c5a0c7ed608c572c6ad6351eea95f50e14bd6357b1a1ce739196f6363e3ed84560bc8d52415221c911083ac013eb1b083739196d636122ad58d8a86ad1e57319e58d8514bb7d34b1b1f1f1663878656762cb74dcc6c758c3e3eda0d0e88a6c34294209a10ad08768417421d470a638509c3c4e09a70ff8ae234122a1c290ba3b8a35751a1d2756068c7ac138e49fd0af5879ec3af60b87358cad233751bd7f53315857ac3cf61d7b05c38758da91aa5f536afa47d42c25e28d8eb1878343a4e17bd3315857ac3cf61d7b05c3b5234dabe156348faad2374bea1612ea46c721c3d0e0aeb05f585fec11b6147b61226e237611a1d2721bd9c1dc2bd608075278be7d49a99b08d8ab687c7c3c1a31eb04e3b28341572437b383bbfbd4d63215eb0ec38201c290e16870f758da8417b608bb04b1921cd98e20aa36b7a820f484059b0dcb06a3dd4164e16af0e3bb4435d21ad50d6344850ddb8e2d8995e86a1bd46d41bd0d9afda34342bd615fb05c3882ec66a18d0d8b4d8796c100ef4a8ea86c25b43c1ac50d04f6bc8338a1b1e6f0f8f8c7ac3e3e0ab955cc8275bd21b1f1f0e0b82ae5e9ea1d970f06aae63a21b15c96b06878343a42179704b687c7d6c1a09ed0a3e829f415721eb90fc78f81c121db60d8f37a9833ac1bc689040f65836122a92f51c30698363e3e1e0d741a8748549e9ba0df5ba8275bb41b6a8b7bfaba8362b7216e6d506c56e4128dca0dd606a6ec58419f20d8f8f8269c2a6e1c29727a82ae54b31c20dd278857ac2bf60b8771bc85d1c38523076d606c74842b9208c547fa824555feaa40d04d3b3fd3481b1d630f8fba0d463d69a050ed082e84138ea4f10af585f6c3cf61d7b05c3b31c4d63217c70b0987e15a622b5550b638fdadfaf29144d7fac751d9feb30614afa63fd690eea4f0fbfae3dd51f220946ebfac23142f7ac5890ab1857ac390e1e87057582fac2ff608db0a3d855b4e0ee0915059a874d4113214990b1e87574113983f5852885945de220a16eefac70a414521666f6fac56e51ee9adf58bc88751c38ce0a295afac23142b729b74caface1851ee9e5f58f5cbe8a34beb1d630a498224c28e9f9f58ab68758d43ea91f5044e87d0c28aa0a5d0b09821d5a08a1586c8fac758c14a6c6f4d0fac55b411aa083d0efa7fbd63ac6437b183b9ac6413f616130f758524c1126167b0a3a75bd62ada6b19051c828f41545c6f58e2982fd30deb17fb040382bac2bd61efb05cd911cb55eb1c9b0b4d82bac2bd61587055da4cc325eb1f9b391987fac3f0e7c2ac17ac7ffc2c3efc35046f773d63b0e1f870f7587fac14b61f9b5dc47d3d6298a5ccada7ac7c7c104a1d4327b4793d71eeac374d27ac7c7d3409c4f5d47ab63d412ce6ecb0573763d7556214770a469457b51eb1dd5487ab83d43e3e08c74b1a87b1b21eb08f745ba783d7feea1f1f04b3bfd543acdff758b86a2a242bd61f5b040385a1c14eea904c7bac25bc14ee9b74dbbac7c7d228a2ce30e39859cc12e615d30fe9828cdd631db758e4c8c75b36ebc68524fe7add63e3e14d97c6a72dd766ea0918c5baf4dd43f1df375dfaa8719b66eb8f19418274dd63e3e1c197b6a78dd61202fc350a9370dd7baea1fb70afbbf0d54b69dd75f6ba85edda969ed75e1daa4ed558ea1e6f7f3abf0d42a4e0ae748d88758dfe327d4b0b869b32cd3967ec926199e2543d5a16ad4638857ac2c261e3d0403824b43d268d1936197f9d610ce14d7056f87b7c28de1417058fb59d43e6ea235714c759d63e3eec750f1e8fdac2c56092b0e958574c3fa60a3305d9859cc38662da9141485c343e3e8a890af5827ac3eb60807468c82cbc3f0aff19721a7b1d7fe32f918d63ac7c7c3a2214b9683a85fbc10ce14d7056f87b7c28de0b1f0f06b0a6463d6150d0527bc1d42b921d214d027c1d63e3ed5b50f9b741d611a6bfb5603abf0d4103dc07584f7972cd84ca0a6edfdaebed4b9661fd724e5829bb5f6b1f1f7e1a8787c2a4e1d970a8f872bc286e8b150f1e852f49b72e8b57542824ac3fea1fd36af2859cc59c6f305411c87a3b276b17150b37bf0d43fddc3b58eeab76d3076b156d054a85a553b69ddb5da3cad7633b6b1ce72ad98d52b5b6b1f1f0a5c858342b92c378dadac7545a351d5b5e19a87a7d02d2c5b4d2dae7e25a2d1c5b58ab6bb2d42e2a0a950b4a87a542c4e1e970bdb87204383a091d0e73852e5396a166f7e1a87835d06a1fef0a8690decffa68a896c4c901bcaa7615eb0f7d827ec2d361e5b0fad82bac3dd615710e6d8561c2cf6f9d571ea8503c2d32c2b548a2878f42ac6f8350a4c70ad639ca6f0b0e70b14c5506a17cece5ac775568f1ecb5e85a9482c3c7ad4b5625a87fd5d509d4b58580827ddf86ab5d9043b712d7716a49cb6c5a829bb716bb5d9545a762d7e66215eb623c7a2d611a68e84d45ac7065046a0b1f0469bcc151d09d0b58b51a8cd438ee80b50a86aa2a3016b1df122319328c3c7aaa99731a87065df32dc9539199642de92a52030af5855c412e26dd3056d85f6c15121f513d66823d429ea0bc13f3d85a6413321e6f686a90dab466b1d0d2e6570cd638ee1e9f4e9a85c543f6eccb0ce9aeb4d42e1a458ed69af94d5aa6a51cb6f58870650469d5358ff7bf0d568f1e5358ab68758c2d46b6350b4a826543d02088d313c9572cff72214b6c4c942945b16615f15e8ae0d42c2615eb05c887644293614fb0fb087044cd1651791a25822c36c6b51cb6f58a58d63832d0d4f31ac24942e4a16890ab88726c1536169b04cd82bac3dd615eb0ff58561c160e15fb04c390a8ca785a2358f1e85c35d5098235fa6abf0d63baaa494de1ad5875920a15eb04ed87d6c3dd61d190f0d872ec3d221c39058a790d63ae2b9050bd887744b515)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15695ef6aa3559fda090104338234d0fd9cfedaba4825b577da08950e4a82a3c2fde156f6ef682f3b0fdba8d50593aefb6133ea1ed4d969614c2ecdabed8ab6873ac2fd60aeb0ff582d6c280e1499044c821a4f47d83ed8b0da54b4fef1bdedc84cbc2b3bbdb14a50be8a78143b960bcb0be58574c17a60a3305d98562c1216148b0ed8827949966914cecf6f0ab438dd99ed8eeaaf2b3d3db151569b68c80393db1fff0e2ba0ab43f3db1ed8a66b87b3a3db091567968e183c3db08c552bc687b62c8a8f6ce0f6ef2b4133d81ed8fff87c7d71da1dd57276acbb42f220a510b2882024281216570eab8235c39aeb5e50533878342a1a08c545768285c2b921d21446a62bb638520acd7d886cbb63ae21fff0f8fb53b43f2208510e4b8515c14ae09570baba56156bcab6ad5faabe46438521c16ea76d3f343d3ede6cf276c7ffc2c0215470e5382e9decd9b8ed8eb187ffc14eebf6d587687f8c3ebebcad04ef6c3b6153ea0ece876c7ffc3f3ec2ad0aaf683b63f2e1fff0a4f91ee5d659bf6d8fff8587c123e0a1f05cb8747d9cd98f6d8b518234df86a4fcd53b68747dbcd9a76d8f4f825bdd65a1f1f4db6a41142dcd9b6d8e88828a4291a1eaf04698591542dae36ce9b6c2e1dee5a1786f1b6c7c7cc37215b97622af5b3fadb816d57026f5b7b7c232016ab687c7c10f25ad933279dbc41482c0aceab6c2d3c168a916d04c7967a4fd92161b048d82bac2bd617fb5702bc6c4105e08990a52855a4698d916dd882bc6c52d09a16d8f8fa1914c371816d8af58246c1576cca4ef36fd9b4123e0a1f0a3bb39b7d65a150d45d67d9b7f86ab5e55936bb6b5493209670f23b92642bce150d4d36769b616728a6ccd36e2eb5f232091577d6a29b62e72d3751a846c9b63e3e14b90f0682c9c52120a777a36852bc3ede1eef0a86a2eb5355af9190e14820dbe8db1d6364368704c142616df0a868213c15729aad0e9b870a4159ace4d5bba9aa1390db1d6357d6a7eb43b9a0bcd0be68557c3da608c50a86b0015355a0acd0f1b67eb62a1aefadc5d6aaeb35f5b1d630b0487b14138a1c6f0e47854343da608c545d6a6ab42fae1c296dd6c7c7c157261fd61826aeb7f2321615459662eb62c9a16af50d682ce42e721f39045c852e5db5addad0557ab6b3bb5bf2b10473ab6b3db5be3850b376b6b63e3ec9ad0b5187b4d4b5a0ae70eb38259deda9a5ad8514bcac4a2be1e8f0e0782315df3215eb048d9202b935b91ad0514bcac428eea4d50f47646b615cefc350a0b686b6103e1f1f7e1ab3ab42d4eaead0e88878354a51aeadf95882f9b9d5bb5e55b5682c9d8d59b6ad8eb887c7c3f22085179bab28838d5b099f6d569e7e3f55b09d7055cbd353b55b16e74d56c57254c19eaad84938565c295e1f6f05f7a4ed439ce92ad8f69ab133c55b1d0d585668ab6399af0ace156c5335d65982ad8f1b87335d659bcad8a66bc2b3b95bf8ad6256b94b3d95b1f1f0586a5914698229cafa56c57adb8c9b4ad8aaf87b4cbb1594ad8fff82d7c3ebed0ace256c717c3cbeeb2cfc56c7ffc2b5e17af0437bacb3d15b091b05cd927e3915b091b05cd8e0dbe15b1e9f68566c2b6118a90ace856c5c9dc15990ad8b51bccb3c15b4fcd0fcbbacb3815b1f1f1cdd9993bfe5b09e93bb96fcb63a4a0b613a259c62bde5b17eb7d22a11e39e5b0b9b0bcdbdcb62bd60beb0403895dde3626192d396c27ac3ab61f5b0403ad163765bce550f0476cb61452fba0cd96c78f5e259eb2dee968207b565b1ce70514b9ec3165b099f7996c7b4d7319b32dd296871bba65b1d630ee682f342bce0a290a46be4b5aa5a146cee96c25bdf2899d2d8b0a8e184173615eb04f58201de362b330ea96c7bed2a5b438d78d8794b611a6ce4cd296c7b4df741c52d8f8fb12653a99f92d8a46856e5e08a1efb0afd82bac2bd61ceb57267c4b63e3ea8cd0b268267c297a4db9059e87a8c2c561e2b0495854ac3a5615d305e987f4c28660a330b19822cc176608f30ac587e2c3e660af30b058222c29d6167305f9855ac3a161c3316d4b10b5985a0a9f6e168205c39cef9450573770b614521e9f5a3c939dc103dcc2d9aa4b90b4fba6205f0edc8ebec9319e42d8f8f87745eb51c42d8eb887c7c294adfcd04f2b1b343b7236910b5887744396217010af8850943e1215b90ad487d042f2aadb5389977f363ae2156d0eb187ffc3e3e4db9059e855343d46162b0f15824ac2a561d2b0ae982f4c3fa614330519858cc11e6158b0fc587d2c2c16088b0515853ac2ce60bf30ab58742c386609e505e2b1b343b7236910b5887744396217010af885094144a1f090a4498ffc2b5216e3161687d0428a615950bca85cb42cea1e7556da87ad5c99a1d7d0514a5b342afa150f048f82b3c291a17a9059a82d645fc21fbacb66c7a7d659a83b5273b71b363ae21f1f1fa087f142f8a16e31616857c43932145304a485f63659b1d710f8f857443ba215f1048482894c7fe1fc50b718b0b439c21d4f0a2982d142a5ac3750bf2b73d46401e4cd8bf38205c15ce1ce74fc28585470c2159b3df982e6b519b1d710f8f8267c9b720b3d0b15824ac3a5615d30fe9828cc176615730ac582eac10d616730ab5870cc5b52f34d0ee885c042be2bb4d04f2a7534144a894cdda6c7c7c14ca0aa505028cafc2dc615130bd17cd362f621db10e208b483269b156d0eb1879f42afa084f3b8785f9b7a9b61b9273b8507b3a9b1d710f8f936e42c561e2b04958574c17a61fd305d98562c10d6088b0b39855ac13ca3f410fe285b8ceb7215f0c4a6c7c7c2dc6174305e185e8b229b17d104118da43429b3afb3ddc705363e3e1f85721a7f9363e3e0b390b9c822e5edaa0a4ed726e49342ad9ce4d8f8f82d4c2aca1f650e7287b945b9632fb0f35855ac16d615d30fe9828cc3a660bb30b7985f4c1256097361268267b249b1f5b043d8201d1b61c24d854f87a7d971a804d5826b3133389b0a291e9da3dd3589b08c572c673137889a150d4a78857ac10f6156d0462b30a5ac19c44d8ab68585470c2) (ReplayFast.packedGroup 6 0xbcad0e8f679f62a1a9b78f73ec7c7de15a1dd50e908727d2e7a3f6b18f5872f42c561d2b0ae9828cc11661c3305488a225cbea1f970fff87c7d44fa0aa70ad7be3558b31a27dea3e870242a1ab0acfe3ec285c38520acd41fa85a6c2bd6150d383b631f6113e1c770b4fb51f6164e947d8e4f8758c3e3ef5bd0f6282714392e08af0a57a5cf43c7af3bd0a58b6ef5f86a3f6b0e37858ac12561d2b046287b4c2ba61fd3051982ecc2ce61c3316d48a0a5777a0a295296856e42c9a0b1560a6b81943b9dbbbdfd1e8239bb77b0aaf6cf6b0ab411a614bd0b22be973e77b17d70e14a8ef4155e1ccd7c5668ef63e3efc350e37a6ec43da60acd52968239c3c1a31eb6dd68723beb7b1f1f7a5e877542f2ea2bd0f37a5cf5f86a3f6b0e5e858ac12561d2b4dd88574c3fa60a330459859cc38668ebd0ff7820dc3da60acd5626870a439ce8f750f068c7adc2e18ebd84cf87b4df57a1ff50f06a42b5bbea0acd7b028599bf57b1f1f715eacaf438520acd727a82ae43d72f2990b736caf63e3e166718f5beab3c57b79f9562668af629621e6f415eff0d412de099f0f69be8f4d51616e75626856e55e79f4bd8eb8bbcf43a021f91042887a5c28021d974b9ea62f5455a1c16cc5ef22f42c8abcad0a6b722f63832a0bd0ae9858ac9b7214d70a66b8ab3417b093305d9afcf42c9af0acdf9ed0b4c3b6215c90f907bcf79e7a081ed79ec5c35f921cf3d8f37b0ab57bda5749472eb07b32e7b1727761e87e5c38ee0a9f27e68758d6a7a1dcd05e685f34114e14570fb78797c2bcebd3d0b26b79b43baad0ed0469a33737a7beb2d7e1a8557c3da6150d4d56878dc298ac004da9ec5e5c2ada1d63511e82c9db47a1dd57e1a8267c3da6f13d05218590c2826893d8a86b87b3e27b1f1f409eb3934295e08e70f068c7ad5f59813d8f5785b9c3e3e1e0d18f5addd5ec7afa3d4dd8ae8f3ec7b140f0a8685a3c39729aad041b8531438528f74fd1ec54353559ba3d8a86a42b3b47b156d0eb1b72b5d65abf6d05218590c28261f0d58f6b037413bda23d8b26a08f3847b08d3472e608f7787a1dd56a766f0f77eda47b90469a5d73d87b1d110f8fa677416a608d30ab287d9439ca1ee516e58cbec3cd6156b05b58574c3fa60a330e9982ecc2de617d30495825cc3f2edddd0e3bbcac42c9a4fcd0514bbf756fba099ef7eec758c38260a130f538255d9c99b7dde3ee8209c2c4e08a705d3ad7d38fbb1d6375eea2f74102614130babb3933d7bb1e970a5787dbd84998bdde9ee8725c28aeadf4e9eec758d07bac24d0ee682f3585b983dd8eb187b14138aa52ceeeed3f3414528ddd0fbbbe57410ed8dddfcee8209c2c4e08a70f5382e9c10ce15270a66b1c63f3bb17976e5691ee57ed999dd8fffa5b742a0217910e4b87a5c28ae0a5704ab85d5d9dba1d970a46a8ab5feba1c170b228535c299ab0ace76eff0d52b0a14d70b2687b4d5be996dd8fcb82a7c3ac61fff4a6e87734179a09770fb787e7c3cbe0a29466e87755f86ab5e50aaf859343da6c2dd8e3687bec2bf60aeb0af585fec3eb616870462aa41319bb0a1f572eb0ab51cbad0ecca6ec71dc9f9a0a29706eafdb5f86ad4ed0b26baab43ac6b0dd0f628271410deb32cd86ec267c3da61e9f5afa783763baac1ed606ec5a8d1cbabdecffaec71dd5eba164d40f685e5d2eb9af5ddbae8255d32bafc3578566dd772eba0a9f73ae65d762d46c15cf3aee857414ee1d630fffa8d743d8a09c50adb822bc295e15af0437871bd03da0a290f6985935f741a35da7e6828a43d3e096d6aae82fb42fde1ed3562685934159a14cd79c087f5baabbc55d0e3ba2eb54abb92ad04cf715763baab95d7caee67b413edb95df5968593503d9995d8fff854043a021c97052b85d5c29ae81ed0f69859355899a15d8b8693f3382bb1e6f7e1a82a7c3f2e8e5d0fffaf7b4293dae5d8f2fb27b4143d8e5d8a5885914113e1c9f4b2ec71dc9f9a1c19632ec2c9c3d3efa5df596bc97584ba1615048a828a5235a1ce7550e7c9763e3e164d468e874ac1466841d30dc709763d5e096f0f8fbacb42c9aa1ed468e878f4127a9b2d0b15878ac1256152b0ae982f4c3fa6143305d98202c1616158b043585dac15e6160b0b3982fcc2ad61d0b16d4bfe75d41abd9d5fce7fe762a8a082edfcec7c7de33a1fcf0ea7b819415d2c39d0f47bccc43dd21da50af582264170e0b5b190082bac162a1fdb0f1d82f142f7262bf281c9da2c138615d10bd1879e43b61c39d8f8fa456569eadb74decec2d142dcef19d0fe7a66743d1ee59d0af5827ac3eb60807468c796763e3e0b871900ba995e8ca1ff577d28703b333bf3310f74b135583621da57a567c6773d3a1e6f468e874ac14661c3327e685d342dce1f1f5222af5333d3b1fff0f8f87445e63a1e6f50f6a34743c7a093d059e858ac3c56092b0a95874ac2ba60bd30fe9850cc146609330e9982ecc10160b0b0ac5820ac10d6176b0f9982bcc2c1614eb0b3982fcc1696156b0e858572c38662da96b8e8533d5092909d0b17ab8142bd6091b584c85e3d22b2b4f50e4c85b8c15d221d6c84ec75c43e3ec52d4ea682994294a0aa50e52940e4153216e30af8829043a865f595ada75c76291a9b2d041787c7d5c0a15eb3d5c8246c1736e5314b4287c3dd95aabed05fb7cc763ffe1f1f6796a94745b520a730b3982f4c3fa60bcb0495a347411de174d750ebd4731a3b4db950f67d47612da08950e4a855bd3c0a0bced28ec25b43ffed11d044a8725411de174d0a46ba87522da156f05e7b77b4151dd11dd0f6878f49b72162b0f15824ac2ba60bd30fe98202c2c16156b5b0e93f35365a082edb0eeb8142bd6091b750eac2643ffe178f6d0ebb2b43c1dda1dd5f6892b5d159ea1df4f6bf5b3543b1cc90f4f8227de15a164d0f57875c43ffe1f1f520e874043f22085105788295cc5a61c1768f6828a4299a0b170e338535c288abf44d20ec5abdf03a4fccc20ec70cd4889f81de8f68e18414529d2d0a6685d342b360b9b0575857ac16b608075702bc6c41132)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8a70e5387a9c174e8c7d059c85ce43d8e9e830a93b8dd5a6e9e5838fffbba0c2e2a1e2704cb87edc115e0b6f047782bbc2bde947d059c85ce43e7214b905478539c1452de83728ca713586e9de838f0ab32c33d071dd578567ba0fb6061d85050a858543bca0a770fcba5a0e2e4e1d630fffa120d8506087d0e098284c16be17e70a5ca5cf5ca5a1e3d046285514133e092f7e1abc4b38507d4836e41a95f4297215e6ee41eb20c29bec483040b6b20f28fa14b90e7382315f28a91acea41c7ffc3abe1f9f0ef3b120e2972f882c241c7445d105f883cb9e8231509f9d883845c872f52e79e8838fff823142a8a80830fb787e7c38be1e5f69968557df86a0a1ec041f1c0c3d5efb03043e85b7c125e08d37e1a8247c291aa703042785ce5365aff5cd381c53652699c703ca568775505e9fb03f856aec0ff86a099eed81fc7f4167217390f9c822e429720a770ab68758c3ffebffd0e8e821f42cfa1e7d0abe8704c142615a70eab820742c3a0b5f0bf38213c2a1e518b0514857ac13d61f5b050398de43c7ad603048f85234d2f23e770b0d8786c15d61eeb0acd8776c13b6ae030bf2870542c72151905ac6b80fa4067579049c8749447822430eb01c5c0c3baaef310fde825343da61d9f6901b600de8060aeb34bc859b4eaf2159b055690b2ba40715e50fd2b8cc520060aeb0b0d87b6d7e5a0b590f04854643b3642450f7582f6be807d80305758566c3bb609390b1c85a44382215192165af0d3b007161b0f6d852ec162ab0030bacbfcb43a31b0038fd485564e31590038acd8776c3c12424505b0854657869bffd8fffa9ff4294e1c570fb787e7c3cbe15e70514b4cb52ffb0a1f7e1aad2b34ffb1fff0f8fbcff43ebe0aa70b2b856bc29de178f4a56877550469f3fd8fcb85c9c2adaadfd054a85a54295e0bef0e73aacb43baa93b50f69b96335bfb1d63785687755f86a099f0f69be7f43d8a09c50437b6cb411cdf9fdecfe8205db4d9d9fd8514a75f53899e9fd8e8f82b9c1452e51961ba7c7f614eea1fd0e4fa5cf43c7ac1fcd0fec717d4af9c1fd8fcb82a7c3ac61fff0f8fa13f42d46e0fd05a9854543da60ad30a6987d7c154e15af0a778584c2b0e0b870bc382bac2bd60beb05ad827ac100e94ad0eea8fdac2e7a1cbd0b15878ac125615d305e987f4dd6ea158b0b05859cc17e6178f16d4bb9643ffe1f854698858bb09fb1fff647e82a9c11be08d37e1a859152cb9c8fd84cf8234df86a16450a5e85c9d8cb9e0fd8b51a1df43fea1f97054fa95f43ffef77d0ec087024154e1fa758567ddf69f9a156d0eb1a31f4148616430a09a95e30efb0a9f0eb187ffd4afad57d0a0987e9c11ae14df0fafa21852e7a1c8705758566c70c2ed7d6cbe8205c2b729d7d8b86b0d43dafb1f1f16d4859cc3fa6092b1fb5b79f3aafb1f9727e685c9d18f9a57d8fff8529c38ae1f9f0f2fa31f3b2fb1fff78be8249c2b2e14ef05f7b51f3e2fb1d630fffbb9f428261fa7046b87d7d10c216870af5a79f3bcfb) (ReplayFast.packedGroup 4 0x8c7ccd61f4e0c153e1fff46618529c38ae1d7705b787dbc3f3e165f0f2fa95f5fa860b390a5c878ddbbead32d0fa2a5ff319870a770fffa630c101209970b2b87d5c11aefd437856bf0d5f8fa1cd6cc61c7ffd6a861d5f0baf87d7c154e15af0477853bdfa86093771a18779c285294ad0eeaa0bd4298a15b9497abed0c2fca1c15557aaf9142ae209710af59ff354e59fb43a4fe9100cc97a15eb0ab8825c4123694955d96875241462e655374578d0e2972973d5ea1872f52959fd438a58bba0b7a8794ad0f8f87755f86a1e0d10f5b16641572f6d4daa1fb90c2e4e85430af78539c29728c7cc2a1c55b43ac6f14305218590c2826f0ad7e1aa24f4133df143c63e82ce42e7214b9047287f9c39ce08e74f21870a51486f0accf21f960c2ccdee438e88828a584861d8104d0856843c4e17a70fd3b290c2962aa437e1a8519d541a9bb10f699ba2b5487a2ad0e937290fcb061746c521c7755f86a8b8304cf87794298a96834dd87090e2ada1c190adcad10c2e2a0a950b4a852bc17deab2d7e1aa957368879e834c21822bc2bde8c7d0b9c82a3dbd06e5195626b0dd330871d63682187b14138a086f0557a94b57605d043f3c1876143bca1f450462b5e0d18fa17390f9cb3e0c2a3efc350f6f73e0f2d061f370a1b822f5ec29d7838fc1a5a0c2e6de7838f4f87c7d18fa17394dc18513d046a151ecdc1e2e0dd3fae5190b51b13d31707fc357f2687b4d89e9d3838fff824042942154704638209c2c4e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfac36c1185cdc2a6e8c7d6c4182ce42e729bb15d067608e383208c50e4f87a7d057a0b390b9cbadd4131dd023ffe1a31f43a3e17370a66b08f413bdffc3859c85ce43e7208b90a5c85b943cca08e5040f853342e9ab3c36efa85cdc13ae1ed70b33852348372b10548b6bec659787f1b10ff2855150b85b3c38b73828a4291a1c9f0f4f91ee57b86916d04c76f70e3c2a1fe50aa2a670c3c7a4db90f1582f4c15e6088b5ce1906e5620a0a0f42e1f470c3f52415edce1c223dcd86158ecce1c7c7cede208a905078263d620af1b168e1c55b57a62c8ad1f3b857ac3c361f5b0f7585c6413b615e904f4822743f02678b3a25820e43dfa4c08f361c208d4299a6c385668733479c6fac3fe1a8277dfc9a) (ReplayFast.packedGroup 2 0x17270fcb8227d2245d1238a46a708b2247096f04b687ffc153ee2230af687e0c108614430e2187ebc2eda1ced0bafa31f4167217390f9c822e4297216e50f3282d9411ca144f0e8787f9d04460a290a8fbd2c4299a17a30f6f7888e9f9a1e6f0593b708b04471f1f0eeabf0d5eda9dc238f57ab08b384783ed77968f9db5847a6c3681187755f86a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1c970f4b8515c14ae09570baba31f4167217390f9c822e429721d170a8b8719d04460a290ecbbc2b4291a174d6891906e4299afb195882b2f0b324716af4d618593414ee) (ReplayFast.packedGroup 0 0x38ee1d710fffa648c3a02179105788751c3c2e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 21 (by decide)), ⟨(sz.scInitC), (sz.scIncC 1 1 (by decide))⟩⟩, ⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩, ⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 8 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩, ⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 11 4 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩, ⟨(sz.scCapC 12 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 18 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨⟨(sz.scCapC 19 (by decide)), (sz.scPropC 20 4 (by decide))⟩, ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106)) (b1 : f 1 = true) (b3 : f 3 = false) (b32 : f 32 = true) (b42 : f 42 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 6, 65, 84, 113, 123, 131, 136, 155, 169, 193, 205, 207, 212] := by
    by_contra hno
    have : (neg 1 ||| pos 3 ||| neg 32 ||| pos 42 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 6 ||| 2 ^ 65 ||| 2 ^ 84 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 131 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h6 : (2 ^ 6 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h6, h65, h84, h113, h123, h131, h136, h155, h169, h193, h205, h207, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 6/2=3 by decide, show 6%2=0 by decide] at ek; simp [b3] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b3 : CertH5.Sinz.extAssign p w 3 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (3 : Nat) = CertH5.slot 2 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (2, true, false) (by decide)).mp ⟨i, (coord (q i) 2 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b3 b32 b42 b56 b61 b65 b68 b77 b84 b96 b102 b103 b106

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 112709673787525)) (.fork (leaf 112710479126669) (.fork (leaf 112710479093893) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 44531361898505)) (.fork (leaf 18143082815497) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46731190509573)) (.fork (leaf 46732801187861) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 122109330011298504329281668)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47830836371463)))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118209782145159) (.fork (leaf 1253401) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119307280507017))) (.fork (leaf 119307280490633) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 2080595987) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867)))) (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 1384489))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 128104447402149) (leaf 128104984289445)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 1433647))) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 99517816152213)))) (.fork (.fork (leaf 103915996881045) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 100617327796375) (leaf 135802505322663))) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67623924949019)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997)))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969)))))) (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))) (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 1646665))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 1679437) (leaf 59928551710789)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)) (.fork (leaf 121509793849541) (.fork (leaf 112713566560397) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 122609573945487)))))) (.fork (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))) (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418129)))) (.fork (.fork (leaf 62127843385361) (.fork (leaf 114912858317001) (leaf 123709085573325))) (.fork (leaf 123709085573321) (.fork (leaf 123709085573265) (leaf 123709085556937))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 65426781003847)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882121)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 136903762043033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))) (.fork (leaf 141302345490653) (.fork (leaf 123710025179345) (leaf 141302345490649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 141302345474265)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))))) (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 140203773452495)))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129722695761))))) (.fork (.fork (.fork (leaf 70926084153425) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))))) (.fork (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))) (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310323383))) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 2039929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440393833) (leaf 66528440393785)) (.fork (leaf 66528440295481) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8523833459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816747)))) (.fork (.fork (leaf 17114816699) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243728991)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4342047) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4309293) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183)))))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4260199)) (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4325759) (leaf 4358527)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4596271) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4473223)) (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4489647) (leaf 4506031)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571575) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4555201)))) (.fork (.fork (leaf 4473285) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451)))))) (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4407775)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4506087) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4588023) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 98967723868206)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 109963242962996) (.fork (leaf 14698315828) (leaf 123157382692916)))))) (.fork (.fork (.fork (.fork (leaf 12080472116) (leaf 15772057652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 16643981379) (leaf 16644595832)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16643981427)) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188)))) (.fork (.fork (leaf 37984780302) (leaf 38253281302)) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38656098346)))))) (.fork (.fork (.fork (.fork (leaf 38924746820) (leaf 39058980934)) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39864483934)))) (.fork (.fork (leaf 40267268206) (leaf 4964915)) (.fork (leaf 5046837) (.fork (leaf 41478251061) (leaf 5128809))))) (.fork (.fork (.fork (leaf 42149421623) (leaf 5145195)) (.fork (leaf 42283655735) (.fork (leaf 5210739) (leaf 5227125)))) (.fork (.fork (leaf 5243511) (.fork (leaf 5292669) (leaf 43491762747))) (.fork (leaf 5309055) (.fork (leaf 43625996859) (leaf 5325441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44162933309) (leaf 5390985)) (.fork (leaf 44297167421) (.fork (leaf 5407371) (leaf 44431401533)))) (.fork (.fork (leaf 5472915) (leaf 44968337983)) (.fork (leaf 5489301) (.fork (leaf 5505687) (leaf 5554845))))) (.fork (.fork (.fork (leaf 5571231) (leaf 45773742657)) (.fork (leaf 5587617) (.fork (leaf 5636775) (leaf 5653161)))) (.fork (.fork (leaf 5669547) (.fork (leaf 46981849669) (leaf 47116083781))) (.fork (leaf 5751477) (.fork (leaf 47250317893) (leaf 47787254343)))))) (.fork (.fork (.fork (.fork (leaf 5833407) (leaf 47921488455)) (.fork (leaf 5849793) (.fork (leaf 5915337) (leaf 48592659017)))) (.fork (.fork (leaf 5931723) (leaf 5997267)) (.fork (leaf 6013653) (.fork (leaf 5939787) (leaf 6079197))))) (.fork (.fork (.fork (leaf 6095583) (leaf 6161127)) (.fork (leaf 6177513) (.fork (leaf 6243057) (leaf 6259443)))) (.fork (.fork (leaf 51948511827) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe5595425601ce81d4e0ede03bc23bd81df74d52120e8fff2ac5a118009100e6f075301d890ec80ecfa6a90fff2abba287c0eb20770079381e500f340f36479d03cf81e7e530f079731f840f448ce704e7814380b49291ea768d574439cd38b8200a1211aadc840e048f81d0a684412111ffe55634246812380eb80ec643b301da4168e534a0ebd556147bf535387ff955710f5287ac07afd35487ff94efcaaae8c3a29aa0f8787ff94f300f8407c403a403cdc0f500907464ba3ffc131e53d607b3a1434a7b084e6029c814e80a64053404eb813a8a44c8f0e45f714f690a5a052e0527814a8a7d28c7f0db622fbc0bf405040282832180c840d67435a21ad51adc8438078fa19d419dc0678067b02cf80b440cfe03450347c1a5c06c9034d0365c0d100d8f033d01ee515f454b0432801968193e866642d902d9c09148492044315390a9f05509447793b8a867c12110b90d50342e91381d9c5a45520908b3a226cea26790da40ddf46e70367809228dfb023b0a068200210050b90897b02620131409c48896040b2209808d24dea4209212590da406d442d481cd00daa12a1271704846a6ca25ec098809fe0271263a9089206d206e703769a2ac1721a99485d2055302f98a974d4b303672367d1b3c06d003708377c0dfc54bd9985048466cea31f90da40e4f4395237381b3c06d60248a1b841bbe07001a86a11d83184267a080285c842e902a98a966041242a4cd8d8200a20ec102f3bd60b908c976a3e35230a9440659472fa1cc10da006d2036c136750ba450cf9c0f090742422199018f60c9f66cea307c0cbc86d202d4816a81b9c0dd602452127008980491446b824dd10fe08b768a7900b8483a325d12f604c404ff063a90da40730032ca1990193e8c1f032f216a80914844c09c5040142e42325da866d45c44bd81310098a54600209337a90d9c86d206cf038580e600736038281c940cb28c5f4332017940a900c9f42af2307ca7bc197a08008826040b2225827141005120e848442e42325da876065943320327d183e065e42d4816a8a80e848a42e9025d80bca0548024e13675133c86d206efa37381c2c0d9e0248a2b5d0d9c0dfb0447061cc503417211cbc873046cf01b480e4a4d9d42e90c5f8200a325da8045421032ca39791cbe8d9e036801b841bbe0df7037f15088133c8a06425d1873826533a88483a17210cc80c9f460f819790b5205aa0245212700898540742e9025d8a822897b09c5048444cf336750de086d20368037380df80491446b84f9a73422a9c098808ef29f38a068483a1211192e86ce4368a36780da406e906fb837380e60065943320327d183e065e42d4816a80914849c0248a235c09f2893744b3d0d087ff816943e2c17210dfc8dff43680369c1c6c0e3e05dd2309c2fb416a40ad0857002b8866ca68fa337e8b34273c087145261ffe0aaf23f0926190a1c53cd23d283c39139d4dca09cd4dcaa6b8535529e421e869aa41690168e53c203da03db8139f4a5a8fc207ca2559d34287ff818141eac0f8e07c3213a4a44c85a405a381f210bf81ed60b908c9747ff94d6ca71c85d802ec817680c0a06090305032bc0cb0074c03b303d581f1c0f86447b0255808ac04e9291332b74a72c050d296701ed508704c88a29b535205fd01ed577644408668e2a05119cece3ea7188eefa6a75389477301dfa9a84100509088fff29bf21044091a075c076321da4a6944c940ebd0fff29b681f100e920f3703d401ea409d20fff29b91324508703d9e155e47e102be0df6d09d51f1e9b1e535c02e42325da6a88bb6061d030fc0c400cae03e3013a4a6bcc7e128cd4c1487b7210e2649c1eba9aa43ffc08720e6e039c81d211d2c074e0274d3428274d34f827402fee91343bde51e43ffc1d1e076107bda1f029a151f841dac895602d2126e91b8c86d2057db11082422325da65085a605a703a380ec00eee07a703d3c0f7c0f7f2913345458fc207c14673814380af8095602d2017111c5e86d214cb24cca56dc1001a646840a076f81dca90342e3da61c8b9f03a683b380f400f5e298781ed98fc207c94673825580b480a1e24c1215f015f604ea19eec9b68557cf9c820034bfd0810073e03a081d28a44cd30527ce0e87a3f081d410a1c338902be02559bb742e3da5c685ce03030303c1d8e0f3b07ab81728172c09562972a2abc8fc20f8f467381690143c496042be14b9109d437b15df191e680854f0a69f001ed295b92586a5a6875803ca81e5812ac52db0797a2d1e64651f841e8c850d0673816900af81333266a0782a94ca2abca57052c3291324c6d1ace86b546b7219d40cf00cf6067f01a200cf4057c6ef9053c291e225580bf807b042868339c0b4849825e0a84f1e4ddc100108120eb7245d148990ed4931b46738359d0d6886b5433a833b80cf0050e035681ac00d780d5706af835980d520d8f096e0ce2012ac4ae864c1215e4785c04ea6f675296475b93e7075dd45b0a47c8bee28b383d1c968088f61fe12169012ac0f6f555e2337c17de05fa05fd014341ace86b4435aa19d419dc0678067f01a840d92068d034901a680d100d8f0937949990a741006472f21cc10e628d9e03690369c1bbe06d1071b8a4c08f50442d24388784a93222bee931c4d05e8fd3ff909088a4f0295014100a0a0c8603c72f47d0a6405342803a1b480da20dc61498119e8a0168e5e472fa1cc9a02c0d9e036801b54193ec6c1437481bb00dd00b67222cb168c0922d14e0b8ea116427154899a2ce3d1e1e8ed22c03d82337ca306d18202828281c149e078d44ab11b740af84421427513e347834339c0b48057c04ab028789399260a0802848447ff93430a41c8464023281234091c0ec643b301da4a428075e63f082bec1dac8a1e9adb0aaf057f82d1ca41e8ce79ab743161dad0fff290223b7c0ee40eee03bc23bd81df647e626df0ee782e42325d1ffe51f242ec01764195e0658074b01d901f0cd1f32682a1ed50b2c057c256ec3fb8557cf8f87ff9472c0f88074803b101ea41ef6501d68ed9479d155f32521ffe0f6764c4214a414ae052e052f84b7127320d8f433c033be521c1658a3a84d1364c4215f025b89c3f6b990aaf02d283ffc0f8ad183450381418087004eaa2930484464bb46dd0b4c0b4e02d403a380ec00f4f03e0146f50b2c4d054557d151a5a9b1f840f828ce7057d82879de9c241da34c890f03ac03adc1d9e51aa03b52337c8fc248ba45a382bfe0e9431fc19ce3388057dcc1682e42325da31a519328c222abc8fc2519468cca30fc0c400cae057dcd94a200b2abd0f2c057c0999ccdc87a34ad5839f01d040e9c373e42be12b98743c1658a312874e05a3cd05a8c222abc8fc24d0542d207caa8b3cd13866fd1818507031fc9f9405c847ff91f84a2d8517942ec4fc187ff945d41ece8f66a2d10fff28b883b181ef7459a0908d16d42470115a040545468b343ffc0f5287ac27f707a4847b46a3821c501b87ff8263c08704c6f680d81434167c514d43dca13a81e1ccfe75cc22359d0d6a8675033c01a840d92068806c7d07883e01445c7b34f6342004f60820043ffca26e514968980f8687ff9445c98de859605a381694167c074803b103cd81e6e07c543dca337c134c505a427713ab6897c325d1ffe065503a703b3c1e7e501b0f890b4788110fff25b01341ca22e4c6f42cb02d1c0b4a0b3e03a401d881e6c0f3703e2a1ee519be09a62847214107eb4c990036901bd00df144521d1c076003cd4dcd87ff931bd0b2c0b4702d282cf80e900762079b01f150f728cdf04d301348a11c852d0527814a8a1548bee0db622fbc0bf450f006b3a35b90cea0cf6067f0347c1a5c067a07ff82be8a1c450ba1e1d0401424221310098a33a202682377d0de08d9e036801b380df833a8494684128200a267d1bbe86f046cf01b400d9c0daf06d71432d185e50cf0209220980a92046d04b7847bd10fe26da10760aa704778db0270cc10010802d0c10209220ec154e08ef040b210a508825eba0800882602a4811b4102c91ef444b3acf82e42325d09840a4619ca2f48567b608a704e3a19650ae80614065f032fc9af84e721775040142e43407509840a4619ca2271da12a099f46efa37991b3c06d5036701c680e100afa0453818500ae828160abd060019e1a1c691b3c0ddf02662229d9d1541dd17dc1b6c42fd0359d0d6a8675033c0347c1a5c06a1036481a200d2c0d8f283c0134424de398346178cebd149d3fd624df3ffa67049af70361219d40d1806c609379407595c086d2037a01be009a4090742423264009843394647d81124114e04915e190a06c092408fe464fa122908e0d48a120e8fff078fa1414189e0515281583c3995c086d2037a01be00e6004d2281d0ce0935ee06c246c3219d419dc22ed434e01b181a7c333f0d97813c108d4048a540d8148864fc325d36d88d67435aa19d40cf006c206c78191518ce0c9f4261029180cb433db0cb34f684db62359d0d6a86b6433a819e00cf2069e035081b240d100d8f069dc38d87ff93f9c78742d1c9fdc50002637a3d3a7f5c241d183e065e42d4816a80b8a848a42d901130093c88e79c330c97495f8327d66e11b061c5e0730095f8327d8d82866402d94fea82422247e7d5c241d74648c2f27faa29380a420520064fa45c02454241d0a608a2f028c01229193e8b678d830e86075d03d7e6cf41f026e6c325d0e6010069bd7040067d52293c0a52052127ee210281dec0efb23f313718773c1001171e8fff27e4a14f014f40a7b03a101d701dcc079507a701ea11eac4fca03d8336b5155f345218ff012a0b908fff2686128f022d04fbf42ec017640ecc4f901f0d0fff27d9136619ef6043807ff935ad9b9a4c4242cb02d1c167c3f9c0f7305c8464ba3ffc176c065603e233e726cb42d1e637c1721192e8fff047b13e6d176c0bb7032a819581df607ae03e23365922d00b47992905c847ff93e350bb205da03a601d981dec0f5607c3245a00f6a8b47021c4408a6de22abc9b8c4d9327c3a3b9a51e43ffc9efa853c03ae01e541e9c4dbe0f510b472637b326d40a43ffc9ef48eba9b3f0fff021c137349884859605a383b181e6e05a5059f01f150f728cdf275713da01e3e850c04c7cf678282c3ce8200213b89d5a4eb84201020980ad80afa027d010010b908c2e022093c690ba40bbb0603025d80a904dea436901c340e4807302797937290c680619435e235e91afca78a433a833b819ec052a06b381ae00d200d2f0341049059c02b3af420a81890116eb32e66f3a112409bc05b2033202f790c2c0a970af10401460b8307c9e5005ea67392dcec71d42e3d192e8c460317019650cc80c9f43632363d0cea0678036101ad422ba321e0802890745c7a17219da2860e277a810490d9c86d446cf01b541bbe0705038e0cf0c17748bd60553013140ba2ce1942af226791ace86b549aaa113008b2054104b3819d40cf00cf703440106108d2122a090885c8426202a9c11de4ee20214a1124114c4e1945eb02ee99bd4871a4369036781b9c06e10952049186d7a1b610db48d9e03680369c0dc20ddf06cf838d81bfe08fe59e18db15133c853204f389ff8200210050b90cdca45eb02ee90c328e36438e235f94f1486d0036a833d80a5406d8036a01a0824828412420a81310154e08ef1b6008b7820022be89d560619435e219d40ce80816444b139ae6c0c14b65dcc14e496c0e496171e8c17060f818389c248675067f0347c1a5c06bc0361025bc186eb38266fe014a8135ece980d9d8c87820022e3d188c06412747822dd5a228420041fce0e820022e3d0b908c2e02248225809bc0816433b219e9880c8cee067b019900d720d9706b7019990ba285b205eb02f79152e4e7205dd238d90da0070c0723aed48603025d80a90055e42f521c190da038ee1776062627174e548200a12119c0ece2d03690f0c81b9c0dd60248a28d8126e887f0447026d9082489670367236781bee07256d170400424221865880c06bc46bd235ed1afca78a440b219d419dc0678067b014a810760896034c81b180d940d8703411381d09c48c9f4643a1b48107e065e4319037381bac08b742d4938b410fe04915e1912008633cdfe8200a1721148e047627108104908da08fe4370a36781bf6071a9c3505c846cfa1b510da006d5037f01c7066d2281a171e85d1435a233b80d24069a026084e28200219d026e2a9529aff04e2434d234d919dc0678035a01ae93da410050da20e3702092cf0c0975368a171e85d1431a0186522bc321e08008907426b022bc110c04e1434d234dd19dc0679033b0343c1b1c068e040b212297f5c327e24c132fa080286d10804cd9d8483a2e3d1ffe0c9f4363236391b1ecd74433a833b80cf00485023481a280d840d0706af835980d6a0b6e023a012590ba286340643a161058fc3ffc0ec24c971ef712844313025b80a8c4a221ffe04ac039d03a9c1dbe0772077701de10afc0b479b1d040066dca102a3f3c1001171e8fff26c9936610a780a7a053d81d701dcc079503d423d1d278e095626d3a10a838682ada9b46118942d202879c08431fdbfbc17210de20e37268707a945a3cb0382e421bc41c6e33c3265f8bbaa51e045a2689c1eb822d03dba0a1cee8e0802848442070247c0e8532be77d731be0802855e66c4a498c382c17210abccd7c038422ee90daa04c506f3099e834c8359e661c10010ce813d325c90401438d21c711b3c06d5038281b5045ce157a120e86c64364219d419ec0cfe0344939d84ab016919c8c3ffc9ab48e6e039c81cf80e820e8e03a423a580e9c0e8743a82dcf919ce0b4602bcc98384ab2c6e87ff9353508c00ea603ac03adc0ec0076243b203b3c1d76876a45a34ae682e42325d1ffe4a3c2689b34e1176c0c3f0310019540cac076903e221f29180e050e067382d180c90cc6f60868e5682e42325d1ffe4d2b42ec832bc0cb0076607c321f2119ce0b46057dca6287ff9346c9a4a87a943d8a2d1a581d3488992c0f469a3f0fff07bdb32603e0c3ffc992c07c5555c4ad58200a12111ffe0411024703b191dac8b4699290fff07b3a1e900f6a0f6603af03dba67f410050908840e048f81d32657c1cc196bc1cc699fa07a403da83d980ee80e8702749333e5a051f8409d2057c1b9f045a094784cf143cb03d3c0f584ccf04ab36b0864bb33a9195e065803e421690955f0fee09088c97666e133790b4c0b4e02d401f0519ce050e057d81691de9c2bec999f33460908849007a321e0919ce050e26678255809d43c26488129969b58229be574c165899948f2e63f0816903d14273c99700ebb03d201ed01d0e08f699771363171f06dc0386011542bc425d84cf437381c5e10740b8b05a425692337e38651f849968874a02be355199c40ce24996005a495a505a490a30401424223ffc103c081f048f01d251d3c0e9f2650b32898fc205a40ea30b470e8904e9264f132503a251f840ea28afb987706d1436901cc257142d1a5a9c2d1e5a9c2abc0b4a043898df4b5366378f6e87ff83e180f880f7b26210f6787ff83cdd0f3c07a1978f053a04eb013a894ca078866408ba6986e418400888484d03e42301c98e03a33433a819d01a1c4c725d072eec10a544b3a548d33d95d0ca5c8a59e926f82e42325d1ffe4c42461d030fc0c4006210311032b80e9c0e9f076781da41df60f3f03d701f18174e065103e2213a495ba057e04ab131510a1ceb6e0f94c6a502848ee6583f205341ddf2ed50671e3b59036901ef165928dfa06ff02fb8132e3b396e790fff057d130e9143e0e7e03ac930b879b4143a57443ffc98688e9e03b401e80985c3e1e1ffe4c2c474b81d941e7607c255558efce5e443ffc9804866d066f829789844873e073f81d68978e3cde980acc0c260713075982a3bfe98224c18260b21ec10a1d301e08724c120ea14c14428749fe83a881daa56ac285a4c1429bc95d0075195c90ed644ab4be0829c829b896cc49fe03a8b41783ae127f83d843ffc0e920ec696e14bbd04e7812111ffe4bf9448f01d250a1a095697c90fff25e212fa40ec40ec603bc03cdc0f504bea21c003ffc0f8ac3f3428292d6478fc281e5bb52f310a1249b54370b27c06e3cc4440de20e0e071bc3bd828701721553893d10369038bc0e6010fd42e32301c257c8abf42b024e9c1cac899f4268236780bea05e966c54bc725728e8690a712b020da32e8e0eb00edf03cacb5387ff839b80e7c074865728aaac0a1b260a09cc0539029d029ba5dc46bdc937c3ffc13ae09d6027512eb897528460073781d6095801d8a1ffe0439073701cf868ca1d221ffe4ba1439d03a9c1dbe4ac00ef10e0e071bcb4787ff92e6d0e84075c03ca8d1943d4412111ffe4b864246012341d8c875665c90b15c76b431fc83cc9b6c435aa19e00d10126f24608f08561b88dc6436940708242217211ffe4b80448f0eff83a4c3ffc96a64b76479b92dcd632e050504832120987243c7e1ffe4b53079bc3f687ff92dbc96a643800f8b0401424223ffc10f4087b021f021f80e92c9eb0ea3048447ff812341d8cbc2149f20ed686e72373d0da40da7071b86be967869f420908bf5a64c801b481b9c392525994b4047b332d040afc4ada438b238bd1b3c06d2036701c681c1c33c32558a158114dc343642a5286b857fcae7a59e23cbd0871101e7762343a95ba0afb9661040046bd235f919dc0cf6069781a08136c88ba420a9c2ea595b2c11141c094e217cc0bd84ab0c44850b831004369037180de20e37258226a4c18fe470c428682fb836d8c3ef06b3a1ad50d6c8784433a819e00cf2069e035081b240d100d8f069d849bc960a4b08429d04019673121c671ea1aec1542078e8282b55a8286cae9824223ffc0f2c0f4f03d4a1e9112ac04380286815f867d8870547072383d1b3c06d206d381b941cbc0e2f087ea371c200c05c658f02a07448352b0919cf27fa83db2b6a15ff078614de05391a26cad68803015f953841b441c6e33c367390cdf955f04ea1e1f04ea0f0d0484464ba1698169d07be14eccb620f9407b103e44ac287b7a2558958e92dc46c7a19e019de06b5098d815f0216ed7220af8059e07bd31ecc24df104212ac311295752a701a01a1b481c1c0e3719e1b3df87b7b2acc0af81333078b22bec0a1b1e9e09cc09ce918d0401654b85c88336814a414ae052e052f84b71273206c646c7a1b210cea0678067b0349819de06b50344929ec0f9007ca03d892a1c95248957952906f10707038dd9eac275c0a1b2372775e095625440143491b884ea04eb1290c2312b0dc1e2d0bee55cd05792540214e465b086d202be01b45a34cd00d0af8338f03690c4047b7c1721192eca5742ec017640c12060a2538a4d6827cf29260a1c045625329298117dc131b218c81ed55adcaa3644ab010e252c415e40af807b55ddf2a986187ceebc12ac440b03daa301c5adc84381af02e86647741721192eca4445db030fc0c400956050f0ce391cac8d9e036706a4c15f6eb6e0992ca4609910afb93fd04005df68b8fa521215f2205c143812ac0afb24ff21e910870eb5e080285c847ff812c009620e7603aa01dc41dde077943be03bf8945c850e9451078063f081dd1168e34560286ca2682d202bec9436866d029d0339c200c8780472f31f841b3c077446efca0ea50601e0119be47e103ba3284883b28bee25033403829c8cb610da406f120eca2fb8266c31fc09d24a0303ba2301c776686d20378810e04cf415f02666076c42750255a4b0410050908c9db421c821e810f6043e043f039bc0e740e7e03a103a5c12ad27ae1b3c0da7038d01bc81c1f0ef693c60744564e0c4410da40e3719ff326c4fc9c15f02666073c64e0b26851cbe86d006f7b3d8a4e58d6ec67ba372924eab265882fc4e9c939e86d2071781cc026f643f61b8c0dde071bb5b8952fc9bb883a2cb610dd086d2036a838dc0e5807320838a417d4e44143467fc86d2071781cc012ac6b9609d4e042080284844232011959c946a4dbd8c1005090884640232848182e42325d934849a605dd231580a9005e5032ca15a98178397a192e8668932f05c8455302f985774325d59381ae54dac038b90cb286d00330819800e142b5a199e2bbe0e348e3746cf01b480e2c0dce6abb06e146e3a36781b4e06ce038d01bc86786db161ffe44011ecf0fff07b3b1f843e2c287951e42e3d91b88c7f24b7a2e7c0ba0074d246222abc0af847a514cb30fe0702086d2125381cc06d608bee91d5476c24b1214f00e800ee607938273c7fd00f4749e38a97c11ec4907701509cf92c10ef791c9040142e43238c92208a7e053f815000bb80741075b83d5c929e85791a25a1b481c1c057c6a41492c1b5832521166c07a442bf0b131a25d24f00f48c93f42bf0d12d0da40e0e1af0210a99f64eb5d15fe086e5adb1333057d83c1d5844334e598b0b2700e2c8e2e46cf01b401bce0e5e038511f7009a5230217dc0afb1a25a1b481c1c0aba03d224c6d1ace86b546b7219d40cf00cf6067f01a200cf40484485b849bc1176845e42248cc585938087f02bb2444c83cc10050b90c74f4258012c40e720ea6077b82bee483426ee425cd12d0da406f1247e323f40ee8b3da45f702cd9b584301d9ed523ea47cc1494df6c10e0983c1dd10af8133303b63212d085433da45f710fed0cdc0a5f8fbf0529052b84e64088822ea352686ce436a236780daa0e56881347c71e1f077003ca0d328493423bc18f031d50483522a1915648d3479381e500f44c7e1079724941a27523140f600eff03a801da80f620f8f03e4813a454a20f6f42be04ccc8f8e3c5a19bf230e54a21eda916e485155d10a0e85f304844261029186728b3db022a342c8200210248fc23aee155e040142e42a94514fc0a7f057f907b168968bee03690383855d43b980f00c7e16d2348a4477301e018fc320ba914487728ff5484e2428813a4912607b003a801da81f1e07c903d103dbd0af81333078b223da41dc337c90b0894e05071216c8fc207b4074383aec0f6c0f2e243e01e119104320445f70dd5d9cec15e4680686d2243ea2fb99cecdb85b58521810af23403540381b480de2334e438c2369c90e236df6d610bee0db6213411ace86b5435b29f400cea0678033c81e390d3c06a1036481a201b1e0d3b71eb323b581c0c0d0621ac2ee36d907ad09e3910487a3d215954aa3d1e8fc207b403db11c3117f51fb20a7807a463f087b18557c84c981a3c449d6bba1b85c7b20ed0b9c0b9e077b83d5c0f8c483e07c7aa7618fc20bee23f887b4863f91fa08f401ed20b908c976417a2ed8176e0c3f0310018840c44074e076783bee3f24d882416cd159b13c10050b90c7fe429e029f814fe054003a083adc0ee4040d02ea013a48ffe07a463f0815f00f628afb164e0a4f46896b72919a72b0880da407164717237181bbc06f106cf01b40120c8de7072f01c288fa047dc02691200088008bee064b31f802684e2b9503c2abdd6bd1fac53b08bee23faa100108140eff63f08e86c773d1fc954aa47f11e8f3a1b8fdf339d43693ad084c791f941ede8cdf7a3f47e9057db58da3caa77082bf2a3c8773b1f863b651f863e341eb8174e065177330aaf8e9d04f512f512dc5503ab251dea4325d8fae8615032ca16b9df44121115dc8575422a0a1140922888f0ad30a5f0937a34390d108675033c01af00d6a131b186f050d07ff91e940ed4075003e483e3c0f8a84e902be025588f4c479642cf03de98f66126f23d0a42dd26ac781e1a1c86884344a19d40cf00cf6035301af019de06b5036415099498339d942eb85182cb4796a3d0229980a6a478a87ff3bc06b99479463cba13a40af8373e59c4b76e852f849bd25f04d320b482ae870a30bee8ec10fff03e103e1c0e9007620274815f08f0eaa8f439821b480da21a93706d477107ff91de871268b3f03dcb1dbd17dc131b5cc9a359d1adc852d72df042a1ae624c6d1ace86b5433a819e019fc068878cd0fff02cb476da200a5cd496e50fe21fbc3ffc0958073a075383b7c0ee40eee03bc23bd81df60eff4673c7528523016908eb033b9032526a4c0c742994527f0e5646cf01b383526d1520802991b527f095602870169015f6cf9e08008b8f47ff831fc19be05fc2393a12b0095a04ae04af0257c0e70073a03a903a9c1dbc0edf03b903bb80ef0877a077b03be81df605cc04ab013a40af817af1f9aa14a8885484ea076ba6bf1183e29660be1979a85c7b1c791876061e032701d341d9c04e902be4429a38da13a40af9105611ec470f238911c591d1d1c4e1ffe470c03a4013a5f7ec3ffc0f34470c1e6d0fff03b001d898d46895623822287c0e7c07580274815f1c714273c08028484637811ba108c004640232839b80eb2076603b4815f08d5e3fac42cc83afd15f60b6f02869262821c839bc1cfc074c074f815f08d5e0afb782746ba1f8d11b711d5e0f3a02be11b804ab2dac20b2c059e21fc8798829d46c282002241d8d88846102310231c0ec8057c1e0e8dac10b3c0ebe45c7a51d0186e9355035e235e90cea0cee06af01ab8505411af2ed3057c02cd1d7195173ed1835a21ad519dc067806cb8363c2364327e0b908c9745db02edc0c40062203a703b3c1e7e057c235721659149d1a990a1a10a903c526a4d1b3e86d0037f336b8286bad8829c014e9dccc3aec1d0e07b503af01dd00f480f6e079781d101e5c0956022b013a4886e44494299014d014dc0afb2346a16587838db3e81a0b6b042968293c0a5405060282816840b3c3fc249a0a1e3913ac3bf6232d0bb09186e842a233a21c591c5e8d9e036901b381b8d16c60908c65e472f2397d0e60873246cf01b400da406d5037081ba40db006fe039401b440dd045a322d0812450b8a85a98ba70c9749632199018cefc0e8ca0842a149821b481b9c0dd606ed038bc0e60073488e104016270a1b480da206d906e301bc41bf40dfe0382038dc1c9c072922d8918010b640b7605bd816e88c5808fe447781049097433a804cf213e56d14865a230f239790e648d9e036a81ba40dd11686090885c8446b823e878648491426201b95140c8d9e063f236d80e1205d28c0d0401447f211c011de04124413012e809f28c4623092319c67ae321e08008c9f43632363d0cea0678067f033bc102c88961376a221a2ea411b411f43c32422402a5866da4a8e0800848445c7a1721192e85c542d482d780b5c45d30248a1ba10daa0732032ca1990258c44fb064fa1b191b1e8675033c033f80d840cef035a818650c1c05d145eb018d017748c8744bb0311809f284661e19220ec102cc5bd4220811308b3022de093804760c75223f9107604c4045301198140c92a304a3218c818fc86ec433201b401cbe45bd431204afd190e987a0d950400464fb10180d8c86c8440b219d419ec0441034501a24092c9f66090887164717236780da006e506eb81ba88b4245a30248a11d8128c88a631d5040145af459c8200a121116ec0b7b0248a235c126e888e0c3988fe824222e3d0b908c97628121b191b1c8d8f4364219d419dc0678067b01a280d7806c2034681a6819de06b50344912688ae88b7605bd816e8092286594372a36781ccc12a105dd22f580ba2860e0c330484464ba17150b5205ae032cb159c0922849c023b09f6511fc8466092d04004200a241d171e85c8464ba1b951b3c0db6030ca18380ba284e24270a2f580c6805ee04bf025ec134e0bba4643a205912ec0c46041301050082c099e43e7213e508900412424b02f1c11f40f9753eca1f41140c87d6466783ebd0fa88fb647ff03ee90ffc07e047fd81f911ff40fcf47fb83f590ff40fda43fc01fd80fe807f207ef01fb00fd40fce07e39143d1fcc87f547f7a1fe51fec87fc07d3a24e80f9a8fbb47df01f891f6e07e643ec01fa10f988fd7421303f6d0fe21f46080287f007ef83f6c0fa28fd7021301fa00f9887e603ec21f880fbc3ede192ec4fa02e2a16b80cb28664096312d7860f861982422325d0b640b7602dd019650cb40c9f4633819991b2c8d974366a19d419dc0cf6035e01b081a1e0d1e030ca321d89340c17062312618242237381bac0dda071781cc00e684470422c822d8897244ba432d016b8193e85c54633816c816ec06664248a36591b2e86cc4366a19d419dc0679067b019f01a5c06ad0358019d81a1e0d37068f1124d2045126a88c4325e090886c646c72363d0d9086750677019e019ec067c0345034b80d5a06b0034681a6819de06892249a1b391b3c06e1224d012450938047605bb09f6511fc85c542333bdc824902d7811ae27d942e2a23f90b64b2760800840142422325d1ffe447a0248a124816bc08d7049ba22380b8a841242dd020ec0cb28816432d01050082a041605ab026d933b02c3e08008401423b02dd8128c88a60209220980860883f09c54469436321b210cea0cf6067f01a2622cc1211192ec45e0248a2dd80b8a85ae032ca1990193e8c1f7da10c9745af0235c0b8abe6b219f048462280124509240b5e046b824dd4fb2887f2739049c023b02dd84fb2894644430112445bc121115f6443b4503814180a0a3eac43c7214687da286d206e7037581c0d106e7f86859602868f0714ec414e00a741006439821b480da2442d1fe1a16583526db460a0a1a931ef7078e8bd7bf4e92ad8321d0d848d874baba19d40cf0085e6eab441d5fa721658782aa762882cbc1d7e9d44195a7a0a778242214686a16a4e2882275c6171e8b9e1c2a87b482ce2a5382cb37efa20022fb855b08d675cb78d6e9503a42dddea41c719cd42bee187c2bfe1b5c19d119de8675033c01af19c6c15f21fdcd179f7cc37381c0c07301c92b3979a2f042ddae5c5cbc61bcf0b54cb42cb83dcc3ffc870007c5428490f9587dc8539879704ea672d43eb02a909489b82415484a4404781b872cf0c75b81b3a1ffe07b961d810f310a720fff18cb813a81e1cc3d4436721b511b3c06d5038281c7067870c621ffe310143690373855080f1f428a82cbda92d0f21549886d206e7392598cb81209120cc3b346cf0377c0e0a43bd438e21b540da90ede0b90b3c302b022afd133e8548678904014477811d84058104a0e34410b59e1b88687ff82fb836d88d67435aa1ad9632e0675033c019e40d3c06a1036101b240d100d8f069d90e441e3ec395190821b481b9c392502412241911af0c9e0a7204824483223be10043ffc871884ea0787249bdc7acc8410da40dce1c928313c165e0645428a818d4365e04f042330906a1ba0aa3c0a1c372121b68301c66ca8c9653efa1c691b3c070570d30e5e4398236780da407050368838dd9ae439596e241cb6862a848442480287c1e7607a0048b8255886868c7f0673828786e422a9c5b8a01b4809048906471782e3916ae040161898cb250e0a87064707a1c211b3c06d006d381b540e340dbf03968379866ca8c965c46a20d9574c3d1919be41df4db622fb81ace86b5435b21434632e0675033c019e4120c8482434f01a840d92068806c7834ec864e84ea03c1249bc86508505837338f58373040142e42e21882168560455fa3678151e084f06ef86f8d133e84d042fab3a2830c3baf82b021525877c337e0fc50c490a72c7c2180e3d1a86202f2d63c3053a63e105c8464ba3ffc0c0a0608030481828195e0658074b01d901dec0f3a07ab03e38174c05d603290329c1f0c89cf04ab42ed859b86db11ace8d6e433a833d80d08067a08c6011f108d0d0964f9835ba845e050d1ba890add85cc8ce719c7c2b183e4214140f22901c4369037381bb40e162161012090dc286e246e3a36780da00da70367037ec0e1c0e26072781bf00e4c0e0f02c10317c85863bbe5d880e1a56d300a67027ca31f8132c281a0a6ceefa08028484423b023bc0922bc3205af0241915ac86e1444710b0a12090ac40f90c29e466f8aeb6131c100519ce3bbe514781b481b8c048244832c5e142f486d00372a1c301b3c31790384810490a9204190ad5040143e42337c84c686e14371237191b3c06d0036901b941bdc0dfb070b81c381c4c0e4f037e01c280e4c0582062f909a884fa04124200aeef9154e0a6705772a8a0084a0c7e140d04014242215241576856a420c8223808340491424e0eef90aa40a67029b014e866521bec427c851143c8c10050908b1790209215240ad4888e846704014241224196266046607bb2cca467049af706c3233b81a7c0d4703571093c0824b179423a81c310da0c5e20802854902368106411ac079142b52313c0e12870a46cf01b400dca0e2e6e73048443672367d0da28d9e036801b480dc20709038603738090489066118012450940093e15df31740909040145f7107fc0f90aae646b3a1ad90cea0679028681a781a764205210682afd70d286ce46cf01b841bbe071602412241962be884f0233014e809a08967027d011d8365e3c320c0d079183832383d0da00da706e381209120c847662f1050503c8a40710da40dce75d5047678650ce7050f0ac11576041f917f12d129ddf8e0e82422325d83d885a605a701d841dde0f4f178e02e1d14ec2e1a821a1c5a83cc853c03ae03b980f2a40c183c141df425603a9c1dbe07721df5902f98f0d0765143e0e7b03ac81dc00f290692080285c860e9229f814fe0eba03cb40bba0d4a281c0a0a41cd021c41c98200a12110820048d78030401424221721837484b104b301dc40edc89561880281900da40dfe1a868cc58248cf0050802878c58cb8255863c089064477811b4082486ce436a236780daa0705038e0cf0d877d06890e9a076803bf01e80817ebbea54d10484464bb04250a240a26051381cf80eb0075a03b883cec122e0ca6032a02558139e043818cb8c7810a1a090660929042d1b3c0dbe06fb81c040e120716039081c9482fe8a8f0826214e9ba4d05d516de0b8742e3214e8549886d203868154882922aee0802879945978ce0981d406c246c32361d24de06750677019e00d3806c606cb034f80d9406a220a002e1d0b8c853a152621b480e1a4149055da50680ac08aa719e1a38d90e3886d0036a81bf80e5006d4063f0104966d6046d03c12e3d43c6415240a9005661877a237d18be383903000ce884f7416c8824e0a7742df104cd0a9205481877a237d18be060004f7223bd9d141005185c0abb42b0215c06d140c0602b4215a5184c8419106a88df8275104383c141c151c1c8d9e036901b380e340e2f19e18e2190a7404ea02e32aa6c0f0485b21b5f01e65665233824361219d40d8c0d9608d9be3f86cf01b3952541b380e34a9ea139e4103439c81d5012ac3342817140cf2070a11800eca408044ab8275c622086d20707038dc678605c842b022afd0a900bba42fa81424133e86f14369036ec21fa8acf117f0b8f468721a210cea0678036101ad4191e8626680940bf4200220380e9440be18802c3990da40e0e070f01c480e280e37154181608817425de2025bfe9a066239b877d4ff9e818a87652040a29d865b086d20368b690a0612118010df020277d5020612ac285c50293bf4429cb1e4859bbf6c86cf070984ab360182e42154994acdac18166b110436903839a8ec1005090885c8464baa170620086d2070f01c480e280e4e2041212c00964040c02ea8cc5881064085454782d5c6c0285520583049250b14846c046f018c109228ce603310198016ec334e5546238b90da00db7037b01c2808909b63426e215c80a6500d60b043361665304796653281477e92a8677e9040142422104008220464023281230091a0e6e075381da480a28596059b825580a1b01be0af2c44280b204804370a37191b8e8d9e03690369c0e340e5e071781bc81c1e1006021c0cf0c80ba857935cb05c8588982bfc74ec1d5a14dc048046e321b4809d407565888215e5889ccdf87fd4050d04ab0ff850a74ffee0a7300ae1ffe053c03a103ad80eb80ee603ca83d380f508f5603d70255880760f4742cd3fc48557900bd0b2c4036429c3fcb8916b4408242217110e2c8d9e03728375da2acffa50a740b47152db46582002241d802a880f021d021d810ee373e42be03a1d7fce8b3a03a2ace090d848d86433a833b81a5e04ea073bacdb8da24241d80003fac1b582ff0967049af703612361d24de0675033c0fff41b2c06a209a0afe7918ce052102982fff033341001171e84ac7f570b476d610b6723d3040142422119008ca0e6e075381d707f58075e45a3812010dc28dc646cf01b481cbc0e2f7f5f094e7ed708f67fc30aff689d073903a08dcf90af23110542e31029feca12b00e72075407730feb06d608b470ee93fd0473701d046e7c857902be03a1d168e2a6865793fc3429e01d707f888b477f8f2963480321cc123a8a0520a1a043814b1beae89e3a7b38284bfc085a3816783d9410050908bfa54232011941d4e3fac03af22d1c090086e146e3236780da40e5e0717840180afc6b96089408e76a45057c6a7504ad02570257812be077202e63f3584d30fd387ed436b059bf0fe5c168e059e03d929e28670486c2433a81b1896bc10050908866405a381e900b3c07b259c121b090d888675033c8359c0d283f6d1f562299c0a6c100642e0839791cbe87304399236780da006d2036a81ba40dfc07280368837d87da206e8027684aa52a1e08ef047d0124532bc104a27ceefc666fc118c6d1f040045c7a3ffc095804ad02570257812be073803a901dc81ddc0778477b017307eb03b9e0da22a4a6d890b471f9aa281c0a0a076d421c0fab9666e8a670338bf2c820022e3d1ffe0aaf1f7c219900c983f244256012b4095c095e04af81ce00ea40772077701de11dec05cc02be0a5981dae88f61f9a01434d724281c0a0a076d45230fcb035262a304cc69a8d864ba1b390da28d9e036901c040e60100631653f2242be27b387ff8fc780e9007627dfb3eff1f8d0fc651d6efbf60af8dcfa192e857c1c4d0d1787df48ea603b00dac10b3c0ebe58bd2319c140e0a4f028283ab97da286d2057d838bc0e601006032ca16b80b8a85b245070e9603b2015f07134345e0937842ddc4dcfbc90ec80ef607ab0fb5d0af8face7dde93c71f583eb29f760327d0af86bfe183e05181f732fb8d0ec00eee7daf0fff03b101de1f6bc1001171ebedd4256825780af86bf2120ebed744878dac10b3c3ecd1d7d057c1b9f0b2500c38b89a0e38345f94983dee871781cc0258c18660af8373e1f580fac87134345e1f598f0a00c3886bc46bd235ed0cea0cee033c01b180d5c0d87064fafae045525d420800890742308231c0c485da6183e971a08009b75171f06a6495c0d4e821c02d1d4ec43aec1d0e0f471ec0a26ec7ca4842a0d49a10c40d9c86d146cf01b485d6486e906fb81c581ccc0dce0398015e46896859602cf023ec08fc07b25f3584b180c328907424222e3d182e0c1f03070327d0d8c8d8f4364219d40cf00cf6067f01b080d6a068919c12174524de050505eb018d00f1cb3a20643a31187bc084f94292028d80922929f424e01124d77c1211192e86640633814840cb285ae02e2a16c816ec06664248a36591b2e8492051d04a690cea0cee043f833f8362a8d0f029684e713ecc241d53b0859602cf01ec97c7c33824d7b81b090cea06c606cb0f8fd18ce0521033322d9c09148a2f45db281b193f052d0527814a80a08050503c72f7250af23dee4369037381c5e07301f14218980c1c061946bda4b190cf00c6706c38c879f10818650d7892c6433a819900c98f77208008907424222e3d182e0c1f1efa8327d0d8c8d8e46c7a1b210cea0cee033c033d819fc068a036101a6819de06b50344817450c680c8746230f7810b74052402e2a16a416bc0491424e011d80914929f444301124092c88b7427121050d964199018ce3ddc5ef0219d4188c06c2190f05c84368837180de20dfe071b84a0d7ba2b6c54477813100be0116b48f708fe864ba1cc00cb28a37452d0b8f464ba359c45ea85d142d902f587ba286d2071781cc0dbb417210da206f1071b84a0d6d8a8bba4262101f8483a2e3d185c389a061bac0e026aa1474035e235e90cea0cee068301a440d320d5e0363034580d200d2f1ecd2307c0c1c0c9f5139017450cc822834643a2f5815f605b205b3812295d648886045d211245b12889602d48161008e805c542c821c59152ec0165d6484004483af63044e40c8743120327d45ea8b67024522218136c841512df040045c7a17240c4c0c8746338327d4500844c0271220fc260c1e117ad6389a1ebc0a7610b2c059e13052f5398bd410a8352686d1457d81b4824de33f419e0a18710b2c0c1f03070f48d155415e4171ebd4014ec216580b3c07b25ea70ce094f1406c2433a8359c0d8c061943070174517ac04c21ea921b481b9c0e2f039801cd1e96c17210de2339d480fa97a82e4214147a46878e436901308250686d903788ce75099888ef02f209248d9ac6a4d0d9c86d159e0a36780da4059602cf01c581ccc0dce039801ec97a46338253c501b090cea06c6064baa06c0c328c9f430701990670e3374432ca28ecb4f414140f1c8a4602613bdb824222fb80bf80bef02fd0f1950b2c0b4702cf0aab41d760e8703db01ed01e5c07b244e786db11ace86b4435aa1ad91adc86750677019e00cf20cf6067f01a281a3e0d2e034f01a840d7806c2036481a340d24069a06cb81a200d2c0d8f069d819e8793085790617849bc798c3cd203c221344675e84da427701414189e087f0443019154fb284fa0523013080c64049c0d9786c3d09e086d20233037381bac0e2f0398338c864baf2f9526086d2071781cc0252c0c9f43320319c0a4233710ccd052a052701460145e2ab7464fa9f650c80924e120ebca9064fa319c0a4206664298216c816ce0505024522218136c896704b7a134108d206f1424b21b480b52f2660c48065e42d4816a84fb285200226014c109c4850404bd8d184133e849e4378a16c9516c38bc2e2cf19c120e8484422b049bc78f807845d1fa4f5173900afb0321030d9183e33ad464fa13580ccc8b67045d216c80914ad894249016a437c804914d8e85c599cea1b481b9c0e2f039802bec186c8484464ba307c193e86640633819650b5c05c542d902dd80ccc8491424929378215049bdba9cf1893526b7570da33c5e42bc8926c5598f16a6896b6b2036901bc5c8b4f10809d23c430db62359d0d6a8675033c019f019fc06881e260f12d552c3cba787a100274360ebb03c2249bc74648505057db55a8937bb899d0d87b484dd8ce750da4344b42bf3c3a8403010100860437a1d760e8703da03cb8139e389a057f049bdd67410050908846d046b91d79e1521b480e603be7783d06d1783d385627850d674e3986b5879d8a89d09d204ea099987828200a121108c8241a3526de9a0b343aee352686d14d8c81b480e6010061adda5ff83a101d71574410050908887b021f039f81d2e074442be04fb80e7884ea19ca237b91bde8d9e036801c581cbec43a12ac043802e42c4410da40e0e071b8cf0c157e856045533a75857b86c2ddc4cdb35b5841b4865b0d00e08008b8f480f21321096a04b44fdf2a86453b0a98596c418482b441b390da88d9e036aa9fe835e235f90cea0cf6033a034380d04426a0b52125a192e86f4037c038180e6004d21b670a7795bc045e82e422e190e2c8e2e4717a36780da006d2070b81c680e14072c082f832590c94915705dd24310179e15a277784c6e0da4048446e73b9b86b3a1ad51adc8675033c033d819fc0688033d2b5f996c3100857f87b5833aba3699fa0c3682948295c0a5c12dc49cc8363d0d908678067b033bc0d12118c56bf04844673819251cac872c46cf01b480dca0e2f196c1078847b02698139e3b9203e52eb6d0af2eb6618fe0cdf022b0ed7c75b0b89a0557849bc15feedc60c2004441dbd8ee1117f4d5667466867506b381b1836d8130d1d32ae6747390e1ce0800852a1d19a19d40ce80d670db60cfd54b90841e6ac9311303c52263c76c2850503c92cdad20388dfb437f21b481b3c06d006e701b841b3eaa1263bc8bee759d057902be03db976a807bc5dac21415d944ec24765085150627bb4c9890a154816de0e2750c921b4008f00d9f6e1d058c05978ece567049af706fda1b091b0c8d9e033a833b80dc2069c0363034f8120cb33f023306cbc2784cca467049af70361236191b0e926f033a833b80cf0069c0363034f80d9406a21c7a8cdac3c541e49764a97ee1b9d0484480e21b481bb43b1f46cf3ae48367037ec550886e246e3a1b401b4e06fc07078e1a5762009ef427c214c4132c1402090888d70236812456de20b7605239bf2861702fb855b08c2f19082359d0d6a86b64369019d40cf0067906e701bd00df00e16071781c881a5c069e035081b240d10069606c7834ec09a40c2609378eb8c0f24bae546cf01b385508abad65930484437092cc828a8e3d40a60878a4268828ec7514136a26e42afe19ce37290c93057e1c0f8f6e8200a172114fc0a7f07a781eb06c001e920afcd12e10fe22ea134c3a6c4db62e2681ace8675067f02bec757c078443da83d980f48074407b70c4459cec10050b90bab5453f029fc1d0c0f4f03d603d7db0041211192ebaad5d55a1698169c05a80747b84b839e01e298d7c1721192eba7445338339874fc3a99430401824182c32104369037380df00e1607178ea282f5c13920b908c2e1d0d22e9c642086d206e701bd00df00e16071781c8809a40c261c57a241d0908887f0443012290938049145af02e1d15ac8ae6057384e482e421d301d3e3110436901bc41c1c0e3712aea92882a40bba9d3721d301d3e3110436901bc4aae4121115fec85274b6ba68174d01ec5825c184008882c290200222e908bc841e1688a10547328069502688e6f1ae6c325d0f0887b507b301e900e880f6e07b7ace7519ce06d214fd891a4493406f403980c78168a804d2032523259748406594331013f853bc325d0a4c0ccf624109bb09990e8c474643a2146738e8d50cea3a2943083a33868701b19cfc41af061b4e8b4db641690168e2abf47b7a359d0d6ab034181c3a14974d03d9873aa39fc1ae701ed40e88379d1edf0f6f43e401f280ea207b103e0815f85554d13a0800841e1688a20980afcb30a0cea067803508363c7390399d0a6139f843632363d0cea0678067f01af019de06b51bbe0a91873aa39fc1cfea3d990f8285a55d3539d773470c97432b01f2973a43dba0b908c975cf422ed8187e0620032a819581d3e07ca4324216906e52b9e902bf0f6e8557b8108483ae720737204845cce814c10d428d46433a819e40ce806be1bbe0a91873aa39d1448f81d4573a41d121e9e07b143d2216916bb41211192eb9bb42d302d380b500f6643e0a1695c25c241d149c0520029081229193e8886060f8b0a4117489be026d248fc61b4241d735c8cfe434124e650cea0cf6051781a641afc048a42260af50270ce6740a6086a146a3219d40cf2067406b381af86ef82a4615732e67d0b482d760f6b2ae642d2379d8483a1460145e048a4226022e909a809ae0da2247f861b43ffc1f0c07c403a481ea41ef6392242cb0e6110d6a867803440363c24de12dc73072b0d55790fff1cbfa13a872683c3a1ffe393607872ce750da40dce037a01be0724a396b03e2aac350b4a0d6746b723d9d0cea0cf6067f019e9c1543ffc0bf81b6c45f783d9d1ace86b4435aa2cf80cea0cee033c01ee519fc06a1035e019f80d1a06a506af8365c0d100d8f0aae21bc91b4e0dc704d301348728005305c9f2e2b40a3008fe464fa11c018ce0b671a91216450894044d0aa12dda5c5829378483a41f10a320494064faa4f118ce0b660ccd0fff04dd8df6c1ece85a503e2aaafd6068303806b3a1ad50cea0678069701a840d780d8f7207048444a7812a4248c1211722a853904a7812a4092286e546e7236780da40ddf0368838ddb62c3ffc712607c5466f86db11ace86b5433a819e019fc0d2e035081af00d100d8f09378e3b01e1cb8fc083e2148008980530445d226b861b42218145e08ba4298226f80a4227f3193f05150298214840a3c0c9f4d978307c0c4a11d309e109bb02750e38c120c86e146e3a36781b4e06ce68a1046671c3059a6a7509a61c4d049bc1ffe38a645f706db11ace86b5435b235b90cea0678033c833d819fc0d2e034f01a840d2c0d8f069d819e809a2339d4369037380de806f802690e2b40a60b8b5078fae2e9110c107c549b828f88ed410011174845e44d7a1079377c121111ae0491424e041f1110c08ba4224b394824223ffc0a2a0a2f078fa41f111ae9e9668bc0fff1c4da42dc1eceb6ec46cf0377c713833c32ab92522662533f4186f0d0e4344219d40cf006bc035a86db061bc3ffc143c386807b3ae1c8180ee202080285c8446fa104909ea062c19cf099e8200a1c2161fe86d5041b0379826842be85538b72103690cb250e6007054707a36781b4e071a03968ce659b2cd6602984aa3d1cbc87304399236780da406d5037081ba1542c2be9964cdf6d706a38625547a1cc10da4e0da1ffe04ea11de0926852a20482448327eb80f728b2e0b9785cd4840c14a49a643e3d4aae0cdf02fe248c82422325d705285a605a7016a008028afb05c3a1c591c5c8e2f46cf01b400da406ce070b81c281b8c048244832e0e4082484193727040142120213c2bb413a99a5c4c6d1ace86b546b7219d40cf00cf6067f01a200cf4126f085bb7539c1122fb809d40afb1b590c4410da4ce726d60b6d1027529d8864ba3ffc1874065603e301f11702607ca466f817f06e80059a3b510ce70de822bedb94ce02918740ecf03d701f1826661e2a08008b8f47ff8dfd514f40a7b07a701ea10f5407ad1bfda2fb80bf807b04673b79d9bfba339c6f4c24a3388307b042cd1c419bedadf786fdab7e943b001da90bf8059a6d610f1643c3017f04b4adac2171e93031bf1217340c0c0f8f42fe133789eaa3dfc0f92b7dd6ea90ce76fad36d11bd8a55b87ff81f081f0e076209998f0e82002241d1ffe37b1423081188118e076003b123b1c1d9c04050243024386f8a29295bd324a185f704c6d6f060d67435a21ad50cea0cee033c01ab40d6006bc06ab8357c1acc06a906c784b70548c37856f0137a407ff8deac6f5007c207c3a41883df03dfc21461e1a6d60a4b05bc1a948882fc3ffc17dc379e03e103e1c26643c3a6f280afb18882cf74274e3729140381b481b8c0dde6b710484464ba1698169c05a802e222bec0e2c8e2f46cf01b481c2e072c1579a455c32542e3d181c15864b18252214bba9a5875f21d556ef4854c3c2d10b70937ab5f82002241d1ffe046102310231c090c090e075f29284505c855826c304004483a203c0874087603a503a580e9a0750498da339c1ace86b4433a833b819fc069a045d214a06eb084ea0db48e7794cb21b4815f6d12e0ce8db4e0bf8dac208bcab57117705c8464ba18200c1406580db1a1c255474385a0870319718f02241908dc30ff02b027bf161cecf0e212210b76bfd074a03a6a9fa84f7079286cf01b38f7fc241d09088b8f4248adbc5093804a0041301229170e851602d4813c9161e8ac602f00a8e824221cb10e5c9bce436901b541c5e06e4373505c8436721b513f368d9e036a81c140e3827e502b022afd0a900be7177506e146e3a36781b4e071a0707b35c8200a10490a920abb4382a383d1b3c0da703728371d2e4c12096e008dc74547b6ed82e4212090dc28dc746cf0369c0d9c070e07130383c65568582055da1651178e6bf608028484436701b9542148f4455dc1b380dca071a19e18ce590de48da706e381209120c9fae662505791b68815f0680686d214038a1701b8c0dde037881cb00a1a36cf1adc0f6f8344049bda42c339c6d7e97fe3dfa503a67b662c60afc359242868dac8555433bc1b5f02cbd9954a5f826841bc41c6e1afa59e1a97e82248429829c297082e422dbc0b8c87164717a36780da4070e071301c681c1c05826a6506d1551735579b23a19b40a70053a08032339c1cbc87304399236780da406d503708377c0e0a06d1071b81ba06d12857902be0da4c67d8130742f5040142a90a8a108f422e71577351d0d49a10e03ba4a9283da4100166b608165a12b413862f84f99b3085c885c7ad9e11876061e032703b380efc0f5e03e4a321d0d8486750687013a424de347e4215217a82002241d6cd4846102310231c09100ea6075b83b1c080a0486048706a4d494cd989193c0ef707ab813a46aa207b4540a217a84e7b66085e30c5f9b2b21dc00f2807a24d49824194b182a841acf011993ba4d72d0854364d1b270d93d260e0aff54f5077442f5345e216f040142e4229f814fe36000ec587a4822b023d869c635391b0c0d7fd1d4c0770077b813a46c3e842a1b132a884212213e702868d1580800890749d901e0119be3627427501db122cc10c903080111024de35d50c391bd36897362103ba2d1745d343113634f1168057db1a79af002bec6c120774574d0c44c0870c69e080285c8453f029fc1d6e079407ab813a415f631004369038386c0636091b0087a49ae404ce868bc1b0b0937870d1adec10a83b16cfb208700aff61970afb6b8335f2099d0a82067de08bb444b8113435fc0400433a033ec1a1cd78608008a5f096e2424467de06c646c721b210cea0cee067b033f80cfc0689045da225c089a342b102d10911aeb2297c25b886c64364219d419ec0cfe0344aa369504345c845d235e9083c044c06770b4456b1e122a5aecc12e0c2013666b90133a0d85849bd88a4297c25b886c646c7a19d40cf00cef6b7f04e9142eb5ba867f01a980ab8b488156f33dd3527050d1aabb5b79abd89069acaa3abc0f380ac614038c4010da40dc606ef01bc41c1c072c04832120908cc35a51ad22337dacfcd679acfcd6801e5ca9c3195387a29ace0d5ec3d14141420383c5e45849590046b89e883cc435190cf206be186f35581ac8a1ed1158cca466aea0ac66b1704150517a36593e5214c4d83ca01c620086d206e3037780de2072c04832c9646af6357f466f8f6f992c8d5ec1ede94746405105f064b2192969e6aaf34316356682e42d589500e3100482f81b48274e2af346e3037780e5805d204832192969e6863814b6aa84840b2105514acd0f81ede850503c72d0b480e443f50b8cb400090933930f1d303968b935516a9d048443672503524388d9e0250258885c7a18181d8e75ba080089075aa42118408c408c768c9353d54038c4010da40dc606ef01bc40e5809065a79aa4f55424a7616a7404ea22f30cdf37ff05791a01a1b480da20dc60707038dda97cc485655685f03e13057c1a360d4ad1d4cd47e6a4eb51f475b8a05075dccfb068dad47e4f54a2ed42901445829102d9c24f4b1283d2414346a3687a4421c33ec82422d3a11dee0774598b0d43956580780421c01414120c84824965076e9596350a823b0291c4ffc223da73c1e0119be043802422241909048466027d011d824bc0491503201db969c88c4f0361236190cea0cee034e034f809d85d9211ae4092080285c854a3a275820be2af34325217480be8099e441b097a8d49b4e585af0147049bca4f5542c9ea999642e3d1876061e061f019381d9c077e07af02e5c0c9a04e91a64a281c0a5a052e1a67a15e40af807b6552db0449a640d1f8190e07c95a63acee4d49cd3090854293d057d8c4010da40dc6550b050d1a380d20d696e926f468721a210cea06780353033bda4941001692a8674433b219d419dc0cfe035301b080d4a0d5f06b3011791176855c455ba1918105e084603e4ad285089a4f1a120e8fff02a8a2bec6200b3dd140381b483526105f14d0224ec5b74d2150cf00d4e02ae22add08008545040b22a781eee8afb19c786a4cf7ec100108bcb4411177068003442b5f83db210e068f4347b432321b091b0e867567ef29260f930a5f02940295824dea2ed0687219180cea07c9552b2d7682bc815f068801eda54f43aee0ee00794153d0f2e83d881e001edeaa4a63e10aff63c30405024302439494c1001108e13063ac6480e35fc19d215fe1dd221223457433a833f83616a8da1a1ccfd60afc1dd2128c12461cac872d46cf0369c0e3406f2672d344b436901b45a21438181c5e10fd42e321211192eaa3d48932335cd094a929526420bd50bca01c6786abd2680686d20707038dc686ca86b59e1815282b0410050da206f10707038dc53a6041259e18cd8c4cf41b49a01ca634248c241d091484400834222dd15ec114208008d67435aa35b966a88675033c033d819fc06840344019e811eeb416102d2a705d8d090742388cff024542e3d681c868648d6833d99b64241d171e847c447ba233c08e2048a4687219d423d611a10ba3048446e7038bd4d4ca91516eca4b61c6e072c20d704004483a2498119c123b116f067803402b08899d2a36835e235f90cea0cf603412b08857b0113822cc22ee080285c8453f029fc15761e92620086d2071b81cb020be064a464b2a95d9a74158167982afe0da893b026f50615138f13a7099b1166276b04ea6729066648ac8d9682b022afd67a0841c02f4aa718200acf28099c84280825040159e105c882e42cf0c0ac08abf4267215280bea2eea45561722154c9fca0da286d2151ea44990a4c6872507086d20368a92f836721b450da88d9e036901b541cac0730038e0417d9cd41361668a25be149e050402830138124b61306080284c40209211b409ec89fa11fd040142e4225d80974c3a2098c2eea0da206f1071bb396832529f7c64b4369c398caa3c53bc267d54581342148c4b62622a4072143c12020900b1111b8d2cef09091bd00f950d8f25af049145af0cda049bc16903a8416903b541211192e85ba05bb0cd7c32cc323d191ca7e4431227a699bd02e3d0cf491cc26b10b8f433a219d40d840c8f42ef11bb864ba327d66e08bd60b646dda0b64066436ed05184fe711b40b8b06c5230104c20523050082628bba824222d78125e4a6a180e050e0c950428157f071a17750b6f02a90b26832d0124509246d824fcaa9de08d011fd19aa02e3d191e862608fb85d186b3a1ad50cea0678034201a208fac1211171c9aec59d306d10378838dc375a905f1516099f820021369105c1362080285c84258926b8483a145445da8a3e051f81229193e85aa25a3050c14e1240191cbc873246cf01b540dc206e8550906c608afa2f583bb01e9863c28af21ffe25ff459781dd80f4c0ebf03a301ee51eec07b803de01e6412ac331a140a31e18368a1b480e60100654e106e84d7621b540e64401a1ffe29fa197eacc2d4bfe8b2f02bf07b987ff8c8090d8486c4433a819e40ce80d4f1980a2bec3b142bec1ffe0afa13d60f6787ff8cbe862f41ee665eeb2da421c25ff997a0cbcd62f43afe62f41d1a65c4947419038c8094f2625ff4597816680eec07a607bb01ee00f78079904ab0c44d13aecaf265c0b17a0f4d32de58bd0776996cacb69165e04ea0f0b1bf36405095665a30484464ba37381c5e107442d302d385c34cb290eb00799459786c2c2b20319f1e5f317b658b040142b022afd0a927bfe657a876003dc22cbc54a4959015150ca447b34cac995dc143588fcc4010da40dc6195b014354ec414e0200c8732436aa17b83b203dd9165e2a524ac801ed55454ca46080285c842b02a06055fcca5c65488a1f6523329f18898ca450f0484ea653b329144eb81211192e85120513014342232a92e65228a1f640d0abb42a402ee90be0c486139e3281429c814e814dc04ea04eb8bcb460888788474b01d901dec0f3a07ab03e3992641721192eb1f0430483058195e0e9603b203bd81e740f5607c70c965140e095602422c85d18fe0a0e028281e45203886d206dd837380df03263188981e21148c677e08028484531da22f9088c04450248a11d808a2102309053245429c814e814dc04ea04eb8bcb460888788474b01d901dec0f560866045982192126f09daa46305d34c44e192eb1f04302832bc1d2c0764077b03d5812ac0509647110cc08b3043259044c8910cda0cdf052f84b710f90b21b43632363d180e0675033c0c8410d080cef03690aa801eec918c02cc27f0990c8c86d18fe0456188986c2c0f10926f18dfb1db83e426e4974d41211640c07c846738301c642086d206e7038bc83c410050da206f107070267d157e8560421422e788c6310d859bb2028d8584690166e31ff0647a18900c4c8aaa0d848d8758fa219d40cf004680467819d00d0013da08c608bb8361247f50cea067423190484464bac7910b4c0b4e18f38bcb5170e8538620b0a7605378c4145c34c78514de30be20e9318e0b9109560286848298e50c73c635e85c8464bac47909d4050d0304018240c140c160657812092044c5260b908c974310018840a1ac5fe0b908c9758e0218800c420622032b01e290a1a316962f931af42e42325d623c84ea028681824182c0caf18d721b391b3e8d9e036801c581bde312962bf0788623d05c8464bac4790c1006090305030598a4c1dc41dde077c077f01db16200850d02751bd398c821e780f42050d18cb8120908f2317a0f3306e146e3a36781b4e06ce038d0383d53d4c6250f80c5726200b0e6436901800180c493e0b908c9758ae218800c42062203c52143462d2317c02412c5e862e21ef262e407bc53c50c3794a98401824221b980e14049145af024b856b4c5b90dc28d9e07133121848327eb90dcc86d00713b12183672367d1b3c06d0037081c580dfc048258afa299cd81412110b8c84a0281b05c8464ba49bc623c8608030481828182c0caf03c42143409d4314946cfa1b401bde19df453381494a06c30dd1afc8cf603410c4c514ce312e4200a1b850dc48d9e0368037b80e1404e444e3a1124084a08ba4209221fc0a9215aa0904b128120d312b436903718090489065894312a955009e287bb4299ccefc100508f01fae420921b950a92041953750b6f4b9506f833bf2aaa53850484464ba1434608885a605a701e19170e84ea620b06d262011afe561109bb61bb0aff620906d2071781cc0200c6b96120e88bb4835022580914ab18083406db0917ca934717ca170620086d207072c7a839830c58200a17210e0a8e0f4384236781b4e06d5036701c681b8e0de6020921209109c22ab133f040142e422afd0ac08aa705530152052de104a25541b52552ca85c0803239790e608d9e036901c141c6ea9de134c040142e42bb0908542ed3167f0c31114fc0a7f074303ae80f2c0f4f03d603d7c15fe0956055da1c151c1c8d9e036903978200ca12a60968cdf181a0c0e024de0956617906e555530dce820021005120e8484582e0c10d103c087a043f02478123e074c074f82bfc61141355061ba35e919dc0d2f1850022e9088208860917a1229107e05205f8f04004483a2e3d0b90844c044b022b80914ad11451781054082809b653dda305c0c1c05a902e8aaa3121fa8bd602a427f582002241d36d88d67435a21ad51adc86750677019e019ec068a069701a840d340d9706c7819e860be844c044b022b80914ad1145178105408281f6744db2402c092c89be060b8327d0b520530456b219080e1486664368016c81c5c2e1e08008907578508ba8200a121108c804650246812380ecc0769047fa2bfc0a1a0dc648332500d0da405ae02df2a4583e081d441dac078003e403d180f94bb2e50b8bb1e19be2f95429c014e819cc0671181a0c0e060648bfa084893e7867f245990cea0d6736d90688575690c982bf01001120e8b8f46170bf6c5fbe2fe1045d211240898089602452b445145e0826020a8105060041355061ba1af11af4978e53dda19d419dc04de04df016a40d700d2f0920a402c0c1c124242e8a9e3117ac0c6605ef216c8152e0b87438b236781c2e0e465da9040145f706db11ace86b4435aa19d419dc06780345034b80d420d9706c781259201609af42d48327d137c05304321019990b640b87438b238bd1b3c06d203670383808248aa7157f040057e98907864ba1dc41dde0efe40d904004483a1721192e85da0304818285f8688ae0220822185a22848a441f814805f8e9b6c435a233b80d34138a186e86bc433a81a6427141001120e88ba422481130112c048a5688a28bc104c041517d5830dd0d788d7a4bc7219d419dc09be0697849052016060e17cca2f58db62359d0d6886b5433a833b80cf00d2e03508365c1b1e100b0fb3a327d137c0530432101999206685b2036901c34577c1721192eaf2b45f702fe836d88d67435a21ad51adc86750677019e019ec0cfe034501a840d1a069a0344019e85e5a057e17b90bd990bb406090305019605e92050d045d22258598488265a2305c845db8bd240a1a08ba444b0b6255a2285a9041302e39302a38be080285c857ae212c0096207711425214340da406f1133d04004483abd241174844c044b012295a228a2f020a012590b520b8e438b238bd1b3c06d2036701c69548c100108028907559481104110c2dae440b212290b64083b041f814800b8c89bf438b238bd09a80d9e0369014c10d9c0dc607070281c08248906441b856082422bc8c64bc4d54212210c908b304f9c186e86bc433aaf1682d302d381dde0f7e03e00171115fe07164717a36780da406ce038d2ec382002241d0d3206b80363042e91af48cee068b034bc5e08ab29022082218102c848a441f8148027141001120e8b8f42e42325d185c08ba422481130112c057e02452b44509240a2f0413010540828178e4805826d9092c84de04df0327d182e060e02d489e310cc8066502e8a2e390b640bd605ef21c591c5c8a9706cf01b401c2e0e4606db81c2808900ad64305018582bc418141d2e0765077b83cec1eae07be03e30255815fe285c02868aaa85094a80703690383953d4badd1f1e8cdf09a621af11afc8675067b034380d04126f56112eb203d881d441dac09565d532eac4253049bd2658868848c99b6c89daa4c6036d8459a5d4613b5498c0459936d80bee5d3704a60937a4cb10d108bee033c01ad436d807c155b10484464ba31fc19ce2c8a16bb2287c0a240a26039f039fc0eb4077103ca81e581e76079e03d001e8415fe0956050f0b60408700c0715908aa710f0486d2071782e390b8c85a902d90b8b45ca6844c044b0b98114be05280253049bd21728d0e4687a1a25104c06750677033d847fa86bc06cb81b200c640c36433311ce8483a4ed55870ab0e09e3233f919fe852a033a833b81a1c0d1616c1048a97238117119fc8682433a833d81a1c06c606bf049bc25b82c0956a30b8f4220822182658ae3b452f849bd1a1c867506bb01af05a6cb78a0800890749daab0e119fc8a4f033a82dbc0ce80d0e034601e65102c9b3c091504004483ab82919fc8cff4341219d419dc0cf6068701a300d8c0d96068b034bc1afc126f16c484b705c2c844104430b62d688c10015c222d11441f8b02497241001104c041511fea402c0c6410d8193f040045c7ab6a15bee8a560937a116008b40d0e433a834b81aec06bc16f1220fc0bd82d1142ff2105480441001120eadc9433a81a281a5c06bc16ec822e9088208861688a20f8107e2de2024521480093c868e433c834dc2714343d0d128cee067b01a680d90100c096e0b02464fc1001115c089616c4ab4451a1e868944130105419dc0cf611fea402c1b2e06c8031910da82002241d0ce80d0e034601b181b2c12dc16d7222b80898089616c4a12295a228d17451782098082a067911fea1a600c6409af44db226f80ccc490a08008907445d21104110c2d8b102d04004483a432424de2d99433a81a300d8c10ba46bd235ed19dc0678068b033e96c841001120e867c034501af021748d8e467701a345b1208ba4220822180860848a441f27e08483a22b80898089602452b445145e0469092d2cfe1648a14b40a5c29c1022f222ed5610ab57033a84d68d85417215adc8bb605db83a7c0ed20aff04ab2c4382bf01001171e85c8464bab2a50bb205da0302818200c12060a074b01d300ecc0f3a07ab03e38174c065204ab0287859e6842a1699a33f919fe86804341219d419dc0678067b019d01a1c06c60697835dc1afc13e7096e0301c55362b0355d80b4495a14083b15e6030dd0f10ad11566101054201612e442f6030d90c1c17fa08008b8f567f0301c55362b0355d80b4280f10acc216872b44910762d1142208105411748528052b049bd1a1c8d0f4344219d419dc0678069701a680d6a09b64271218380bd8174656fc10060800881649c5043088648424424de2bcc1175040142750b3580824898604cfa377d0de48d9e06d381b941b8eaa1227ce86744677a19e90cea0678067b01af01b1e0d6e096e13d282422b2fc59d0a814436721b451b3c06d2038b0373883c441d82e34b398180eac1259bc2cdf022f222ed10fe2b7c0603acc2852faa0885f70aa6c57602b934937a1a210cf00cef599d06ce4a06a36783786142f46ef8325909ea13420800840156610117108820816441d810490d9c940d46cf011d92c4410050892228f570d0cfe434021a090cea0678067b034381ace06c60350035f824de12dc161c230dd17dc135a021c0aa6c560684ee027d0a0f8200a1721592c8a7e053f83a181d740956142521b481c1c043815770470093d0e174386236780da00716072f9ae584ab0acb162cc33f9261a867524852c7b452f849bd0d108678035a84d68d85c1211192e85a605a703a3c0ec20eef07a783df80f800aff050f02e190e2cab251c5f095658f30e3754f52c6e1631210e40e72073e03a083a580e9c29fa552d82fb954b410050908841002088119008ca048d03b301da415fe0a1e09f204808200a121158ac881e040f824780e980e9f057f82878087029a35539040142e42b12514fc0a7f03cb01eb01ebe0aff142521b481c1c0c07157505c8464bab0e1176e0cae057f8287837a08e564396236780da406ce07178a050171c8b5e379d0484464bab0210cb40cde161321448144c077103cf02878183e2b2103c124ed50d048cf606bf0c36850f015f85836877c56590dee46f7a36780da0071603730397d4ddc1721192eaa3b430481828174c04381608a301c5760ac125818045e445da1124180eae2a0d048cf606bf0307c61b41721192eab5142ed018200c12060a060b01960174c0652057f828781f4c8fee15b5010e0180e0f96554d81f5556e42b93467f21a090cea0cf6033a034380d220695035401b181afc0561096e01f491fce07f003f701fb05606abb0061baaec857482bcc07cba3eb957a6ab1f4da22135461b4134457848f9f43ee21fa41f7e87e61f8d04004200a241d110c04410245220590938083b0a0684128200a12110fb287da07dba1f310fbc87e155cd220ec082486ce4a06a3678094207160b8d2b2915ceabac82a484d9d0ac0a3d11b8f2b8015cd01f840fbc0fb703ec83eb81f2e9b990224236d91b6e8d9e036801b893bec241d089811e9563f0788426884e6c1f3e87e903f2813087cf411791176887f02248ae290a922b7c02b024b395814100557002b0e424e0503408248aa7055fa2bb924e21c160802883b020928a3ca06c4d9d0a9206e24886056a86c7a1b210cf00cf6067781a25594c275837441bce064b2a88c5604863143690e4e95aea4b710d8c8d8f4364219d40cf00cf6067f033bc0d12045e559488bb94e0811791176ab5709ad0a6ad4dc41ad51adc8678067b01a200cf4aca609088b8f464baacc10a240a2603b882bfc143c0438154e2ac840da40782471784ed5263005c6467f21a090b640675067b01b181b2c0d7e096e0327d217485210333230d917ae4d6e5658057e140389f9557a42bfc143c0438276504004483a221808824f5a1b3c06d203670a05154e410e009d491aa276a8cfe4340a19d40cf206c606a3116082002241d0d6a8d6e433c033d80d10067a0245241a040b411049e343ffc0ef007a8098d816947b3c117911768886022093da954d8aa8c09088dce071782e390b8c8b5e0248a6f3809400c964241218c50dc486d00e4d2a86552d05c846e301bc41c6e072c0f87a120917748c9642f4027f84cf46a4d15f6a1721ffe2ad8425603b7c0ef08ef6077d83bfd0bf80ee7457f82d1c0870050d55810fff155f8ab3036d8131b03c001f201e8c07c543e503dbd0a1aab0a1ffe0ee603ca81ea11eac07ae03d8217f00a1a0f47457f810e05554aa5a1ffe2abc555687a887ff86db0263607c545a38f6f82fe06db10f648d67435aa19d40cf006c206c786b98322c1ec10bf8a9260a70053a0803239790e608d9e036901c15525c1b481c9c072c5521048446e7038bc50262e3a1c1ca03616ae0a8f05c721581259c38be15fe280714252a1700da40e0e54ef0631192d0c974339019c032cc2b5d551087094921900685c72435056bca171525414290bd414314b24172116ae0a8f055da50680aa40bba458302f182c541721549422ab0200a17210ac08abf42a401524507a2eea090886d1490e21b4816ec0dce1522a8110248c1211502886d1490e21b480b740b76548506d20368aa4a8d49a1b450da40afb50952814457f81b450da4a12a21a29f7e0d7849c20f6085fc53b105fc4f6717630c39057e15208a928548886d207070a74cd7d4a920200c2d1c7a3c2198086a104a0c2030da25ce325e1c5e1244547b0dce534d06d1490e21b480b74297b224d095609c8a82f86cf01b480dca0dc6545304004483a22ed08bc8442044393d694ec2407125da401a220217160802a97d0b91060d4f4705a153890b6f164d0484464ba1448144c29de0970051a449b0400427484244216e2a160e1a0a8250ab88ab745438211840b4297c25b886c64364219d419ec0cfe035301a2408bc8ab74443811088744a7f1361649be14be12dc43632363d0cea0678067f033bc216e22ee1cac071c53cd133a117705a4477904004483a3ffc101c080f0204010e408740876043b812241cdc0739039f01d041d1c0748474b01d38139ea79620bea69612ac29cf14f02297c4ddc4b7253ae29da42cb0a76c168e3a1e0b48781e0a1a218313b827a48275039dd538e29454b8d05c85435a30180bd21582085429cc099d10de896e21b190cea0cfe21bd27df0c95051813f9a307cceb4a5284834287941449dc13c8433f90d048675067b0359c1afc4f4a508c2e3a1b3c07090ad50b8f42e8a30dd080086bc46bda19d40cf00674069381321099284be269b060e025a912c82e3216e816ec297b0923064a54cd0c968369038bc0e606b961b8c072c02412192908e00632163f05c8464ba18e418ec9f6e0da21a9348ed0c975234829dd14740659472f2a53c3984a61c14ee8484464ba28e8126c4922192e87014703a36780daa0e5e038c8196516be2e3a4faa267e130c09874fa31a47192f0c2e037881c80969439590e5c8d9e036a81b380dca06e43fa5258c200d06d449550bba864ba37390dd086d2036a843e90e649ac2209c91fe5287294b120d0ce7080321ec11cbc87304399296301b3c06d2036a81b840da206e804832a52c08cc9df208486f4612fc205a0dca8dce46cf01b481bbe0e56528d2178090904844de5811b0248c1bc41c6e8ece209c91fe3689040045c7a12b812bc6c064778292c09050afb35d90400422f222e9083c1142204829de080089074294014880914843a043b08ba83689a9386e30383941e42d7c248c121108ec11543de509cf524b0bba42a4056082bf2828948d219b419ce100643b521cc14b1806d2075f27ce43e6a7cea5184291103b52a33d3e7286d2071781cc015f66b96171e8c7f14622a42c519a12dc52110b8f5481a14b826aa05d1461ba1af10ceaa3560a840484547987d994ee023bc066f04b71090486c6433a81ab40d601e9d4623041c494542e3d09d4075549aa8174517ac28d5433a81a780d5a06b0035e035fc209c10ae461ba18691b1c8cde02948295c19dc1e9d434d0357c0d72062a542006c99134e13821abc06b20f6d815b015f6282e3dfd0cdf140da2aa85c7a1b191b1e8675033c01a980d6a055a4f6d85d1875da15f9421c2e3d0b920bbb142b02bec0b90a85d142521b480da20dc60378838dc0e58286b05dd23aed515e8cdf50df288b14542151050da86ae4677035e861bca1c509d407554860018380c3886bc46bd235ed0cea0cee033c01aa01aac06ae06a70361c0ac2289103b5243e9188c0544161d0c8e48fa077393e6a055a42270551830682a180c3886bc46bd235ed0cea0cee033c01aa00d540d4e02ad21110120c848242b2a8be10b52056245c7215300e2c8ebe46cf01b94fd748ecc3c261daa0ed4905f3dd71f3913fc876a8200a17210da206f10707038dc1774941a430002afd0aac05f50209210704cf46a4d0da2921c4369037380e60284521fb057902be03aed0870284303b52337c509486d2070707ce45016a03e1b9c0e2f0398043f50b8c848453fe0c97821c28288248a11d420942e3d0bdc0bdb3d3505560825281404832120908d89e2609088c9746e7038bc0e6010fd42e3216b00b5a9fea5028a0a21ffe0590458f219945b7418d00a9c1642090893e409e88a035120c84824369037381c5e10fd42e321260094012460c980c1f0ba1861982aa015541774854a08252811080305c645af12458219010d0209418984fe8323e1c6e072c4fdb05c842a08506817748484464ba1c691c6e8d9e036901c581b9c0730087ea171916bc05ae087f049182c2a2c390b520c46222b12f51775115a24a30c1f09b50bba42a51eff88ca935e840b212f82e8c17214fca1f93464b22afd0ac08be705e78bba89b485c885c7a3239191e8634235f0520093d05c8464ba31dc0c740bba462b06598483a3cb81d760e870915040142e4213140988203f177505c8425d025d849222eea19ec067a231904844de7044990da406d106e30241937be27bd53dfa5e84ddd41211456a124614ee945136190907435e235e90cea0cee06870345895cc2f782e8c1001171e8a7a053d83c9c0f541c411e8f04e90e2417578647a323936e28625063391ff824e0491857da78f860f22aa8200a121111dc04780248a1b951b9c8d9e036901b840da2090642092119808da8b0a1d7ca5d70f9a8c8e82bf044990da40dc64efd0c3748ff22f5859797638200a121108dc1bcb020921245109e06e5455da36780b106d8635d885ea44ea121208008b8f453d014f80f4a878d462782cbd162c1e890f308cdf0597a2c28242224580924269b43370337819be0a570297029784d6c26dc537801da80f4407c907c783bfc0ea007b0064fa1b191b1e8675033c01a781a7406b5139c83dbd4e968dc64369038180afc229911540a778200a12110b9089064241223580930057e09c2843f5082486d20427838381c6e0abf455da152092342abc3ab8a5ff5291096304b9e2721053ba9ca41e4c88d70483237190da40e2f13798c9785c7a17214df88c4603148174517ac271d177504844497824d809329b96192e8a775387a1b891b8e86d006d38399c0de427100dab019650a4c46264dfc17220802848442e422419090488d6024c011e04acc0412436721b451b3c06d206ef87f8136ac85e205e704d0937d211993794325d120c8dc64369038bc33a80a77524a129b8278213e827642bed36ec12d840b44bdc3634241d193e8d8e4364233b819ec068d03449c02848321b891b8c86d0036901ba81c5e19d4126f229948fd0fff03e103e1c0e90076203bc03cd80f5007c5496e28ef511ac26bf07b3a9b2c489688ef49550401438d21c711b3c06d503708377c0da80482420922138180e267e1ffe24aa535da948935c4912d1ffe047803dca2cb8b9ac3ffc0af2269c03e2a15f04d5e3d9e18ae1966477a84014242223580930092f1234829dd4826871a438e236780daa06e1038281b500904841244279f1b914ca5e882422325d4c0885310497824d8146c051c051d01264120c86e14371237191b8e86e446cf01b400da40da7036a81b380e1c0e26038d039780e6a0dae037701c280e4c0e2f03790383c0e5c06594332098e5139e05c85337215e44ab8854902a41be693350999d1ffe26661e6d0fff07c3a2bfd14cc99950afc8a66080285c847ff81f080ec4077803d403c7d4ca69fa9431c02ee90c020c9645e7817a0157c883a3dff0b8f47ff81f150a0a26471178275c91b0e85c9033c08aa91af64ace4c7485bc02a909674080285c842c922c9918f4047805dd2964c2094160045fc3ffd2e9c3ffc4c4299d403e103e1c0ef00f3603d403c7d1ece89cf02be098984c2207c5431c819293f7885bc228f0fff1311816683e2c18e4160e98161ffe260b03e103e1c0ef00f3603d401ee51e3e8f6744e7815f0165c0fff130888ecc3e2c2e3d0a0a1d7242e486dcd183e8aaa0b7417120eea07b243cc03ddc1d7c781e37601722493ea55112e9097554bf225fc07bd216683d9497e8165c3dbe0b32503a0908a5ef424c024190dc28dc646cf01b481cbc0e064bc5057e115002e3914ee871646cf039792f0c10050af222a009c2829dd4550654e14eea5d80483223592ee41d41165e1d16192e9033429201b4915b415f915441da9165e3afa1ffe07c5459787b992910963008f297121c0ca5554369023581b8c241a0aa4164a3f5c241a0c2004444b8b1aff193f130d11750c97424121b850dc48dc646e3a36780da006d206d381c381c4c0dae0733838181c5e06f20707829dd4b46a5a812d32325d0ca00cd70ff022c9d0b5a160a192e8669124a065983c22166878b43ffc0f8aa55252ce015480b288b070b050c974334819654b0e88d612c7815480b90a56f42e421528107485e4157d0401420d027ec266439793f208d9e023c01b84241410050b908479024121b850dc48dc746cf01b401b4e06ce06d781c381c4c07110707810490aaa256e05932160908d805b012af818f85dd417210c7c09fb05dd210a515be0abb45e38abf8200a39991cce8d9e036801b380dc440f6231c062d162f09872085143315af07c942cd07b683d12166879743e3d0b341ed20802870148208e0682cd0f678200a1721192ea49c124e892c84a32a5221296094cd0ca00639032521925178c0bba5131817c414ee8cd7129d0104908f07b561b3e8da64fb901b401b4e0e27070f92f482e4290514a4a064a4324a2f183fa02eea08028e564397236780daa06ce0372103d82e4231d849e22eea0e348e37438e236780da406d50370837380da87f4a08028fff03dca93c04828a4f55281a39590e5a872e46cf0369c0daa06ce070781b9008248482442782cb81ece8bfe488905c847ff82cb81ece8bfe032522f9c0be824f611d9a37990daa0708488912da0e35040142e4293c448b02eea18ac9226080285c8464ba3ffc0ca024d1472b21cb10e5a872e46cf01b481b4e06d5036701c681c0c06f203720104914ee848244270213c0cd20cd6059703d9d483e0bba4300899f925b83ffc49780906446b811b0165c0f675263218040c74192a0b908c9745dd21c691b3c07010392829dd0c6206690c930c9746e327ef10da4066922310fff031c0192917fc0b2e1ecf0484424c23bd925389294494824ab08b424a6859707458200a10493f009192165c3dde165c1e16165c1e62165c1eea1e8e8b2e0f4b0ebb45970ebe91d4a927123a423591dec2bed23f415f83db41b390da88d9e036a8377c1cac917e16be4bce16ce199a155c63ce08028da6037901049098c267e171e85ce0bb987b4921e04310198e8e664733a1cd11b3c06d0036901b940dc485ea0908a2a0053ba8aa0120c8498087ea1b480de20e37488b0fff03e103e1c0e90076203bc03cd80f5009cf122f029dd0e028e0646cf01b480e34911a0d9c86d446cf01b541bbe071c47670401424228ef511ac0498122921c690e388d9e036a81b840da840c2482624355221a31dc20be0401521d864a82412371d0dc88da7036aa3b5837881cb11d9c2be855fc172117748c56121e04310198e98150e690401472b21cb91b3c06d5036701b90818410050b908c9747ff8905119ac0669120b8906809048f674fcd81049109c084f120f82ee90c02064a4396a369c0de4267e17fc064a42fb239591b3c1c7a1ffe052608518f0e837228ead0daa1cba47fe325e1ffe057911f9890380af83d9e0b908c975202a2ff847fa866905f38196525e42afe0b908c9745dd2180447fa8669032ca6054398410053f52064a4fcd812090e5a841244278369c1c1e2afe080285c8464ba3ffc0ca0057c07b3a8f891ccc8e6746cf01b400d9c0e57020928eb447a02eea080285c851eb02ee917fc23d0020921b393f368d9e05f381c1455fc1804475a918e0396a15811b4e383e080285c842ab02ff8157e87054707a36781b4e0e17038a8371c0e5a04824325211e008480be605bd0578848321b851b8e86e446cf0369c0daa071a037901cb80b90905f0f5601929133e85f417750c5603008c96864ba19a485ac100108028b8f42e42325d1ffe22e6048321b850dc48dc646e3a36780da006d206d381b381c2e070e071301c540e340e5e037501bf01cce0e0603790383c14eea3594296014a846b48505118181f081f0e074803b101de01e6c07a8078fa14900cb2a36209aa88d9112ce0976025d02ee908248bd60262820ec0ba2899f4917a18380c00061c47b3a35e93b288cee0413834bc4db4133109f813da0b908fff02be03d9d464a0937495084918d9cc3bfd18141001171e8fff11a4a12b4095c095e04af81ce00ea40ede03bc21de81df405cc0d720eff8200a1721192e8fff118128c0c0f840f8703a401d881e6c07a804e788c8d0af2057c07b3a8c94126e888e020922a9c157e8abb454782b380a90058205dd22f7c0be0057545772335c16f484240b290c9742d8929b8483a325d0a480659432d08aa93616048a42d881001080289374d8aa21fc0cea0674034a822380824926f0307020ec0c38930d040b235e91174896e0677011301a5e04d109b30afb45510fff03b501e880f9207c543d808aa10af209cf02bf2045830e21591240235ea171e8d67036303658238a1746191e8c8e4627227283612361d0cea0678068701a89163415242094241d1ffe0466046b0235c45860f8703a401d880ef00f3603e2a3c7d0a0a0c4f0647a1b091b0c8d87433a833b80cf00d0e034e034f80d44048a44e78145409e084ec451f049bc2984323d22b42c3a15f68af6120e8510028883c5d189e6d02457610060af81eca4540140d053ba1049455040be40881966192e86e54374236780daa0716039901719171c85ba22350c06248d1c2c3a09126f3f990c974370a371920cc8d9e03690335c1cbc691a09088e064703a1b480daa0dc6038c9b9a8242224bc126c500e0e68476e0c20044424830c374e1a0424438905d4209088b7602bf017190e2c8e2f46cf01b481c2e0dc60577a24f8241430dd0ccc92db0d790907460f818710d788d7a433a833b81a1c06ca0245216a832f41b380dca17a1092305c8464ba3ffc0c64050d0d7f886950bb005da065783a58174c065207c32424512641005090887014381238191b3c06d0036901b380dca072606e301cb0120c84824324a7f38082484750248a235c08d818c63758137209088b8f50d58884d19ce1d0445ed830dd0d788675068701a64446a86d206e70381843ca85311111888a108f2047611180f7686e3039380e5810334fe789068242237381c5e0491449b02e390afc172f0f6b04824370a36780df40dfb243b0484480e228d80da40dce0248a11d8090486e14372236780daa0dfb03970140513cc1926171e87c850ee0781c0f6aa1f84298870ad0908863407bb211e4090486e146e3236780da406e5037d037ec1c5e05014276a28d8092285b902bf05c6824222e3d3a088bdb031a030dd1eec86bc423c819d409048d0e034c81b851b8c8d9e036901b941c0c0a77451d8291c148c049143c42124809c4844c20fd04004200a241d171e8a670e8222f6c0c680c66061ba3dd9193e86bc46bd211e40cea0cee0241234380d320690069781b280dc28d9e036701be81bf60a064280a13b509dc0518060f86dcd149e064102830130809880788420921389104c081644b782278136c90e209150b4702cf016900f6a8f76507f07c8907b2299c0a6c210b02422325d1ffe109110c822d38169e0f7b504e8339c0f829d04431a01ee108f204824f698b278200a17211ffe21854258825980ef29006472fa1b400dfc1402427821754803239790e60873246cf01b480daa06e103740241942ec120a2f4208d70923213d09090b8f47ff885300f8a9c2b4200a1721192e8fff05eb018d018cc07b9464fa11e40cb404824370a1b891b3c06d0036701be81bf6070e071301c681cbc06fc0280a2819177486594276a3338164e859542c1210a018bc08de25e10484464ba19c80ce00659472f21cc10e648d9e036901b540dc206e80483212093f5440ce1ffe2134109c01d210654339c168e075010638f6f85c7a741117b406340633030dd38680c9f435e235e91af686750677019e01a1c068c035401ab00d640d67035c036580d5406ae0358835bc0d940d87108922d1c0b3c07b243a28307ce8143ffc0e9007b9459f03d9d156e924239cd05c8464ba3ffc0c44074e03e22339c0f94a0fc45a3816781edc87bc4e812319c8e7474110c6807bc423c8120924d41406171e85c8464ba3ffc41a08bb70310819580f88a0d30e15a838037a007ca431a01ef108f204824370a36781c4c0b6f164f04014242239590e5c8d9e036a81b380dca06e4048328108241412e00a3427ba168e05a40f038f6e9049a3ffc212220a403a4083180f8a85a507b3a81e0e8242e3d1ffe1d0445ed018d018cc0c374e1a01ee5193e86bc46bd235ed167c06750677019e01ece8d0e034601aa00d5806b206b381ae01b2c06aa035701ac41ade06ca06c382add183e739a171e8b4702cf01690408a9e07104b07b285c7a3ffc1ef6859e02d201ee10f828c67031a07f5064fc1211192e8fff103ea1698169c0eef07bda17111c5e86d206e30120908f2101c03dc23c7940fc07c14e8222f58f87c1414f9ac10050b90a06142588259903bc7f68dfa4325d40c6847903bb274110c6c0c9f432d081a80a008524032ca6d9472f437ed1bfc8d9e036901b84405e241a146c4bae0904926a0a0505c847ff87f2c408e07c548488813c090486e146e3a36781b4e06ce038d01bc840969d0445eb1ff787ff811e40f7286343a091d0445c7a2f6838687efe171ea04038571e071edf0b5f02bf10fd823b023bcfd5c2f5901f425dc2094781c40400f6f50150241909048479023b03de90c6c0c9f432d080bd0da4202c20670c9746e703819003c100540221212080285c84370a371d1b3c0da7036701c680de41ff5177505c8431a03198193e865a0ff8a8001402e1ffe0905040142422803811de04760209220d811ac115435f50c97436721b451b3c06d20380837380e6006594242211d80a48049144978a7782e4224190dc28dc746cf0369c0d9c071a037902ee908028c0602682267d12ee4026192e87b2423c812090dc28dc646cf01b481c4c0e5e0717819650b70052402e32165515bc6c72192e8e06071781cc014ee910b0b89040045c7a2f683868055a420b0ab782e8a69d06b3c24193f5c120a17fe192a0c92846e02368631885b9c018200a741117ac1f0f4369037383f6a1fbc04832120930e69faa09090fff03a4070f07b3c17210dc286e446cf01b540e34072e3e1905c8436721b511b3c06d5072b01c70f8641005090884783f071f81082508d6251506e44fd221b5417fc072e0c9505c84370a1b911b3c06d5038d01cb8177486010c9505c8436721b511b3c06d5072b01c7026d2192a0e581f0f45ff064a8200a12111cbc87304399236780da406d5037081b440dd0090642412104911dc08d609230401472b21cb50e5c8d9e06d381b540d9c071a037901b9008249bad441b0906824221b390da28d9e036901b841b9c09064241211b011dc1246088226be0800890747ff8118408c408c604638243c1d4c076003b121d901d9e0405048707bdc1d768b470fa3a281c3a088c3746bda19e01b0e0a16028401da91d5c9c2c43128c8f8f99a339c200c876a472f21cc11b3c06d20370812093e721d044f9b86fcc6474141420383aba0c6804791d7d063406339d7285c7a30dd0d78867506af0359c0ba28bd60f8d015f83dfc840142c822c7d152e05b202e3241981c5e89064369038382066883715770c07157f0b8f431902f680afc1efe431a02c790ed485b20f87a44042e3417211c6e072c05dd21929178c19260b90855205b782aed157e85c645e381c5917748d9e0e350aa708250ebe45b79ed18200a2a3c08dc0abb4427841285c7a7a180ed48ce70f751c2b82e421bc41c6e072c0f560417c17748c770c95050e0f53818710d788d7b433a819e00d500d5606af01ac81a9c05a40f6827aa1152e054e075f22dbc0c78047902caa12091c4c8d9e0dc31b1e3d8505610f65215381d7c8afb0d761ec287ff87af015f61aec0f6103af9163c9e9c16dd048445b78497108f008ee0c88049182b6a113808920755452301308207286d2037a01be01c0c09c6453ba13490a38101522fb05c84dd6a417c0bd0325a0a84156a183e0c37435e219d41abc06c6064fa7a701d7c8b3b3c5d0fff3641054e031b059082e422f790b20097b075f218f008f204824370a1b911b3c06d5037d037ec0e34072e028122ee90c92862c09db1e4f4f2c874113d021e0d38590a4f02820141837e61e64465b0190435fe0c9f461ba1af11af48675067701a440d500d5606af01ac81ace06b806cb01ab80ccc9e660e2101584f1043ffc0a9c6c7e190e8c66061ba1af11af48675067701b180d5c0c9f465d058685038741138589b09065b0323d1b0c8cee069f013c0d9142e3d0c3886bc46bd235ed0cea0cee033c01a440d500d5606af01ac81ace06b80363036580d5c0d4e06c3817453c6a8a070647a70b10c4a6caa3c208a4f0282014183c56055a42a71e14823c82dbc15f64972171e8fff02a1015843c408bda02a701534190e85b6031211cd87ff878550c480641064fa164017bc866644bfa16d9089c15b62ed21d031d7d1e100e8226fcc8bfc70b10c981b73465b032e8191e8d86467701ab82c341001120e8b8f4eb8a10e810ec0877021e01d28100c040403a82337c3bbc85c90ef6818711af48d7b4677019e01a5e0d870ef7214a826d44570e16477ac2674117210be1de44296814a80a0a08ba4ef10cff8e16232d8edf433b80d200d2f04b789af85c7a771c261a061c435e235ed0cea06780352035581ace0d4e06c3817453b9c852d117511f40eb9232390ab48c670332815b82a8c2e3d38568b8f45df017783b681dbd045d214b437e6323e19fc8680433a819e00d4806c606a70361c3822156a37e618720643a323d0a5a0504045d2705519fc8665033a835582b7476383b2a9d8a45c7a42dd0858085e033b233bd0cf497284bab833b80cf00cf603528363c1adc1c110ba31d0c05c7a1871240686bc433a8359c8adc2e3d0b921d0b484890b78e3a818710d788d7a46bda19d419dc0678068701a300d5006ac03590359c0d7006c606cb01aa80d5c06b106b781b281a9c0d8739cd1c2038530b8f4eae218180c3486bc46bda35f90cea0678067b019d01a1c0d4e03411d628eaf84008200242dc0ab8926f0ba8220bc22f472c119be1d024e86270fc3a249d1c0e9da100121981c34061ba1af10cea06b2035c03658183e0c9f4633014840ccc9d4202ad22f79082c6cb2120e8b8f47ff817b80a9c12e4449d85b68e1a04244186e86bc46bd235ed0cea0cee033c01a540d700d2f06c3813443a46840045c7a108017b4081646472209c082a052a135f040042ad21058102c883f05ef231988e7410010a9a1c34061ba15690d788416033a870290d5042d20c1c0b8f42e8a35b919ec067a216f1c370e22a10013a088a9f0e1a0424423da157238562e3e15f6497e171e9c75030e21af11af48d7b433a833b80cf00d0e034601aa00d5806b206b381ae00d8c0d96035501ab80d620d6f0365035381b0e1ce602ae270ec8adc1001171e9cc902ad215080a8a054402b0820590ba2841e041f020fc120e8fff05ef2702818cc0634064fa6dcd0b6a062402968293c0a54065e424f016a824541001120e8b8f47ff8156408400816441381050082a11ec02e8a15340a9c0bda02b101604191c856402c2a6cb4149e0b56464fa1214d90c1001171e9c6242e48151038d4055c42ad210800c1c1c75040b2209c082804150e4d21b190cea0d2e035e0187114ae26da25b8061c435e235e90cea0cee068701a300d2a06a4035601b001b2c0d2f06b7817850c500c9f4483a6cad136c84d1452b02938145e048a4e0b8199938ec11e84958a1530113e0c6e424f227d8972416342c0c19d119de8675033c01af0e35c42dd10bc0cef4ba8019e0276618720d4c8d4e433a819e00d8c0d7b096e070b430e42e3d389c05d146b3a1ad51adc8675033c033d819fc06a60344019e838788400485b815710a8a081644231729820027119153e1c340848820590a8a10b70ab91c440e1a0ab78e2002178dfa415083868156a25b88d8f433c033bc85bc42dc55bc1001249c9203454f91ed85c7a2ef80ab886a646a7219d40cf006c606bd9081820f081689c90b8f88e18c3782e8a6bf86b3c2e3d193e9ab5433a8359c365205d14647a457882842e3d0d8c8d8f433a819e00d7806c2035a846d830e42d9c0b681546171e860c02ef04854643c2e3d0b92060c02ef01545193e8c67190f0400461ba1af10cea067406ab02059083c15b6093c122a08009bf60ab91bf4442f06c290cea0d0e093786fdc30e015720800882f099d045e8ba80c378c378d878200a1209128c86e1445310b0822a09c682e42325d0c120c1603c42115027242ee912f445ae09385c7608028dbe06ef8411046fc1211379604914372a1ba11b3c06d5038b01cc8171c85c64dbe0c97836901bc4983c213c57741721378a325e09088e564de191288200a1b441b8c04824483211d4826c30fc0c4019260908872c439721b480daa0e2f0372017190940120a08029126436901b801b8c06f1071b8241911be8836375b0649432522f18318c417c268412110dea86f646cf01b400dca06e2038101245288c120a0908851c0dcc826e90dec86d00371038b82086241a0908892e024d02419171c91011b8d08370ad3048442e4217640bb407c8467381690205c86d2036883718090489064c1e26de01b7486de46cf0369c0dca07180a15849182d6016240cb286680c93048444971b3e893005c5853d029ec2ad4337c2e861872171e9b6c0647a3239189c4576171e85fa05f785d182002241d10ec087709c30d9e06ef9307854782d5c2b441c585c746d550cea06bc036101865191e8c1706231b5682dd01854577c28e8d8b4241d171e8c9746870359c0d8c0d96024521745193e85220332031980ccc865942d902d7c2e2c1a640d8c0c9f429084e18647a6168278412602f8a22fe11ce127a0c680c672e8b040142682267d083440260b908c2e05dd218110e348d9e1c7f0907428884ec83120b0e841f8816830704d982840eae85c7a359c0d8c6c5e080089074230823184ef4285c757416d833342d582c3415342db4171921a01b96192e8e5e039a9aed89fc216e490e446502e8c2d7c663c1af00d840c8f46230331d182e18661bec0dfe02768500889407018d7f0d0e835e0c37865d819708f8c1211228804914292844e0a254130828041a640d8c5fda0d8c91fe186f05f01775061c491f84d882e421bc41c6e49361a1c8689433a833d80d8406c80647a46c464741229110c22de0cd819660dca86e846cf01b540e2c073235cb0c67193f12c7192f08f60d5006b1c31c409cf0d6aa15e409088c9742be03b9d168e181f423b02dd892e46b4509d41ace4be18ed78c29a63ad331a673e120e84ea076ba6ae009148a2f0bc7179c8242213a435601a934368a1b481b9c07300248a401809381ab142cf01dd52ec65e721a1c97fc433a81af00d84061c465b0c8f857d914f8200a12110af21a110d0e810490d9c86d146cf01b480e2c0dce039801245200c181024d90484448b012483518853a0803239790e608d9e036901b840da21a904200a219c0862104a32a885c204e786564c29c241d34e284e60d41069e90af21810064ba4e142802655208029a7b42bc86844343a04124c0813ed8483a13a81dae97c30245234392ff88675060f81af030e4100509089a30076ba273830a6842a0d29a1678168e07754773a5d8c0af8122c430e21504182e0867021882bec16bc04124367236780e020709056ba1264346829de08028c974d22a15e434221a1d020921b453438921c43690335c0e60128e21fb040142422325d10ce0431020921b390da28d9e036901c040e2c07300d1a029dd126c0a3a25f50907451d85f082f74122a34361a2805230657411fc8dc6436903818d1042918080288670218810490d9c8d9e03808620814ee8a360edb0432301f1a18090908ef0cfda23ecd0841b390da28d9e036901c0421fa893614ef0434301f04014433810490d9c8d9f4368a36780da006d2038081c581bde06f403980291809088c97453ba24d81474051c33c719f54cfb8273c331a65660af209cf32b319de02422325d148c0a774497824d81474051c048321b851b8c8d9e03690379c1bdc0e5e0717813480cb285c44335013084e3c1c051c0c8d9e036901b381b8c6552182e0c46198f0d2f4824861c82422325d126c0a3a096685c4824226678337c076d4ce2012090dc28d9e03728124509385242090884760248a1b951b3c06e1310904014242266c511de04760248a1b951b9c8d9e036901b840da21016120d0484464ba12090dc28dc646cf01b480dca0e5e07030124509380525053ba28dc0cb286640bce85e6830e412110a0a076d4261040e5148c10150369037380de806f807030124514ee847608bea1148934412110b3c0b4702e102df80b8007754cbb861790a0a076d42610291832f6177946cf01b942f0a1246090888ef023b04550941c657432d8196d047f237190da40e060c4101db5146c61ee11de65a60a0a076d451b18f28200a640c0eda8a360523029dd0e0290b0438121b400dd4088e126f0466046b81db50a0a6176327899460c080606431c4654a0802991c09050401489321b480da20dc602412241911de0412423681db50a0a63960b2c19430c7118a8824222458270a192c46e321b4816bc43f609088c974c75a2458324e859609c2864b10dc28dc646cf01b481cbc0e06087ea4018c894100509048906446b0622820941005322a9006472f21cc11b3c06d2037081b4432349919048322358c39c12090b3c0b4703baa61b4773c63f80eda85053207093605af91178200a325d0b3c13f8020922358120c94034370a419916be0d9e02dc12ec86278323d1b0c8cee069f1216846b828d831e40a46053ba38190da40dc604832167830bc1dd6114e10a6148c0a77470321b481b8c101c45a398588c7118d68200a1b441b8c0412423688fe889321b481b8c621209089006472f21cc91b3c06d5037081ba00922849c0bd6a1658bd946260315018c14a4826338224c86d206e3102f82cf02d1c317686d206e301bc41bfc09860523023bc13fe84cc44f388fe8c5821678168e14904c5da1b48941c1211192e8dce070301cc0092285250bc2a2ddc14ee8a370cb30401489321b480da20dc602092241908da5242080285c842cb044990da406d106e3038381c6e04824483262280824883702cd04fec773c1211093804914372a37391b3c06d203708377c0e0206d10c43a16583112120a08f05ec2165e04790eeb187903b6a1414c414241908cc6176189e0c8f46c3233b81a7c09df428a0291853bc33b86c341005098404cc4523012e82ef288ef0825054c02ad235390cf00d7b186f04844803239790e60873246cf01b480daa06e10374015f030be0491424e17a48c2c05d8c61bc313c191e84f146c3233b869f414140eda88d70941a23bc47f43b5d2fa885790c12a40191cbc873246cf01b540dc206e80c0801209120c84660c1ba34392ff89829433a8235c0d3c18140edb0401445f222fd08480419082509074c14a124811ae048a43b6a1480089805050627826fd09e28699433a869e824221245093817b12f5b0484464ba6045093818100c0c812450dca86e846cf01b54964c313c278c2d78280690fd446b01b48819c14140c4a0a2e13bf180e45a3815f0773c241d2fea17fc024521248224c86d206e30241908cc1800064fa43052ffe1a660d8c8675034f04070be44343d0d128cee067b01a680d9010c1193f064c0bf681db52fde88d705af1403889321b4880e4241d0a0a062505170277d0d3c8d3e433a833b81a1c0d3f03600361809148c8f432221248224c86d206e30120908e017d5428f09f785978c6f8483a5f0c2f3886bc433a834380d3206c6024524304193e85192f1d076d4282814584ef41b7924942e3a0a40044c04dfa1a650d348675067701af01b1c5ed21a1c8689433a833d80d7806c8030e241388e74120911dc0b2f0eeb059a1dcf044911751006472f21cc11b3c06d2037081b442f4817a12921059e05a381708b454100509048906423a9016828a178e830e24138120e8c1f064fa1b190d908675067b034b80d12048a4443028bc4d7c241d0d788d7a433a833b81a1c0d2f024522218803c1721192e97654261011d82ef28d9e06fd8393c140c8ccf05f30c7e83708377c0e0208fe4266213d053bc32780e940ec70929a35ed2ea08678042f015141a9c1572171e8b0e4643a15108aec1308bafc1454278435ed2e868678063392b28b9e04a0d0da406f4037c03818138e973d14ef040043612361d0d888675033c019e4a7ec10010d788d7b46bf219d40cf00cf6033a034381a9c068229f30c9f486985d1835e235ed0cea067803630361c91841468269411d4130c045204a3213951bb68da70df306c646c7a19d40cf006a606779583835e235ed0cea0678033a03538ac1c49bc45dc2e3d0ce8867a433a833d80d4c06bc06b7015690c388bbe0ba3090745c7a2fb8131e050d0b80a17f00bf00bf603a801f241dfe076a03d103e3c0ba28d67435aa35b90cea0678067b033f80d10067a0245249bc216e552a120e8b8f43da81e900f6c07b4074383aec1e5c0ee707b703dbd0ee80cdf02fd02fbc0ba28d67435aa35b90cea0678067b019f019fc068a036481a201b1e067a0245249bc148e0400464ba5b19104c08164b6505b3d0da40e06071781cc014ee8b76028a05a780b8a96a80cb3040146e301bc409a0883628db04ea044301e11112c22ea0800969905bb05ac909d40886051781e111174845e444b0112408608414024b216a40b8a871646cf011d886fc325d2d4686d20703038bc2d3c0a7742e2a19650a2805a903320327d0c480c1f0cbd0401436881bc4082484c4133f0c974703038bc14ee8cc60b8b04004200a397d0e6086d0036901bb00da20412441d811d4102c8440045d21124896c1005192e866d06730299c0a70053a03388170416fe15820274859e40f6a07a407b701dd0afc41001171e857c0b36a29e814f6053e075b010180f6087a542fe142a8200a2e3d192e964645f7017f00bf00bf603d881d400f920eff03c001da80f440f8f03e401f280ba2865946b3a1ad51adc8e5e4398219d40cf00cf606cf01b4819fc0688033d0377c0da2109a04cfa1049130c3c5a08028c974b1d81ec40f0007c803e5045e50cb28e5f4acb87308200a325d2c6884ac03b903bd81df657e208008c974b0aa2018100e085e0add858a50efc0f5e07c715db8b0fa397d0da006ec0b1123bdc1eae56b62c368449023b0946864ba19650c0a15d12bbd15a34ac8214b411768680489713408200a325d0af8160d439c81d041d2c074e2bf104004200a2e3d192e95fe0afba30e81876061e03bf03d781f1c0c87432ca57b036141005192e8ea6075b81d901d9e15ac0cb304004200a325d2bca8605077b83d5c0f8c1253432ca1af10e6086750369019d00da20816441d84128add857602bb415de0aee21dc027dc1db21e7413ee0f110c974ad6865983ca04fb8783c325d2ba20659472f236781bbe13072b8f05c8464ba30b80c120c1605d301758098409c74ad70dee82e42325d185c0659472f256b51b3c05d405d78377c1c7e04c225a505c8464ba30b80c40062205d382eb82152047603c52140509840dfb46cf12d48200a397d0e6086d0036901bb00da20412423a822984a341005192e87bc07bb01e980f300776032ca4fb81cbe873043c2a1b400da406ec03688104908ea0452128d0b8f4a2c83239191e86340313017451ace8d6e433a833d80d4c067a085b93408200a1030081a08260ab3a18141d2c0764077b03ce81eac0f8e03e421ed50bf8057c027484fb80f1084760a8501e4508da08fe4370a36781bae5442192e94e14aa722fb82ab685fc07b7019651cbc8d9e06ef813084cfc1721192e87ca032ca39790e608d9e03690377c1c6e099f48b70261c5dd4325d2a90154903e5151d8443045e8a9d9533820022e3d192e8a7a053d81eb81e8e865942be03979282e0d9e0a9a078d864ba1ce01df61490432ca39791b3c06e128dd040045c7a547d1876061e03a683b380f6c8f774643a15f00d8486c4433a819e40ce80d4f040b242dc153c2ade192e94f4032ca39791cbe873046cf01b400da406e1037f01ca01bec146e0276950f822a094682e4211d80a0289ff42fa0c7e82829508885b934a82002313c191e86c246c3a1b1128b20675033c019e40f300674068701a001a9e0816485b849bc156e8846117705c8464ba18800c44074e076781f180f788f6e42be0516408ec050146fda36780dc208fe42368516c3c9413a429aa8c3a03a703b3c1df60f3f03d701f180f948f6e48bd078a8200a325d185c0659472f236780dc20ddf038481c8428dc14c245f7013410834041c025c825dc184c2b5e08008b8f48c4a52e514f40a7b07a3a1e350af8505e120e94a94244839e91d0e85050627815f0191e86c246c3a19d40cf006c606bd84138859c524029488ec70767051f43aac527c29228c9e03c8251bc787c2e3d1876061e03c4a1ed9190e857c03612361d0cea0678033a01a001af6417228e451960800890745c7a12b412be0752076f01db50a0a0c4f0647a1b091b0c86750677034381a7c048a423504f18483a51c909100eae475da1414189e057c0647a1b092324361e28d80f2e03c721414a22c11b408ec23fa22d08f1743cc21414189e057c0a2c8c8f876b81d540f08878542be0516408ec08fe423681e050a0a0c4f191f06c24362219d40cf2067406b38353c216e4c8209089126436903718090484a0049f8171914ee8719436a8e07849f8a778483a313c191e86c246c32361d0cea0cee033c034380d380d3e03510122924de05160235046e0298417210ac0941a02f10bba824221b840e2c08ff425005c687ff815690d4c8d4e433a819e01a0c0d5e0359035ec2360104e05b702c790b1c863508e905c8455da17c42b0416580b48055a43d82353d0a0a0c4f033c81b10647c2cbc3d9412110d9c86d146cf01b480dc2071606e70241926f82e3a120c915021fb06e146e3241991b3c06d2072f138682b022aed0be2492e09088c974368a48710da405b806e701cc021fa928e092305fc214704844368a1b481b9c073009c4049182002215c085c205a0dc28dc64372236780da406d5038d039781c5e072e26dd04004483a19d01a1c130e102d131b2147131108010896102d135a186f070547072383d1b3c06d206d381c681cbc0e2f0396936e82be0f47820022059217293700ce913b5467f233fd0d0486750677033d826e28d2f06bf0110426988a5709b5045e4443133186c792dc83ba2301c9d741b540e38417e080285c84258012c40ee8899e45a30377d0de286f246cf01b481b4e0e5e0717843f50e5a4dee0914844c116f0b8f42f604c0867f21a050cea067903630351825b814c20c1c459e0b9086d449bd21b540c020bfe038e0bba833a219d433e4325d243892dd21fb0484436721b451b3c06d203708373821fa8906424c0491895f05c6836721b4524388d9e0369039580e6012be21fb0d9e0e0b136508010675044312f982e422d18171c85c6495f22ff80c022eea0b48046d120d0674092d081682e8a25f827141615161c8cb716ad08f7423e211c896b418382e8c2e3d0bf24bc619ec0d6e0ba3104626370d67435aa19d40cf006bc06c784138239c435e0968205a171e8606186d0b8f498d84b700ab88ab7430e22ef898e42ee9098a267a09d41e120800855c455ba4c810a8a0a9e208f0682467b035f861bc43242198061a4902109a8851a4c0c98dc22ed08bc906a044b0110485cc241d2192048a4835233f90d04930d433a833d8183e06c606bf10d585c7a1571156e854402a705d185c7a2fd80bf0174608008d6746b7219d419ec0cfe033d022ed08bc889622e3044a09150cfe4341219d419ec06c606bf12ee8200a1721096004b109990d67435aa35b90cea0678067b033f80d10067a213511270b890cfe08bd11fe1a1d08ba433a8cfe83690e3782c1059285b785c48921870585fb85d18209212f027cc4b7030e41b483984397832cc235c120c92e1485886e28398019651c5e49120d3206c608060c9f8200a17210960096609ed0b5f224f066e215506751b2d099f46cf0ddf826109c688e706198473011a085cc377c1c7e0604133f0c9f460f8189091d41b48707416e032cc2419090488d7251507160399045482e341af11af48675067701b180d940c9f460f9296864ba32590c94866103340659824b048a833a819e00d8c0d7b064fa307c30e4361c64741af11af48675067701aa00d540562251306d50e3906fe0394027fd0a0284c518fd08d711fd098e05570429831701844663c12111b9c0dda0896849182920659864ba24dd0b8a8a3a224f0c97432d018900a300659432f216e80b52171616be196608da0a36047f211d8248c15082b2417851ade8cee06bd0619891f0b8f8200a1721185c06d106e301bc41bf407200209212e808da04d048b58133111fc860444fd02f1827c4367870bc184030e4241d094c04a409150b760b8d050d21e906e146cf0dfb8200a4054090484cc4370a12e88584419824044790248c16b832cc167816de047908330482892a0400820022e3d0d320d6702e8a303c23d41386171e86060c330626161d057e1e5d0e37177511300c3904d048b5830185dd4369c38c42d5c91942e3921a219660c002eea0b7212460b74171a1b3c397a0d8c473a136c861948248d2f82e8a186523fc359e0842205a191e86c246c3219d419dc06c603650197864fc1680151e4846235c323e080090cc102d057e1e8f0b8f42ae2480d0d4c8d4e46a7a18180cea0678033c81b181af606c4082704658647c13b4280c1b390da28d9e036901c580e6041820a2a277e193e8c6f46c7233b8360c482c20e810fd4369038780e2448160dca8dce46cf01b480e200e1e05830b1688b60d7e82ae244bc30e433b8355428d849bc434c64fc19d435e41b090d8a8675067b034380d0c47d6234211ad08d2047c85c7a2efc177c0c8f48af061c825d083a84f3850282a28816831305e18361117f821104e08517848a87ff81ab80d620b560b0b0c974372a1ba11b3c06d5073301cc8200c065942d70cc782760327d0c4a13c20922841246e721b48368c241d0a400a4e02452249c32f4307c64fc199864fc19d119de8675033c01b0823728d8f23330c9f46330666835e235ed0cea067803630361c193e8c66191d0674433a81af030cc147809d813c2191e85de0ba30ae70ad3052106338666863391ae82bd0c37831305d183120c9f834221a150d0c8675033c033d80d8c0d7b0362919a8483a1294128e122a1a1c8689433a833d80d7806c2036401865191c8c8f4633032d864fc233c23e4311c64fc19e035ac19d40cf006c606bd90ba82e4217988bf4100110ac042d102d07b003a801f241dfe07a207c781da81ede91681e2d05d143130c8f85e78cc7826622719136e134a0bf845a20f60075003e483bfc0f440f8f03b50428c78b4110440b416a80c48197a17dc097709a10cf60d0505c84268217c8266415f0851c359c2e8c33f90d048675067b01b181afc42ea0a608521193f11291b0f06340ba30624191f05440ba311581b0d06750d850cee0d5d05c845f382f982bac1b481b9c1246171c85ae224f06d21b8d0c97436721b451b3c06d2038b01cc0220043f60b9085f005ef866c864ba1b950dd08d9e036a81c040e2c0732053ba2e390b8c85ae2217048442510442914ee85ae0703a2e390daa1c66156e8d7b433c0d4e85bb09468264a18711a4e86781af71048092305ba0cb30484464ba37381c0c0e2f0398043f5092285c6425102ddc14ee8cc60cb306d207030a77853ba149832cc43e90da443f6080285c8453f0150016bc0b8e486a05698368070a866b865982422325d16ee04a2032ca29dd1cbc8d9e0e0306d21c0d06d21c5f05c642d702ddc32cc38bc0e601006171d05c8471b81cb01774864942f80c968200a172109600e7603aa01dc41dde09d7021b040ed099886d20de304004483a205909148846025208bb8483a1250092a197a1bae251a08008907421d021d822e4327d0cdc05210ccd104e0855061c88270c9f8859070a835aa19e06c7c39791b3c1c5a193e85ba032d065985c7a19d1218c4246171e8d0e4843a19d40c0c40820b9085e202f28c96829084e0835221a950cea0cee035e03638209c42ba08009005120f04004216104a882f864a8563856183a690ae83680e2e836806fc86cf01b3820942e3d0c348c3743030337864fc30e80e9c0ecf077d83cfc0f8c108708488426919fc8682433a833d80d8c0d7e210304004483a422c102c88960216022ed20d404a6091506744677a19d40cf006bc06c790818483a217820d0106a09150d0e4344a19d419ec06bc036404138193e8cde186f0907479d048a8483a3ffc1e6c122a16ec12460b8c8b8e45bb02d78248c1211095004aa092306e546e7236780da40e56071b8417c64b41290089822ee094c044008bd06e146e3236780da40e5e0717840182e3417210c040bff17750400482b02059112c042c082888bb82002241d08740876045d2297c61bc33780c1818720cdc30de08dc104a16ae0afb171d085e102d0cee1af50d9e0dcb081646b7233d833d420d8268412605c7418004cfc36780da406ce06e30104908f0120a0e601006205d040146e301bc420668906441b04cc8200a1b441b8c04124477848286dd837381c5e08bf445f212110b8c8b8e425081268248c291c248c10490dc28d9e0d9d06bc0c3505e40999050605fd04c98200a1b441b8c04824483223bc08da104a09088ddf4379236781b4e06e506e38124508ec120a0a42138a183e0518136d04c40825060e136d09cf135f1004192f1002102d0671067306598677a19e00d10122a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17823 21918 == neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17823 21918 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 5 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 4 (by decide))⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 9 (by decide)), (sz.holeEC 10 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 19 (by decide)), (sz.scInitC)⟩, ⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩, ⟨(sz.scIncC 2 2 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 2 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scIncC 4 1 (by decide))⟩⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scIncC 4 2 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 5 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩, ⟨(sz.scIncC 5 2 (by decide)), ⟨(sz.scPropC 5 2 (by decide)), (sz.scIncC 5 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scPropC 6 3 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩, ⟨(sz.scPropC 7 3 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scIncC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scIncC 9 4 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 10 4 (by decide))⟩, ⟨(sz.scPropC 10 4 (by decide)), ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scCapC 12 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 13 4 (by decide)), (sz.scPropC 14 3 (by decide))⟩, ⟨(sz.scPropC 14 4 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 16 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 110, 113, 123, 153, 169, 183, 193, 205, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| neg 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b55 b56 b61 b76 b84 b91 b96 b102 b103
